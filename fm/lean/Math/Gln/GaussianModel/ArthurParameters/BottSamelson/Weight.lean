import Gln.GaussianModel.ArthurParameters.BottSamelson.Cell

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound
variable {k R K P Γ Γ' : Type} [Field k] [CommRing R] [Algebra k R] [Field K] [Algebra k K] [AddCommGroup P] [AddCommGroup Γ] [AddCommGroup Γ']

theorem Frame.exists_fine [DecidableEq Γ'] {γ : ℕ → Fin 2 → Γ} (M : Frame k γ) (e : Γ →+ Γ') {g f} (h : f ∈ M.deg e g) (V : AddSubmonoid M.A) (no : f ∉ V) :
    ∃ g', e g' = g ∧ ∃ f : M.A, f.1 ∈ forms k γ g' ∧ f ∉ V := by
  contrapose! no
  rw [← DirectSum.decompose_of_mem_same _ h]
  refine M.induction (P := fun f => (DirectSum.decompose (M.deg e) f g : M.A) ∈ V) (fun g' f p => ?_) (by simp +contextual [add_mem]) f
  obtain rfl | ne := eq_or_ne (e g') g
  · rw [DirectSum.decompose_of_mem_same (M.deg e) (forms_comp e p)]; exact no _ rfl f p
  · rw [DirectSum.decompose_of_mem_ne (M.deg e) (forms_comp e p) ne]; exact zero_mem V

namespace Tower
variable (T : Tower k P) (e : ℕ → Bool) {d j : ℕ} {f : StepCoordinateRing k} {g : (ℕ → ℤ) × P}

def weight : ℕ → (ℕ → ℤ) × P →+ P
  | 0 => .snd _ _
  | j + 1 => (weight j).comp (.mk' (fun g => g - g.1 j • T.γ j (if e j then 1 else 0)) fun _ _ => by simp only [Prod.fst_add, Pi.add_apply]; module)

theorem weight_of_le (l : j ≤ d) (h : ∀ i ≥ j, g.1 i = 0) : T.weight e d g = T.weight e j g := by
  induction d, l using Nat.le_induction with
  | base => rfl
  | succ d l ih => simpa [weight, h d l]

@[simp] theorem weight_mk (p : P) : T.weight e d (0, p) = p := T.weight_of_le e d.zero_le (by simp)

theorem weight_unit (l : j < d) : T.weight e d (T.γ j (if e j then 1 else 0)) = 0 := by
  rw [T.weight_of_le e l fun i p => by split_ifs <;> simp [degrees, T.slope_eq_zero (Nat.le_of_succ_le p), show i ≠ j by omega], weight]
  exact (congrArg (T.weight e j) (by split_ifs <;> simp [degrees, T.slope_eq_zero])).trans (map_zero _)

theorem value_chart (inv : f ∈ T.invariants d) (h : f ∈ forms k T.γ g) (χ : AddChar P R) (c) :
    value (chart e fun j => χ (T.weight e d (chartDeg e T.γ j)) * c j) f = χ (T.weight e d g) * value (chart e c) f :=
  (inv R _ _ (.of_eq fun j l => (scale_chart e c T.γ (χ := χ.compAddMonoidHom (T.weight e d)) (by simp [T.weight_unit e l])).symm)).trans (h R _ _)

theorem value_limit (inv : f ∈ T.invariants d) (h : f ∈ forms k T.γ g) (ξ : P →+ ℤ) {c : ℕ → R}
    (pos : ∀ j < d, c j ≠ 0 → 0 < ξ (T.weight e d (chartDeg e T.γ j))) :
    (ξ (T.weight e d g) < 0 → value (chart e c) f = 0) ∧ value (chart e 0) f = if ξ (T.weight e d g) = 0 then value (chart e c) f else 0 := by
  let x (j) := if j < d then Polynomial.monomial (ξ (T.weight e d (chartDeg e T.γ j))).toNat (c j) else 0
  have p : (value (chart e x) f).toLaurent = .single (ξ (T.weight e d g)) (value (chart e c) f) := by
    let φ := IsScalarTower.toAlgHom k R (LaurentPolynomial R)
    have := T.value_chart e inv h ((genericChar R ℤ).compAddMonoidHom ξ) fun j => (φ : R →+* _) (c j)
    rw [← map_chart, ← map_value] at this
    have mul (i) (c : R) : genericChar R ℤ i * φ c = .single i c := (AddMonoidAlgebra.single_mul_single i 0 1 c).trans (by rw [add_zero, one_mul])
    refine (map_value (Polynomial.toLaurentAlg.restrictScalars k) _ f).trans ((inv _ _ _ (.of_eq fun j l => ?_)).trans (this.trans (mul _ _)))
    rw [map_chart]; simp only [chart]; congr 2
    exact .trans (by by_cases z : c j = 0; exacts [by simp [x, z], by simp [x, l, (pos j l z).le]]) (mul _ _).symm
  have q (i) : (value (chart e x) f).toLaurent.coeff i = if ξ (T.weight e d g) = i then value (chart e c) f else 0 := by rw [p]; exact Finsupp.single_apply
  have coeff (F : Polynomial R) (i : ℤ) (l : i ≤ 0) : F.toLaurent.coeff i = if i = 0 then F.eval 0 else 0 := by
    induction F using Polynomial.induction_on' with
    | add _ _ p q => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, p, q, Polynomial.eval_add, ite_add_ite, add_zero]
    | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_monomial]
      exact Finsupp.single_apply.trans (by grind)
  refine ⟨fun l => by simpa [l.ne] using (q _).symm.trans (coeff _ _ l.le), .trans ?_ ((coeff _ 0 le_rfl).symm.trans (q 0))⟩
  refine (inv _ _ _ (.of_eq fun j l => ?_)).trans (map_value ((Polynomial.aeval (R := R) (0 : R)).restrictScalars k) _ f).symm
  rw [map_chart]; simp only [chart]; congr 2
  by_cases z : c j = 0
  exacts [by simp [x, z], by simp [x, l, zero_pow (Int.toNat_eq_zero.not.2 (pos j l z).not_ge)]]
end Tower
end ArthurParameters.Word

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word RamanujanBound
variable (w : List C.Node) (k : Type) [Field k] (e : ℕ → Bool) {d j : ℕ}

theorem weight_charDeg (l : j ≤ d) (μ) :
    (G.tower w k).weight e d (charDeg w j μ) = -((path w e j).lin.wt μ, (path w e j).lin.wt μ ⬝ᵥ (path w e j).shift) := by
  induction j generalizing μ with
  | zero => simp [charDeg, path, ← Pi.zero_def]
  | succ j ih =>
    have := (G.tower w k).weight_unit e l
    rw [charDeg_succ, map_add, map_zsmul, ih (by omega), path]
    cases f : w[j]? with
    | none => simp
    | some s =>
      split_ifs at this ⊢
      swap; simp [show (G.tower w k).weight e d (Pi.single j 1, 0) = 0 from this]
      change (G.tower w k).weight e d (_ + slope w j) = 0 at this
      rw [slope, f, Option.elim, rootDeg, map_add, map_sub, map_zsmul, ih (by omega), Tower.weight_mk, add_eq_zero_iff_eq_neg] at this
      rw [this]
      ext1 <;> simp [Root.refl_wt]; exacts [by module, by ring]

theorem weight_rootDeg (l : j ≤ d) (a) : (G.tower w k).weight e d (rootDeg w j a) = -((path w e j • a).root.wt, (path w e j • a).level) := by
  rw [rootDeg, map_sub, map_zsmul, G.weight_charDeg w k e l, Tower.weight_mk]; simp; ring

theorem weight_chartDeg (l : j < w.length) : (G.tower w k).weight e w.length (chartDeg e (G.tower w k).γ j) =
    -((path w e (j + 1) • w[j].aff).root.wt, (path w e (j + 1) • w[j].aff).level) := by
  have u := (G.tower w k).weight_unit e l
  have r := G.weight_rootDeg w k e l.le w[j].aff
  rw [show rootDeg w j w[j].aff = (G.tower w k).γ j 1 - (G.tower w k).γ j 0 by simp [degrees, tower, slope, l], map_sub] at r
  rw [chartDeg, path_succ w e l]
  split_ifs at u ⊢ <;> rw [u] at r
  · rw [mul_smul, AffRoot.refl_self, AffRoot.smul_neg, AffRoot.neg_root, Root.neg_wt]; exact neg_eq_iff_eq_neg.1 ((zero_sub _).symm.trans r)
  · rw [mul_one]; exact (sub_zero _).symm.trans r

variable {w k e} in
theorem Retracts.value_limit {G : Chevalley C n} {K : Type} [Field K] [Algebra k K] {m : Gal K} (h : G.Retracts w e m) {ξ : (ι → ℤ) × ℤ →+ ℤ}
    (pos : ∀ a : C.AffRoot, a.Pos → 0 < ξ (a.root.wt, a.level)) {f g} (inv : f ∈ (G.tower w k).invariants w.length) (mem : f ∈ forms k (G.tower w k).γ g) :
    (ξ ((G.tower w k).weight e w.length g) < 0 → value m f = 0) ∧
      (value (chart e (0 : ℕ → k)) f ≠ 0 ↔ ξ ((G.tower w k).weight e w.length g) = 0 ∧ value m f ≠ 0) := by
  obtain ⟨c, zero, same⟩ := (G.retracts_iff w e).1 h
  obtain ⟨χ, same⟩ := (G.sameChambers_iff (k := k) le_rfl).1 same
  have := (G.tower w k).value_limit e inv mem ξ (c := c) fun j l ne => by
    simpa only [G.weight_chartDeg w k e l, AffRoot.neg_root, Root.neg_wt, AffRoot.neg_level, Prod.neg_mk] using
      pos _ (AffRoot.neg_pos.2 (not_imp_comm.1 (zero j l) ne).2)
  rw [← inv K _ _ same, forms_comp _ mem, ← map_ne_zero (Algebra.ofId k K), map_value, map_chart]
  simpa [(χ.val_isUnit _).ne_zero, ← Pi.zero_def, this.2] using this.1

variable (C) in
theorem exists_positive : ∃ ξ : (ι → ℤ) × ℤ →+ ℤ, ∀ a : C.AffRoot, a.Pos → 0 < ξ (a.root.wt, a.level) :=
  have ⟨M, h⟩ := AffRoot.exists_height C
  ⟨.mk' (fun p => M * p.2 + p.1 ⬝ᵥ C.reg) fun _ _ => by simp; ring, fun a => (h a).1⟩

theorem exists_rank (M : (G.tower w k).Model w.length) : ∃ rank : (ℕ → Bool) → ℤ, ∀ e, ∃ f : M.A, f.1 ∈ homogeneous k (G.tower w k).γ ∧
    ∀ (K : Type) [Field K] [Algebra k K] (m : Gal K) e', G.Retracts w e' m → rank e' ≤ rank e → (value m f.1 ≠ 0 ↔ G.Retracts w e m) := by
  obtain ⟨⟨ξ, pos⟩, h, pol⟩ := And.intro (exists_positive C) (Variety.Projective.exists_polarises (X := M.X))
  obtain ⟨H, rfl⟩ : ∃ H : Degree ι, plain _ w.length H = h := ⟨(Function.extend Fin.val h 0, 0), funext (Fin.val_injective.extend_apply _ _)⟩
  have wt (e d) (g : Degree ι) (z : ∀ i < d, g.1 i = 0) : (G.tower w k).weight e d g = g.2 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Nat.forall_lt_succ_right] at z; simpa [Tower.weight, z.2] using ih z.1
  refine ⟨fun e => ξ ((G.tower w k).weight e w.length H), fun e => ?_⟩
  let x (e) := M.coords (chart e (0 : ℕ → k))
  have fix (e) := G.retracts_chart w e (c := (0 : ℕ → k)) (by simp)
  have fine {g f} (p : f ∈ M.X.deg g) (q : f ∉ (x e).pt.ideal) := M.exists_fine _ p (RingHom.ker (x e).eval).toAddSubmonoid (mt ((x e).mem_pt p).2 q)
  have form (g : Degree ι) (n : ℕ) (p : plain _ w.length g + n • plain _ w.length H ∈ (x e).pt.cone) : ∃ l, ∃ f : M.A, f.1 ∈ forms k (G.tower w k).γ l ∧
      (x e).eval f ≠ 0 ∧ ∃ c, ∀ e', (G.tower w k).weight e' w.length l = (G.tower w k).weight e' w.length (g + n • H) + c := by
    obtain ⟨_, p, q⟩ := p
    obtain ⟨l, eq, f, p, q⟩ := fine p q
    exact ⟨l, f, p, q, (l - (g + n • H)).2, fun e' => sub_eq_iff_eq_add'.1 ((map_sub ..).symm.trans (wt _ _ _ fun i l => sub_eq_zero.2 (congr_fun eq ⟨i, l⟩)))⟩
  obtain ⟨N, big⟩ := (Filter.eventually_all.2 fun j : Fin w.length × ℤˣ => pol.ample (x e).pt (plain _ _ (j.2.1 • (G.tower w k).γ j.1 0))).exists
  choose l f mem ne c eq using fun j => form _ N (big j)
  have self (j) := ((fix e).value_limit pos (M.le (f j).2) (mem j)).2.1 (ne j)
  refine ⟨∏ j, f j, by rw [SubmonoidClass.coe_finsetProd]; exact Submonoid.prod_mem _ fun j _ => ⟨_, mem j⟩, fun K _ _ m e' r le => ?_⟩
  simp only [SubmonoidClass.coe_finsetProd, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  refine ⟨fun h => ?_, fun r j => ((r.value_limit pos (M.le (f j).2) (mem j)).2.1 (ne j)).2⟩
  suffices ∀ j < w.length, e' j = e j from fun j l => (r j l).trans <| by
    rw [← fix e j l, ← fix e' j l, G.chamber_congr (w' := w) (m' := chart e 0) fun i p => by simp [chart, this i (p.trans_le l)]]
  intro j lt
  have key (ε : ℤˣ) : ε * ξ ((G.tower w k).weight e w.length ((G.tower w k).γ j 0)) ≤ ε * ξ ((G.tower w k).weight e' w.length ((G.tower w k).γ j 0)) := by
    have p := not_lt.1 (mt (r.value_limit pos (M.le (f _).2) (mem _)).1 (h (⟨j, lt⟩, ε)))
    have q := (self (⟨j, lt⟩, ε)).1
    simp only [eq, map_add, map_zsmul, map_nsmul, smul_eq_mul] at p q
    linarith [nsmul_le_nsmul_right le N]
  have zero (e : ℕ → Bool) : ξ ((G.tower w k).weight e w.length ((G.tower w k).γ j 0)) = 0 ↔ e j = false := by
    refine ⟨fun z => by_contra fun t => ?_, fun t => by simpa [t] using congr(ξ $((G.tower w k).weight_unit e lt))⟩
    rw [show (G.tower w k).γ j 0 = chartDeg e (G.tower w k).γ j by simp [chartDeg, t], G.weight_chartDeg w k e lt] at z
    obtain p | p := em (path w e (j + 1) • w[j].aff).Pos
    · exact (pos _ p).ne' (by rwa [map_neg, neg_eq_zero] at z)
    · exact (pos _ (AffRoot.neg_pos.2 p)).ne' (by rwa [AffRoot.neg_root, Root.neg_wt])
  have p := key 1; have q := key (-1); have := zero e; have := zero e'
  simp only [Units.val_neg, Units.val_one] at p q
  grind only

end ArthurParameters.Chevalley
