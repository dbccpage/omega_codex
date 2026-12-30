import Gln.GaussianModel.Cohomology.Window.Ray.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.GradedComplex

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function Finset
open MvPolynomial (aeval)
variable {k : Type} [Field k] {X : Variety k} {Λ B σ C C' : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [AddCommGroup C] [AddCommGroup C'] {S : X.System σ} {n : ℕ}

@[elab_as_elim] theorem homogeneous_induction {P : ℕ → MvPolynomial σ k → Prop} {p d} (h : MvPolynomial.IsHomogeneous p d) (one : P 0 1) (zero : ∀ d, P d 0)
    (add : ∀ d p q, P d p → P d q → P d (p + q)) (smul : ∀ d (c : k) p, P d p → P d (c • p))
    (mul : ∀ d (p : MvPolynomial σ k) s, p.IsHomogeneous d → P d p → P (d + 1) (p * .X s)) : P d p := by
  let A (d) : Submodule k (MvPolynomial σ k) := ⟨⟨⟨{p | P d p}, add d _ _⟩, zero d⟩, fun c _ => smul d c _⟩
  suffices MvPolynomial.homogeneousSubmodule σ k d ≤ A d from this h
  clear h
  induction d with
  | zero => rw [← MvPolynomial.homogeneousSubmodule_one_pow, pow_zero]; exact Submodule.one_le.2 one
  | succ d ih =>
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, pow_succ, MvPolynomial.homogeneousSubmodule_one_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact Submodule.mul_le.2 fun p hp => (Submodule.span_le (p := (A _).comap (.mulLeft k p))).2 (Set.range_subset_iff.2 fun s => mul d p s hp (ih hp))

theorem aeval_mem (S : X.System σ) {p : MvPolynomial σ k} {d} (h : p.IsHomogeneous d) : aeval S.val p ∈ X.deg (d • S.deg) :=
  homogeneous_induction h (by simpa using X.one_mem) (by simp) (by simp +contextual [add_mem]) (by simp +contextual [Submodule.smul_mem])
    fun d p s _ h => by simpa using X.mul_mem (l := (d + 1) • S.deg) h (S.mem s) (by module)

theorem exists_algHom (x : σ → B) (c : ∀ s t, Commute (x s) (x t)) : ∃ f : MvPolynomial σ k →ₐ[k] B, ∀ s, f (.X s) = x s :=
  have := Algebra.isMulCommutative_adjoin k (s := .range x) (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; first | exact c s t | exact fun _ => c s t)
  open scoped IsMulCommutative in
  ⟨(Algebra.adjoin k (.range x)).val.comp (aeval fun s => ⟨x s, Algebra.subset_adjoin ⟨s, rfl⟩⟩), by simp⟩

theorem Strand.map [LinearOrder σ] {x : σ → C →+ C} {y : σ → C' →+ C'} {P Q} (h : Strand x P) (f : Finset σ → C →+ C') (b : ∀ T, Set.BijOn (f T) (P T) (Q T : AddSubgroup C'))
    (e : ∀ T, ∀ i ∈ T, ∀ c ∈ P (T.erase i), x i c ∈ P T ∧ y i (f (T.erase i) c) = f T (x i c)) : Strand y Q := fun c hc z => by
  have q (c : Finset σ → C) (m : ∀ T, c T ∈ P T) (T) : kos y (fun T => f T (c T)) T = f T (kos x c T) := by simp +contextual [kos, fun i h => (e T i h _ (m _)).2]
  choose a m o using fun T => (b T).surjOn (hc T)
  obtain ⟨w, hw, r⟩ := h a m fun T => (b T).injOn (sum_mem fun i h => zsmul_mem (e T i h _ (m _)).1 _) (zero_mem _) ((q a m T).symm.trans (by simpa [o] using z T))
  exact ⟨_, fun T => (b T).mapsTo (hw T), fun T => by rw [q w hw, r, o]⟩

theorem strand_of_koszulExact [LinearOrder σ] {M : X.Mod} {g} (h : ∀ p, M.KoszulExact S.form p g) :
    Strand (fun s => DistribSMul.toAddMonoidHom M (S.val s)) fun T => (M.deg (g + #T • S.deg)).toAddSubgroup := fun c hc z => by
  have this (p) : ∃ b, ∀ T, kos (fun s => DistribSMul.toAddMonoidHom M (S.val s)) b T = if #T = p then c T else 0 :=
    (h p (fun T => if #T = p then c T else 0) ⟨fun T => by split_ifs; exacts [by simpa using hc T, zero_mem _], by simp +contextual⟩ <| funext fun T => by
      change kos (fun s => DistribSMul.toAddMonoidHom M (S.val s)) (fun T => if #T = p then c T else 0) T = 0
      by_cases q : #T = p + 1
      · rw [kos_congr (b := c) _ (by simp +contextual [q]), z]
      · rw [kos_congr (b := 0) _ fun i hi => ite_eq_right (by have := card_erase_add_one hi; omega)]; simp [kos]).imp fun _ => congrFun
  choose b e using this
  refine ⟨fun T => M.proj (g + #T • S.deg) (b (#T + 1) T), by simp, fun T => ?_⟩
  rw [← M.proj_of_mem (hc T), ← (e #T T).trans (ite_eq_left rfl), kos, kos, map_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [map_zsmul, DistribSMul.toAddMonoidHom_apply, M.proj_smul (S.mem i), ← card_erase_add_one hi, succ_nsmul, ← add_assoc, add_sub_cancel_right]

namespace Ray
variable (r : Ray S n B) {p : MvPolynomial σ k} {d : ℕ} {i : ℤ}

theorem e_mul (h : p.IsHomogeneous d) (i) : r.e i * r.x p = r.x p * r.e (i + d) :=
  homogeneous_induction h (by simp) (by simp) (by simp +contextual [mul_add, add_mul]) (by simp +contextual) fun d p s _ e => by
    rw [map_mul, ← mul_assoc, e, mul_assoc, r.e_x, mul_assoc, add_assoc]; rfl

theorem e_eq_zero (h : i ∉ Ioc 0 (n : ℤ)) : r.e i = 0 := by simpa [r.sum_e] using r.ortho.mul_sum_of_notMem h

instance [Finite σ] : Module.Finite k (Alg S n) := by
  let r := univ S n
  let A := ⨆ i : Ioc 0 (n : ℤ), (MvPolynomial.restrictTotalDegree σ k n).map (.mulLeft k (r.e i) ∘ₗ r.x.toLinearMap)
  have mem (i p) : r.e i * r.x p ∈ A := by
    by_cases h : i ∈ Ioc 0 (n : ℤ); swap; simp [r.e_eq_zero h]
    rw [← p.sum_homogeneousComponent, map_sum, mul_sum]
    refine sum_mem fun d _ => ?_
    have q := p.homogeneousComponent_isHomogeneous d
    obtain l | l := le_or_gt d n
    · exact Submodule.mem_iSup_of_mem ⟨i, h⟩ ⟨_, (MvPolynomial.mem_restrictTotalDegree ..).2 (q.totalDegree_le.trans l), rfl⟩
    · simp [r.e_mul q, r.e_eq_zero (i := i + d) (by grind)]
  have (b : Alg S n) : A ≤ A.comap (.mulRight k b) := by
    refine induction b (fun j => iSup_le ?_) (fun q => iSup_le ?_) (fun a b p q z h => by simpa [mul_add] using A.add_mem (p h) (q h)) fun a b p q z h => by
      simpa [mul_assoc] using q (p h)
    all_goals rintro i _ ⟨p, -, rfl⟩; change r.e i * r.x p * _ ∈ A
    · rw [← p.sum_homogeneousComponent, map_sum, mul_sum, sum_mul]
      refine sum_mem fun d _ => ?_
      have q := r.e_mul (p.homogeneousComponent_isHomogeneous d) i
      rw [q, mul_assoc, r.ortho.mul_eq]; split_ifs <;> simp [← q, mem]
    · rw [mul_assoc, ← map_mul]; exact mem i (p * q)
  exact ⟨Submodule.eq_top_iff'.2 (fun b => by simpa using this b (r.sum_e ▸ sum_mem fun i _ => by simpa using mem i 1 : 1 ∈ A)) ▸
    Submodule.fg_iSup _ fun i => (Module.Finite.iff_fg.1 inferInstance).map _⟩

theorem nonempty_scalar (h : 0 < n) : Nonempty (Alg S n →ₐ[k] k) :=
  ⟨lift ⟨fun i => if i = 1 then 1 else 0, aeval 0, ⟨by simp +contextual [IsIdempotentElem], fun _ _ _ => by grind⟩, by simpa using h.ne', by simp, fun h _ => by
    simpa [MvPolynomial.constantCoeff_eq] using h.coeff_eq_zero (d := 0) (by simp)⟩⟩

theorem exists_restricts (S : X.System σ) (n : ℕ) (M : X.Rep Λ) :
    ∃ V f, (chart S n).Restricts M V f ∧ Nonempty (V ≃ₗ[Λ] ∀ i : Set.Ioc 0 (n : ℤ), M.Part (i.1 • S.deg)) := by
  let V := ∀ i : Set.Ioc 0 (n : ℤ), M.Part (i.1 • S.deg)
  let f (i : ℤ) : M.Part (i • S.deg) →ₗ[Λ] V := if h : i ∈ Set.Ioc 0 (n : ℤ) then .single Λ (fun i : Set.Ioc 0 (n : ℤ) => M.Part (i.1 • S.deg)) ⟨i, h⟩ else 0
  have fi (i : Set.Ioc 0 (n : ℤ)) (m) : f i m = Pi.single i m := by simp only [f, i.2, dite_true]; rfl
  have fo {i} (h : (n : ℤ) < i) : f i = 0 := dite_eq_right (by grind)
  have ext {a b : (Module.End Λ V)ᵐᵒᵖ} (h : ∀ i ∈ Set.Ioc 0 (n : ℤ), ∀ m, a.unop (f i m) = b.unop (f i m)) : a = b :=
    MulOpposite.unop_injective (LinearMap.pi_ext fun i m => by simpa only [fi] using h i i.2 m)
  let e (j : ℤ) : Module.End Λ V := .lsum Λ _ ℕ fun i => if i.1 = j then f i else 0
  let x (s) : Module.End Λ V := .lsum Λ _ ℕ fun i => f (i + 1) ∘ₗ M.mulPart (S.form s) _ _ (by simp [add_smul])
  have ef {i} (l : 0 < i) (j m) : e j (f i m) = if i = j then f i m else 0 := by
    obtain h | h := le_or_gt i n
    · rw [fi ⟨i, l, h⟩, LinearMap.lsum_piSingle, ← fi]; split_ifs <;> rfl
    · simp [fo h]
  have xf {i} (l : 0 < i) (s m) : x s (f i m) = f (i + 1) (M.mulPart (S.form s) _ _ (by simp [add_smul]) m) := by
    obtain h | h := le_or_gt i n
    · rw [fi ⟨i, l, h⟩, LinearMap.lsum_piSingle]; rfl
    · simp [fo h, fo (h.trans (lt_add_one i))]
  clear_value e x
  obtain ⟨F, hF⟩ := exists_algHom (k := k) (fun s => MulOpposite.op (x s)) fun s t => ext fun i h m => by
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Module.End.mul_apply, xf h.1, xf (add_pos h.1 one_pos)]
    exact congrArg _ (Rep.Part.ext (smul_comm (S.val t) (S.val s) m.1))
  have val {p : MvPolynomial σ k} {d : ℕ} (h : p.IsHomogeneous d) {i : ℤ} (l : 0 < i) (m) : ∃ m' : M.Part ((i + d) • S.deg), m'.1 = aeval S.val p • m.1 ∧ (F p).unop (f i m) = f (i + d) m' := by
    refine homogeneous_induction h (by rw [Nat.cast_zero, add_zero]; exact ⟨m, by simp⟩) (fun _ => ⟨0, by simp⟩) (fun _ _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by simp [p, q, add_smul]⟩)
      (fun _ c _ ⟨a, p⟩ => ⟨c • a, by simp [p]⟩) fun d p s _ ⟨a, q⟩ => ?_
    rw [Nat.cast_succ, ← add_assoc]
    exact ⟨M.mulPart (S.form s) _ _ (by simp [add_smul]) a, by simp [q, smul_smul, mul_comm], by simp [q, hF, xf (show 0 < i + d by omega)]⟩
  let r : Ray S n (Module.End Λ V)ᵐᵒᵖ := ⟨fun j => .op (e j), F, ⟨fun j => ext fun i h m => by simp +contextual [ef h.1, apply_ite (e j)],
    fun j l q => ext fun i h m => by simp [ef h.1, apply_ite (e l)]; grind⟩, ext fun i h m => by simp [ef h.1, h.1, h.2],
    fun j s => ext fun i h m => by simp [hF, ef h.1, xf h.1, ef (add_pos h.1 one_pos), apply_ite (x s)], fun q z => ext fun i h m => by
      obtain ⟨a, o, q⟩ := val q h.1 m
      simp_all only [zero_smul, Rep.Part.val_eq_zero, map_zero]; rfl⟩
  refine ⟨r.toMod, fun i => f i, ⟨fun i a b q => Pi.single_injective (M := fun i : Set.Ioc 0 (n : ℤ) => M.Part (i.1 • S.deg)) i ((fi i a).symm.trans (q.trans (fi i b))), fun i => ?_, ?_⟩, ⟨.refl ..⟩⟩
  · change _ = LinearMap.range (r.lift _).unop
    rw [lift_e]
    refine le_antisymm (by rintro _ ⟨m, rfl⟩; exact ⟨f i m, (ef i.2.1 ..).trans (ite_eq_left rfl)⟩) ?_
    rintro _ ⟨v, rfl⟩
    rw [← univ_sum_single (M := fun i : Set.Ioc 0 (n : ℤ) => M.Part (i.1 • S.deg)) v, map_sum]
    refine sum_mem fun j _ => show e i _ ∈ _ from ?_
    rw [← fi, ef j.2.1]
    split_ifs with q
    exacts [Subtype.ext q ▸ ⟨_, rfl⟩, zero_mem _]
  · rintro i ⟨j, l⟩ ⟨p, d, h, (rfl : _ = j)⟩ m m' q
    obtain ⟨a, o, w⟩ := val h i.2.1 m
    change (r.lift _).unop _ = _
    rw [lift_x, Rep.Part.ext (q.trans o.symm)]; exact w

theorem koszul_of_parts [Fintype σ] [LinearOrder σ] {Z : Variety k} {T : Z.System σ} {M : Z.Rep Λ} {V : WindowAlgebraModule k Λ (Alg S n)} (D : Set.Ioc 0 (n : ℤ) → Z.G) {y : Z.G}
    {g : ℤ} (l : 0 < g) (l' : g + Fintype.card σ ≤ n) (hD : ∀ i, D i = y + (i.1 - g) • T.deg) (f : ∀ i, M.Part (D i) →ₗ[Λ] V) (inj : ∀ i, Injective (f i))
    (act : ∀ s i j m m', i.1 + 1 = j.1 → m'.val = T.val s • m.val → V.act ((univ S n).x (.X s)) (f i m) = f j m') (h : ∀ p, M.KoszulExact T.form p y)
    (Q : ℤ → Submodule Λ V) (hQ : ∀ i, (f i).range = Q i) : Strand (fun s => (V.act ((univ S n).x (.X s))).toAddMonoidHom) fun U => (Q (g + #U)).toAddSubgroup := by
  let I (U : Finset σ) : Set.Ioc 0 (n : ℤ) := ⟨g + #U, by have := card_le_univ U; grind⟩
  have deg (U) : y + #U • T.deg = D (I U) := by simp [hD, I]
  let π (g) : M →+ M.Part g := .mk' (fun m => ⟨M.proj g m, M.proj_mem ..⟩) fun _ _ => Rep.Part.ext (map_add ..)
  have val {g m} (h : m ∈ M.deg g) : (π g m).1 = m := M.proj_of_mem h
  refine (strand_of_koszulExact h).map (fun U => (f (I U)).toAddMonoidHom.comp (π _)) (fun U => ?_) fun U s hs c hc => ?_
  · rw [← hQ (I U), deg]
    exact ⟨fun _ _ => ⟨_, rfl⟩, fun a p b q e => by rw [← val p, ← val q, inj _ e], by rintro _ ⟨m, rfl⟩; exact ⟨m.1, m.2, congrArg (f _) (Rep.Part.ext (val m.2))⟩⟩
  have : T.val s • c ∈ M.deg (y + #U • T.deg) := M.smul_mem' (T.mem s) hc (by rw [← card_erase_add_one hs]; module)
  exact ⟨this, act s _ _ _ _ (by simp [I, ← card_erase_add_one hs, add_assoc]) ((val (deg _ ▸ this)).trans (congrArg _ (val (deg _ ▸ hc)).symm))⟩

theorem koszul_of_restricts [Fintype σ] [LinearOrder σ] {M : X.Rep Λ} {V f} (r : (chart S n).Restricts M V f) {g : ℤ} (l : 0 < g) (l' : g + Fintype.card σ ≤ n)
    (h : ∀ p, M.KoszulExact S.form p (g • S.deg)) : Koszul V g :=
  koszul_of_parts _ l l' (fun _ => by module) f r.inj (fun s _ _ _ _ e q => r.act ⟨.X s, 1, MvPolynomial.isHomogeneous_X .., e⟩ _ _ (by simpa using q)) h
    (fun i => (V.act ((univ S n).e i)).range) r.range

end Ray
end GaussianCohomology.Window
