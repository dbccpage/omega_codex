import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Basic
import Gln.ArtinConjecture.SolubleLayers.GaussianForms.GaussianClosure
import Gln.ArtinConjecture.SolubleLayers.GaussianForms.AffineMinors
namespace ArtinSoluble.L.Purity₂
open PreBlocks
variable {k Γ : Type} [Field k] [Group Γ] {B : Blocks k Γ} {L : Subgroup Γ} {χ : Γ → kˣ} {f : B.Pt → k}
  {x d : B.Pt} {s : B.S} {T : Set B.S} {G G' : B.Mat}
  {σ m n : Type} [Fintype σ] [DecidableEq σ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

variable (B L χ σ m n) in
structure Coords where
  slot : σ → B.S
  r : m → σ
  c : n → σ
  φ : m → B.X → k
  e : n → B.Pt
  isRow : ∀ i, B.IsRow L χ (slot (r i)) (φ i)
  isCol : ∀ j, B.IsCol L χ (slot (c j)) (e j)

namespace Coords
variable (A : Coords B L χ σ m n)

def pt (w : Matrix m n k) : B.Pt := ∑ i, ∑ j, w i j • A.φ i • A.e j

def mat (G : B.Mat) : Matrix n m k := .of fun j i => G (A.slot (A.c j)) (A.e j) (A.φ i)

structure IsBasis (T : Set B.S) : Prop where
  mem : ∀ a, A.slot a ∈ T
  inj : ∀ a b, A.slot a ∈ orb L (A.slot b) → a = b
  surj : ∀ s ∈ T, ∃ a, s ∈ orb L (A.slot a)
  indφ : LinearIndependent k A.φ
  linearIndependent₂ : LinearIndependent k A.e
  spanφ : ∀ a φ, B.IsRow L χ (A.slot a) φ → ∃ u : m → k, (∀ i, A.r i ≠ a → u i = 0) ∧ φ = ∑ i, u i • A.φ i
  span_e : ∀ a e, B.IsCol L χ (A.slot a) e → ∃ v : n → k, (∀ j, A.c j ≠ a → v j = 0) ∧ e = ∑ j, v j • A.e j

theorem exists_basis [L.FiniteIndex] (hχ : IsChar L χ) (T : Set B.S) :
    ∃ (a b c : ℕ) (A : Coords B L χ (Fin a) (Fin b) (Fin c)), A.IsBasis T := by
  obtain ⟨a, v, mem, inj, surj⟩ := B.exists_slot_reps L T
  have key : ∀ {M : Type} [AddCommGroup M] [Module k M] (R : Fin a → Submodule k (B.X → M)), (∀ i, FiniteDimensional k (R i)) → (∀ i, ∀ u ∈ R i, B.VanishesOutsideSlots (orb L (v i)) u) →
      ∃ (b : ℕ) (r : Fin b → Fin a) (φ : Fin b → B.X → M), (∀ i, φ i ∈ R (r i)) ∧ LinearIndependent k φ ∧
        ∀ a, ∀ x ∈ R a, ∃ u : Fin b → k, (∀ i, r i ≠ a → u i = 0) ∧ x = ∑ i, u i • φ i := by
    intro M _ _ R _ on
    have b := fun i => Module.finBasis k (R i)
    have e := (Finite.equivFin (Σ i, Fin (Module.finrank k (R i)))).symm
    have li : LinearIndependent k fun j : Σ i, Fin (Module.finrank k (R i)) => (b j.1 j.2).1 := Fintype.linearIndependent_iff.2 fun u z ⟨i, j⟩ => by
      refine Fintype.linearIndependent_iff.1 (b i).linearIndependent (u ⟨i, ·⟩) (Subtype.ext (funext fun r => ?_)) j
      refine (em (B.slot r ∈ orb L (v i))).elim (fun o => ?_) (on i _ (Subtype.prop _) r)
      have : ∑ i, (∑ j, u ⟨i, j⟩ • b i j).1 r = 0 := by simpa [Fintype.sum_sigma] using congrFun z r
      rwa [Fintype.sum_eq_single i fun l n => on l _ (Subtype.prop _) r fun o' => n (inj _ _ (orb_subset o (orb_symm o')))] at this
    refine ⟨_, fun i => (e i).1, _, fun i => (b _ (e i).2).2, li.comp e e.injective, fun i x h => ?_⟩
    obtain ⟨u, z, eq⟩ := (Finsupp.mem_span_image_iff_linearCombination k (x := x) (v := fun j => (b _ (e j).2).1) (s := {j | (e j).1 = i})).1
      (Submodule.span_mono (by
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact (e.surjective.exists (p := fun l => l.1 = i ∧ (b _ l.2).1 = (b i j).1)).1 ⟨⟨i, j⟩, rfl, rfl⟩)
        (Submodule.apply_mem_span_image_of_mem_span (R i).subtype ((b i).mem_span ⟨x, h⟩)))
    exact ⟨u, (Finsupp.mem_supported' k u).1 z, eq.symm.trans (u.sum_fintype _ (by simp))⟩
  obtain ⟨b, r, φ, h1, h2, h3⟩ := key (fun i => B.rowSpace L χ (v i)) inferInstance fun _ _ h => h.on
  obtain ⟨c, s, e, k1, k2, k3⟩ := key (fun i => B.colSpace L χ (v i)) (fun _ => finite_colSpace hχ _) fun _ _ h => h.on
  exact ⟨a, b, c, ⟨v, r, s, φ, e, h1, k1⟩, mem, inj, surj, h2, k2, h3, k3⟩

section
omit [Fintype σ] [DecidableEq σ]
set_option linter.unusedSectionVars false
@[simp] theorem pt_zero : A.pt 0 = 0 := by simp [pt]
theorem pt_add (v w) : A.pt (v + w) = A.pt v + A.pt w := by simp [pt, add_smul, Finset.sum_add_distrib]
theorem pt_smul (t : k) (w) : A.pt (t • w) = t • A.pt w := by simp [pt, mul_smul, Finset.smul_sum]
theorem pt_vecMulVec (u v) : A.pt (.vecMulVec u v) = (∑ i, u i • A.φ i) • ∑ j, v j • A.e j := by
  simp only [pt, Finset.sum_smul_sum, Matrix.vecMulVec_apply]
  exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by ext; simp; module
theorem isRow_sum {a} {u : m → k} (h : ∀ i, A.r i ≠ a → u i = 0) : B.IsRow L χ (A.slot a) (∑ i, u i • A.φ i) :=
  (B.rowSpace L χ _).sum_mem fun i _ => (em (A.r i = a)).elim (fun e => e ▸ (A.isRow i).smul _) fun n => by simp [h i n]
theorem isCol_sum {a} {u : n → k} (h : ∀ i, A.c i ≠ a → u i = 0) : B.IsCol L χ (A.slot a) (∑ i, u i • A.e i) :=
  (B.colSpace L χ _).sum_mem fun i _ => (em (A.c i = a)).elim (fun e => e ▸ (A.isCol i).smul _) fun n => by simp [h i n]
theorem pt_rows (w) : A.pt w = ∑ i, A.φ i • ∑ j, w i j • A.e j := by simp only [pt, Finset.smul_sum, smul_comm (w _ _)]
theorem pt_mem (hT : ∀ a, A.slot a ∈ T) {w} (hw : Lin.Blk A.r A.c w) : A.pt w ∈ B.dirs L χ T :=
  A.pt_rows w ▸ sum_mem fun i _ => (A.isRow i).smul_mem_directions_of_mem (A.isCol_sum fun j n => hw i j n.symm) (hT _)
theorem inv_pt (w) : Inv L (A.pt w) := .sum fun i _ => .sum fun j _ => ((A.isRow i).inv_smul (A.isCol j)).smul _
variable {A}
theorem IsBasis.rankOne (hA : A.IsBasis T) {φ e} (h : s ∈ T ∧ B.IsRow L χ s φ ∧ B.IsCol L χ s e) :
    ∃ (u : m → k) (v : n → k), Lin.Blk A.r A.c (.vecMulVec u v) ∧ φ = ∑ i, u i • A.φ i ∧ e = ∑ j, v j • A.e j := by
  obtain ⟨a, o⟩ := hA.surj s h.1
  obtain ⟨u, hu, eu⟩ := hA.spanφ a φ (h.2.1.of_mem o)
  obtain ⟨v, hv, ev⟩ := hA.span_e a e (h.2.2.of_mem o)
  exact ⟨u, v, fun i j n => mul_eq_zero.2 ((n.ne_or_ne a).imp (hu i) (hv j)), eu, ev⟩
theorem IsBasis.exists_pt (hA : A.IsBasis T) (hd : d ∈ B.dirs L χ T) : ∃ w, Lin.Blk A.r A.c w ∧ A.pt w = d :=
  dirs_induction_row_smul_col (P := fun d => ∃ w, Lin.Blk A.r A.c w ∧ A.pt w = d) hd ⟨0, fun _ _ _ => rfl, A.pt_zero⟩
    (by rintro _ - _ - ⟨u, a, rfl⟩ ⟨v, b, rfl⟩; exact ⟨_, a.add b, A.pt_add u v⟩) fun _ i _ _ a b => by
      obtain ⟨u, v, h, rfl, rfl⟩ := hA.rankOne ⟨i, a, b⟩; exact ⟨_, h, A.pt_vecMulVec u v⟩
end

theorem isForm [CharZero k] (h : B.IsForm L χ f) (hx : Inv L x) :
    ∃ F : Matrix m n k → k, Lin.IsForm F ∧ ∀ w, Lin.Blk A.r A.c w → f (x + A.pt w) = F w := 
  Lin.exists_isForm (g := fun w => f (x + A.pt w)) fun a u v hu hv w t => by
    simpa only [pt_add, pt_smul, pt_vecMulVec, add_assoc] using h.affine _ _ _ _ (hx.add (A.inv_pt w)) (A.isRow_sum hu) (A.isCol_sum hv) t

omit [Fintype σ] [DecidableEq σ] in
theorem lifts (hT : ∀ a, A.slot a ∈ T) (h : B.Lifts L χ T f x G) {w} (hw : Lin.Blk A.r A.c w) :
    f (x + A.pt w) = f x * (1 + w * A.mat G).det := by
  have e := (Fintype.equivFin m).symm
  rw [pt_rows, ← e.sum_comp, h _ _ _ _ fun i => ⟨hT _, A.isRow (e i), A.isCol_sum fun j n => hw (e i) j n.symm⟩, ← Matrix.det_submatrix_equiv_self e]
  congr 2; ext i j; simp [Matrix.one_apply, Matrix.mul_apply, mat]
  exact Fintype.sum_congr _ _ fun l => (em (A.r (e i) = A.c l)).elim (fun q => by rw [q]) fun n => by simp [hw _ _ n]

variable {A}

theorem IsBasis.exists_lifts (hA : A.IsBasis T) {M : Matrix n m k}
    (h : ∀ w, Lin.Blk A.r A.c w → f (x + A.pt w) = f x * (1 + w * M).det) :
    ∃ G, B.Lifts L χ T f x G ∧ Inv L G ∧ A.mat G = M := by
  obtain ⟨p, hp⟩ := (Fintype.linearCombination k A.φ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA.indφ.fintypeLinearCombination_injective)
  obtain ⟨q, hq⟩ := (Fintype.linearCombination k A.e).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA.linearIndependent₂.fintypeLinearCombination_injective)
  replace hp : ∀ u : m → k, p (∑ i, u i • A.φ i) = u := DFunLike.congr_fun hp
  replace hq : ∀ u : n → k, q (∑ i, u i • A.e i) = u := DFunLike.congr_fun hq
  refine ⟨fun _ => (M.toLinearMap₂' k).compl₁₂ q p, fun N s φ e ok => ?_, fun _ _ _ => rfl, ?_⟩
  · choose u v bl eu ev using fun i => hA.rankOne (ok i)
    have eq : (Matrix.of u).transpose * Matrix.of v = ∑ i, .vecMulVec (u i) (v i) := by ext; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have : A.pt ((Matrix.of u).transpose * Matrix.of v) = ∑ i, φ i • e i := by
      simp only [eq, eu, ev, ← pt_vecMulVec]; exact map_sum (AddMonoidHom.mk' A.pt A.pt_add) _ _
    rw [← this, h ((Matrix.of u).transpose * Matrix.of v) (fun i j n => by rw [eq, Matrix.sum_apply]; exact Finset.sum_eq_zero fun l _ => bl l i j n), Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc]
    simp only [LinearMap.compl₁₂_apply, eu, ev, hp, hq, Matrix.toLinearMap₂'_apply']; rfl
  · ext j i
    have a : p (A.φ i) = Pi.single i 1 := by simpa using hp (Pi.single i 1)
    have b : q (A.e j) = Pi.single j 1 := by simpa using hq (Pi.single j 1)
    simp [mat, a, b, Matrix.toLinearMap₂'_apply']

theorem IsBasis.gauge (hA : A.IsBasis T) (hG : Inv L G) (hG' : Inv L G') (c : σ → kˣ)
    (h : ∀ j i, A.mat G' j i = (c (A.c j) / c (A.r i) : k) * A.mat G j i) : B.Gauge L χ T G G' := by
  have inj : Function.Injective fun a => orb L (A.slot a) := fun a b e => hA.inj a b (e.subset mem_orb_self)
  refine ⟨fun s => Function.extend (fun a => orb L (A.slot a)) c 1 (orb L s), fun l i s => by simp only [orb_eq (s := s) ⟨l, i, rfl⟩], fun s i s' j e φ he hφ => ?_⟩
  obtain ⟨a, o⟩ := hA.surj s i
  obtain ⟨b, o'⟩ := hA.surj s' j
  obtain ⟨u, hu, rfl⟩ := hA.spanφ b φ (hφ.of_mem o')
  obtain ⟨v, hv, rfl⟩ := hA.span_e a e (he.of_mem o)
  simp only [orb_eq o, orb_eq o', inj.extend_apply, hG.eq o, hG'.eq o, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  rcases ne_or_eq (A.r i) b with n | rfl
  · simp [hu i n]
  rcases ne_or_eq (A.c j) a with n | rfl
  · simp [hv j n]
  simp only [mat, Matrix.of_apply] at h
  simp [h]; ring

end Coords

namespace PreBlocks

theorem Lifts.pureAt [Infinite k] (h : B.Lifts L χ T f x G) (hs : s ∈ T) (hd : d ∈ B.dirs L χ T) : B.PureAt L χ s f (x + d) := by
  intro φ φ' e e' a a' b b'
  obtain ⟨N, t, u, v, ok, rfl⟩ := exists_sum_row_smul_col_of_mem_dirs hd
  let r : Fin N ⊕ Bool → T := Sum.elim (fun i => ⟨t i, (ok i).1⟩) fun _ => ⟨s, hs⟩
  let A : Coords B L χ T (Fin N ⊕ Bool) (Fin N ⊕ Bool) := ⟨(↑), r, r, Sum.elim u (cond · φ' φ), Sum.elim v (cond · e' e),
    by rintro (i | _ | _); exacts [(ok i).2.1, a, a'], by rintro (i | _ | _); exacts [(ok i).2.2, b, b']⟩
  obtain ⟨w, hw, ew⟩ : ∃ w, Lin.Blk A.r A.c w ∧ A.pt w = ∑ i, u i • v i :=
    ⟨.diagonal (Sum.elim 1 0), fun i j n => Matrix.diagonal_apply_ne _ (ne_of_apply_ne r n), by simp [Coords.pt, Matrix.diagonal_apply, A]⟩
  let δ : Bool → Fin N ⊕ Bool → k := fun i => Pi.single (.inr i) 1
  have bl : ∀ i j, Lin.Blk A.r A.c (.vecMulVec (δ i) (δ j)) := by rintro _ _ (i | i) (j | j) <;> simp [δ, Matrix.vecMulVec_apply, A, r]
  have pt : ∀ i j, A.pt (.vecMulVec (δ i) (δ j)) = cond i φ' φ • cond j e' e := fun i j => by
    simp only [A.pt_vecMulVec, δ, Fintype.sum_single_smul, one_smul]; rfl
  have l := fun {w} (k : Lin.Blk A.r A.c w) => (A.lifts (fun a => a.2) h k).symm
  have := Lin.hess_det (f x) (A.mat G) w (δ false) (δ true) (δ true) (δ false)
  simp only [Lin.der] at this
  rw [l ((hw.add (bl _ _)).add (bl _ _)), l hw] at this
  simp only [l (hw.add (bl _ _)), A.pt_add, pt, ew, cond_true, cond_false, ← add_assoc] at this
  simp only [defect, mix]; linear_combination this

theorem Lifts.move [L.FiniteIndex] (hχ : IsChar L χ) (h : B.Lifts L χ T f x G) (hd : d ∈ B.dirs L χ T) (ne : f (x + d) ≠ 0) :
    ∃ G', B.Lifts L χ T f (x + d) G' := by
  obtain ⟨_, _, _, A, hA⟩ := Coords.exists_basis hχ T
  obtain ⟨u, hu, rfl⟩ := hA.exists_pt hd
  obtain ⟨M, e⟩ := Lin.exists_det_add_mul_recenter (A.lifts hA.mem h hu ▸ ne)
  exact (hA.exists_lifts (f := f) (M := M) fun w hw => by rw [add_assoc, ← A.pt_add, A.lifts hA.mem h (hu.add hw), A.lifts hA.mem h hu, e]).imp fun _ => And.left

theorem IsForm.lifts_of_pure [CharZero k] (h : B.IsForm L χ f) (hx : Inv L x) (ne : f x ≠ 0)
    (pure : ∀ d ∈ B.dirs L χ {s}, B.PureAt L χ s f (x + d)) : ∃ G, B.Lifts L χ {s} f x G := by
  have := h.finite
  obtain ⟨_, _, _, A, hA⟩ := Coords.exists_basis h.isChar {s}
  have eq : ∀ a, A.slot a = s := hA.mem
  have bl : ∀ w : Matrix _ _ k, Lin.Blk A.r A.c w := fun _ _ _ n => (n (hA.inj _ _ (by rw [eq, eq]; exact mem_orb_self))).elim
  obtain ⟨F, hF, e⟩ := A.isForm h hx
  have r : ∀ u : _ → k, B.IsRow L χ s (∑ i, u i • A.φ i) := fun u => (B.rowSpace L χ s).sum_mem fun i _ => eq _ ▸ (A.isRow i).smul (u i)
  have c : ∀ u : _ → k, B.IsCol L χ s (∑ i, u i • A.e i) := fun u => (B.colSpace L χ s).sum_mem fun i _ => eq _ ▸ (A.isCol i).smul (u i)
  obtain ⟨M, e⟩ := Lin.HessEq.decomposable (g := fun w => f (x + A.pt w)) (fun w _ u u' v' v => by
    have := pure _ (A.pt_mem hA.mem (bl w)) _ _ _ _ (r u) (r u') (c v) (c v')
    simp only [Lin.der, defect, mix, A.pt_add, A.pt_vecMulVec, ← add_assoc] at this ⊢
    linear_combination this) (hF.congr fun w => (e w (bl w)).symm) (by simpa using ne)
  exact (hA.exists_lifts (f := f) (x := x) (M := M) fun w _ => by simpa using e w).imp fun _ => And.left

theorem IsForm.exists_equation [CharZero k] [IsAlgClosed k] (h : B.IsForm L χ f) (hx : Inv L x) (ne : f x ≠ 0)
    (no : ∀ G, ¬ B.Lifts L χ T f x G) : ∃ (a : ℕ) (y : Fin a → B.Pt) (P : MvPolynomial (Fin a) k), (∀ i, y i ∈ B.dirs L χ T) ∧
    P.eval (fun i => f (x + y i)) ≠ 0 ∧ ∀ g x', (g x' ≠ 0 → ∃ G, B.Lifts L χ T g x' G) → P.eval (fun i => g (x' + y i)) = 0 := by
  have := h.finite
  obtain ⟨_, _, _, A, hA⟩ := Coords.exists_basis h.isChar T
  have := mt (Lin.lemma6 (r := A.r) (s := A.c) (F := fun w => f (x + A.pt w))) fun g => by
    obtain ⟨M, e⟩ := Lin.isGaussian_iff.1 g 0 (fun _ _ _ => rfl) (by simpa using ne)
    exact (hA.exists_lifts (f := f) (x := x) (M := M) (by simpa using e)).elim fun G k => no G k.1
  push Not at this
  obtain ⟨P, z, n⟩ := this
  obtain ⟨a, w, -, Q, e⟩ := (MvPolynomial.X (R := k) (σ := {w : Matrix _ _ k // Lin.Blk A.r A.c w}) ⟨0, fun _ _ _ => rfl⟩ * P).exists_fin_rename
  have ev : ∀ (g : B.Pt → k) x, Q.eval (fun i => g (x + A.pt (w i))) = g x * P.eval fun w => g (x + A.pt w.1) := fun g x => by
    simpa [MvPolynomial.eval_rename, Function.comp_def] using congrArg (MvPolynomial.eval fun w => g (x + A.pt w.1)) e.symm
  refine ⟨a, fun i => A.pt (w i), Q, fun i => A.pt_mem hA.mem (w i).2, ev f x ▸ mul_ne_zero ne n, fun g x' k => ?_⟩
  rw [ev, mul_eq_zero, or_iff_not_imp_left]
  exact fun n => (k n).elim fun G l => z (fun w => g (x' + A.pt w)) ⟨_, _, _, fun _ => A.lifts hA.mem l⟩

end PreBlocks
end ArtinSoluble.L.Purity₂
