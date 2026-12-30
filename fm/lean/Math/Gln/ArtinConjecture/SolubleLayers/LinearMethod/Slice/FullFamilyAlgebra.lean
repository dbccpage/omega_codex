import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
namespace ArtinSoluble.L.SliceTheory.Diag
open Function Charts

theorem exists_common {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] (f : A →+* R) (f' : A →+* R') (h : ∀ a, IsUnit (f a) → IsUnit (f' a)) :
    ∃ (O : Type) (_ : CommRing O) (g : A →+* O) (j : O →+* R) (j' : O →+* R'), IsLocalHom j ∧ j.comp g = f ∧ j'.comp g = f' ∧ ∀ a, f a = 0 → f' a = 0 → g a = 0 := by
  let I := RingHom.ker f ⊓ RingHom.ker f'
  let k := Ideal.Quotient.lift I f fun _ m => m.1
  let M := (IsUnit.submonoid R).comap k
  have u : ∀ y : M, IsUnit (k y) := (·.2)
  have u' : ∀ y : M, IsUnit (Ideal.Quotient.lift I f' (fun _ m => m.2) y) := by rintro ⟨⟨a⟩, m⟩; exact h a m
  refine ⟨Localization M, inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk I), IsLocalization.lift u, IsLocalization.lift u', ⟨fun z v => ?_⟩,
    RingHom.ext fun a => IsLocalization.lift_eq u (Ideal.Quotient.mk I a), RingHom.ext fun a => IsLocalization.lift_eq u' (Ideal.Quotient.mk I a), fun a x y => ?_⟩
  · obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj M z
    refine isUnit_of_mul_isUnit_left (e ▸ IsLocalization.map_units (M := M) _ ⟨a, (?_ : IsUnit (k a))⟩)
    rw [← IsLocalization.lift_eq (S := Localization M) u, ← e, map_mul, IsLocalization.lift_eq]; exact v.mul s.2
  · rw [RingHom.comp_apply, (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 ⟨x, y⟩, map_zero]

theorem exists_torus {p : ℕ} [Fact p.Prime] {C : Type} [CommGroup C] [TopologicalSpace C] [IsFiniteZpModule p C] (s : Set C) :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G) (_ : IsMulTorsionFree G) (γ : C →ₜ* G), Surjective γ ∧ (∀ g ∈ s, γ g = 1) ∧
      ∀ (H : Type) [CommGroup H] [TopologicalSpace H] [T1Space H] [IsMulTorsionFree H] (f : C →ₜ* H), (∀ g ∈ s, f g = 1) → ∃ δ : G →ₜ* H, ∀ g, δ (γ g) = f g := by
  let N := (Subgroup.closure s).topologicalClosure
  have : IsClosed (N : Set C) := isClosed_closure
  refine ⟨(C ⧸ N) ⧸ CommGroup.torsion _, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(QuotientGroup.mk' _).comp (QuotientGroup.mk' N), continuous_quot_mk.comp continuous_quot_mk⟩, Quot.mk_surjective.comp Quot.mk_surjective,
    fun g m => congrArg QuotientGroup.mk ((QuotientGroup.eq_one_iff (N := N) g).2 (subset_closure (Subgroup.subset_closure m))), fun H _ _ _ _ f k => ?_⟩
  let f₁ := QuotientGroup.lift N f.toMonoidHom (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 k) (isClosed_singleton.preimage f.2))
  exact ⟨⟨QuotientGroup.lift _ f₁ fun x m => (f₁.isOfFinOrder m).eq_one', continuous_quot_lift _ (continuous_quot_lift _ f.2)⟩, fun _ => rfl⟩

variable {K ι σ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem cross_ne {r : ℕ} (hr : 2 ≤ r) {A : Bool × Finset (ι ⊕ σ ⊕ σ) → K} (h : G.Full (Sum.map id Sum.swap) r A) (q : ι) (z : σ ⊕ σ) :
    letI m t := A (t, {.inl q, .inr z}) - A (t, {.inl q}) * A (t, {.inr z}); m true ≠ 0 ∧ m true - m false ≠ 0 := by
  let u (t : Bool) : ι ⊕ σ ⊕ σ → K := Sum.elim 0 fun _ => t.toNat
  have s := h (fun t => .of fun i j => u t i - u t j) ⟨fun t i j => by cases i <;> cases j <;> simp [u], by
    refine le_trans (le_of_eq (congrArg _ ?_)) ((Matrix.rank_mul_le_left (.of fun i => ![u false i - u true i, -1])
      (.of ![1, u false - u true])).trans ((Matrix.rank_le_card_width _).trans hr))
    ext i j; simp [G.diff, Matrix.mul_apply]; ring⟩
  have one (N : Matrix (ι ⊕ σ ⊕ σ) _ K) (i) : pminor N {i} = N i i := by simp [pminor]
  have two (N : Matrix (ι ⊕ σ ⊕ σ) _ K) : pminor N {.inl q, .inr z} = N (.inl q) (.inl q) * N (.inr z) (.inr z) - N (.inl q) (.inr z) * N (.inr z) (.inl q) := by
    let e : Fin 2 ≃ ({.inl q, .inr z} : Finset (ι ⊕ σ ⊕ σ)) := .ofBijective ![⟨.inl q, by simp⟩, ⟨.inr z, by simp⟩]
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨by simp [Injective, Fin.forall_fin_two], by rw [Fintype.card_coe]; simp⟩)
    rw [pminor, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]; rfl
  let P (t : Bool) : MvPolynomial (Bool × Finset (ι ⊕ σ ⊕ σ)) ℤ := .X (t, {.inl q, .inr z}) - .X (t, {.inl q}) * .X (t, {.inr z})
  exact ⟨by simpa [P, G.polys, one, two, u] using s (P true), by simpa [P, G.polys, one, two, u] using s (P true - P false)⟩

omit [DecidableEq ι] in
open Polynomial in
theorem exists_slope [Infinite K] (α : Bool → K) (u v c : Bool → ι → K)
    (h : ∀ q, letI m t := u t q - v t q * α t; m true ≠ 0 ∧ m true - m false ≠ 0) :
    ∃ b, (∀ t, α t + b ≠ 0) ∧ ∀ q, letI d t := c t q + (α t + b)⁻¹ * (u t q + v t q * b); d true ≠ 0 ∧ d true - d false ≠ 0 := by
  have den (t) : ∀ᶠ b in Filter.cofinite, α t + b ≠ 0 := (Filter.eventually_cofinite_ne (-α t)).mono fun b n e => n (by linear_combination e)
  have key (c m n : K) (h : m - n ≠ 0) : ∀ᶠ b in Filter.cofinite, c * (α true + b) * (α false + b) + m * (α false + b) - n * (α true + b) ≠ 0 := by
    have ne (x y z : K) (h : x = 0 → y ≠ 0) : C x * X ^ 2 + C y * X + C z ≠ 0 := fun e =>
      h (by simpa using congrArg (coeff · 2) e) (by simpa using congrArg (coeff · 1) e)
    exact (finite_setOf_isRoot (ne c (c * (α true + α false) + m - n) (c * α true * α false + m * α false - n * α true)
      fun e => by simpa [e])).eventually_cofinite_notMem.mono fun b k e => k (by simp; linear_combination e)
  refine ((Filter.eventually_all.2 den).and (Filter.eventually_all.2 fun q => ?_)).exists
  filter_upwards [den true, den false, key (c true q + v true q) _ _ (sub_ne_zero.2 (h q).1),
    key (c true q + v true q - c false q - v false q) _ _ (h q).2] with b x y k l
  exact ⟨fun e => k (by field_simp at e; linear_combination (α false + b) * e), fun e => l (by field_simp at e; linear_combination e)⟩

end ArtinSoluble.L.SliceTheory.Diag
