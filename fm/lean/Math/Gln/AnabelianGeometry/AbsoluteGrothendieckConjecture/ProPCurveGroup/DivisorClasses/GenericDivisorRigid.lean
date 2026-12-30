import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.GenericPointDimension

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

def embeddingDivisor (hι : IsConstExt k k' ι) {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) : Dv k' M' :=
  ∑ i, Finsupp.single (embeddingPlace hι (φ i)) 1

def isIndependentEmbeddings {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) : Prop :=
  AlgebraicIndependent k (fun i => φ i (algebraMap (RatFunc k) M RatFunc.X))

open Classical in
def embeddingValues {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) : Finset k' :=
  Finset.univ.image (fun i => φ i (algebraMap (RatFunc k) M RatFunc.X))

theorem embeddingDivisor_succ (hι : IsConstExt k k' ι) {n : ℕ} (φ : Fin (n + 1) → (M →ₐ[k] k')) :
    embeddingDivisor (M' := M') hι φ = embeddingDivisor hι (fun i => φ (Fin.castSucc i)) + Finsupp.single (embeddingPlace hι (φ (Fin.last n))) 1 :=
  Fin.sum_univ_castSucc _

theorem deg_embeddingDivisor (hι : IsConstExt k k' ι) {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) :
    deg (embeddingDivisor (M' := M') hι φ) = n := by
  induction n with
  | zero => simp [embeddingDivisor, deg_zero]
  | succ n ih => rw [embeddingDivisor_succ, deg_add, ih, deg_single]; push_cast; ring

theorem embeddingDivisor_nonneg (hι : IsConstExt k k' ι) {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) :
    0 ≤ embeddingDivisor (M' := M') hι φ :=
  Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.mpr zero_le_one

theorem constantActDivisor_embeddingDivisor (H : isConstantExtensionAction ι act) {T : Set k'} {τ : k' ≃ₐ[k] k'} (hτ : fixesAlgebraicOver T τ) {n : ℕ}
    (φ : Fin n → (M →ₐ[k] k')) (hφ : ∀ i, φ i (algebraMap (RatFunc k) M RatFunc.X) ∈ T) :
    constantActDivisor act τ (embeddingDivisor H.ext φ) = embeddingDivisor H.ext φ := by
  unfold constantActDivisor embeddingDivisor
  rw [Finsupp.mapDomain_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_single, constantActPlace_embeddingPlace_of_fixes H hτ _ (hφ i)]

theorem mem_embeddingValues {n : ℕ} (φ : Fin n → (M →ₐ[k] k')) (i : Fin n) :
    φ i (algebraMap (RatFunc k) M RatFunc.X) ∈ (embeddingValues φ : Set k') := by
  classical
  simp only [embeddingValues, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact ⟨i, rfl⟩

theorem Ind_last {n : ℕ} (φ : Fin (n + 1) → (M →ₐ[k] k')) (h : isIndependentEmbeddings φ) :
    Transcendental (IntermediateField.adjoin k (embeddingValues (fun i => φ (Fin.castSucc i)) : Set k'))
      (φ (Fin.last n) (algebraMap (RatFunc k) M RatFunc.X)) := by
  classical
  rw [IntermediateField.transcendental_adjoin_iff]
  have h1 := h.transcendental_adjoin (s := Set.range Fin.castSucc) (i := Fin.last n)
    (by rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj)
  have hset : (embeddingValues (fun i => φ (Fin.castSucc i)) : Set k') =
      (fun i => φ i (algebraMap (RatFunc k) M RatFunc.X)) '' Set.range Fin.castSucc := by
    simp only [embeddingValues, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  rw [hset]
  exact h1

theorem constantActDivisor_canonical (H : isConstantExtensionAction ι act) (σ : k' ≃ₐ[k] k') : constantActDivisor act σ (dw k' (1 : M')) = dw k' (1 : M') := by
  rw [ex_K H.ext, constantActDivisor_lift H]

theorem dim_canonical_sub_embeddingDivisor_add (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') : ∀ (n : ℕ) (φ : Fin n → (M →ₐ[k] k')),
    isIndependentEmbeddings φ → n ≤ gen k' M' → dm k' (LL (dw k' (1 : M') - embeddingDivisor H.ext φ)) + n = gen k' M'
  | 0, φ, _, _ => by
    have h1 := formsWithDivisorGe_eq_riemannRoch_canonical_sub (0 : Dv k' M')
    unfold gen
    rw [h1]
    simp [embeddingDivisor]
  | n + 1, φ, h, hn => by
    have ih := dim_canonical_sub_embeddingDivisor_add H B n (fun i => φ (Fin.castSucc i)) (h.comp _ (Fin.castSucc_injective n)) (by omega)
    have hE : ∀ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (embeddingValues (fun i => φ (Fin.castSucc i)) : Set k') τ →
        constantActDivisor act τ (dw k' (1 : M') - embeddingDivisor H.ext (fun i => φ (Fin.castSucc i))) =
          dw k' (1 : M') - embeddingDivisor H.ext (fun i => φ (Fin.castSucc i)) := fun τ hτ => by
      rw [constantActDivisor_sub H, constantActDivisor_canonical H, constantActDivisor_embeddingDivisor H hτ _ (mem_embeddingValues _)]
    have hd := dim_sub_generic_point_add_one H B _ _ hE (φ (Fin.last n)) (Ind_last φ h) (by omega)
    rw [embeddingDivisor_succ, sub_add_eq_sub_sub]
    omega

theorem gen_l (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (φ : Fin (gen k' M') → (M →ₐ[k] k'))
    (h : isIndependentEmbeddings φ) : dm k' (LL (embeddingDivisor H.ext φ)) = 1 := by
  have hw := dim_canonical_sub_embeddingDivisor_add H B _ φ h le_rfl
  have hr := riemann_roch₂ (embeddingDivisor H.ext φ)
  rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, deg_embeddingDivisor] at hr
  omega

theorem hasOnlyConstantSections_of_dim_eq_one (D : Dv k' M') (hD : 0 ≤ D) (h : dm k' (LL D) = 1) : hasOnlyConstantSections D := by
  intro f hf
  have h1 : (1 : M') ∈ RiemannRochSubspace₄ D := Submodule.subset_span (show (1 : M') ∈ LL D from Or.inr fun V => by
    rw [ord_one]; have := hD V; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : RiemannRochSubspace₄ D) (by simp)).mp
    (by rw [← dim_eq_finrank_riemannRochSpace]; exact h) ⟨f, Submodule.subset_span hf⟩
  refine ⟨c, ?_⟩
  have h2 := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at h2
  rw [← h2, Algebra.smul_def, mul_one]

theorem gen_cst (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (φ : Fin (gen k' M') → (M →ₐ[k] k'))
    (h : isIndependentEmbeddings φ) : hasOnlyConstantSections (embeddingDivisor H.ext φ) :=
  hasOnlyConstantSections_of_dim_eq_one _ (embeddingDivisor_nonneg H.ext φ) (gen_l H B φ h)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
