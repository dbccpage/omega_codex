import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.ActionOnDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.Transcendence

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {M' : Type} [Field M']
  [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M'] [IsScalarTower k' (RatFunc k') M']
  {ι : M →+* M'} {act : (k' ≃ₐ[k] k') →* RingAut M'}

def fixesAlgebraicOver (T : Set k') (τ : k' ≃ₐ[k] k') : Prop :=
  ∀ c : k', IsAlgebraic (IntermediateField.adjoin k T) c → τ c = c

variable (k M k') in
structure hasGenericEmbeddings : Prop where
  ex : ∀ T : Finset k', ∃ φ : M →ₐ[k] k',
    Transcendental (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X))
  tr : ∀ (T : Finset k') (φ ψ : M →ₐ[k] k'),
    Transcendental (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) →
    Transcendental (IntermediateField.adjoin k (T : Set k')) (ψ (algebraMap (RatFunc k) M RatFunc.X)) →
    ∃ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (T : Set k') τ ∧ ∀ a : M, τ (φ a) = ψ a

theorem fixesAlgebraicOver_inv {T : Set k'} {τ : k' ≃ₐ[k] k'} (h : fixesAlgebraicOver T τ) : fixesAlgebraicOver T τ⁻¹ := fun c hc => by
  have := h c hc
  conv_lhs => rw [← this]
  exact τ.symm_apply_apply c

theorem isAlgebraic_of_finite_embedding_orbit (B : hasGenericEmbeddings k M k') (T : Finset k') (φ : M →ₐ[k] k') (S : Set (M →ₐ[k] k')) (hS : S.Finite)
    (h : ∀ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (T : Set k') τ → (τ : k' →ₐ[k] k').comp φ ∈ S) :
    IsAlgebraic (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) := by
  classical
  by_contra hφ
  obtain ⟨ψ, hψ⟩ := B.ex (T ∪ hS.toFinset.image (fun ψ => ψ (algebraMap (RatFunc k) M RatFunc.X)))
  have hψT : Transcendental (IntermediateField.adjoin k (T : Set k')) (ψ (algebraMap (RatFunc k) M RatFunc.X)) :=
    fun hal => hψ (isAlgebraic_adjoin_mono (by simp) hal)
  obtain ⟨τ, hτ, hτφ⟩ := B.tr T φ ψ hφ hψT
  have hmem : ψ ∈ S := by
    have h1 : (τ : k' →ₐ[k] k').comp φ = ψ := AlgHom.ext hτφ
    rw [← h1]
    exact h τ hτ
  refine hψ (isAlgebraic_adjoin_of_mem₂ ?_)
  simp only [Finset.coe_union, Finset.coe_image, Set.Finite.coe_toFinset]
  exact Or.inr ⟨ψ, hmem, rfl⟩

theorem isAlgebraic_of_finite_place_orbit (H : isConstantExtensionAction ι act) (B : hasGenericEmbeddings k M k') (T : Finset k') (φ : M →ₐ[k] k')
    (S : Set (Place k' M')) (hS : S.Finite)
    (h : ∀ τ : k' ≃ₐ[k] k', fixesAlgebraicOver (T : Set k') τ → constantActPlace act τ (embeddingPlace H.ext φ) ∈ S) :
    IsAlgebraic (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) :=
  isAlgebraic_of_finite_embedding_orbit B T φ {ψ | embeddingPlace H.ext ψ ∈ S}
    (hS.preimage fun ψ _ χ _ h => embeddingPlace_inj H.ext h) fun τ hτ => by
      show embeddingPlace H.ext _ ∈ S
      rw [← P_pt H]
      exact h τ hτ

theorem constantActPlace_embeddingPlace_of_fixes (H : isConstantExtensionAction ι act) {T : Set k'} {τ : k' ≃ₐ[k] k'} (hτ : fixesAlgebraicOver T τ) (φ : M →ₐ[k] k')
    (hφ : φ (algebraMap (RatFunc k) M RatFunc.X) ∈ T) : constantActPlace act τ (embeddingPlace H.ext φ) = embeddingPlace H.ext φ := by
  rw [P_pt H]
  congr 1
  exact AlgHom.ext fun a => apply_algHom_eq_of_fixes_algebraic φ T hφ τ hτ a

open Classical in
def coordinateValueAtPlace₂ (hι : IsConstExt k k' ι) (V : Place k' M') : k' :=
  if h : ∃ φ : M →ₐ[k] k', V = embeddingPlace hι φ then h.choose (algebraMap (RatFunc k) M RatFunc.X) else 0

theorem coordinate_point_eq_apply_X (hι : IsConstExt k k' ι) (φ : M →ₐ[k] k') :
    coordinateValueAtPlace₂ hι (embeddingPlace hι φ) = φ (algebraMap (RatFunc k) M RatFunc.X) := by
  have h : ∃ ψ : M →ₐ[k] k', embeddingPlace hι φ = embeddingPlace hι ψ := ⟨φ, rfl⟩
  unfold coordinateValueAtPlace₂
  rw [dif_pos h, ← embeddingPlace_inj hι h.choose_spec]

open Classical in
def coordinateValuesOfDivisor (hι : IsConstExt k k' ι) (D : Dv k' M') : Finset k' := D.support.image (coordinateValueAtPlace₂ hι)

theorem place_action_eq_self_of_coordinateValue_mem (H : isConstantExtensionAction ι act) {T : Set k'} {τ : k' ≃ₐ[k] k'} (hτ : fixesAlgebraicOver T τ) (V : Place k' M')
    (hV : coordinateValueAtPlace₂ H.ext V ∈ T) : constantActPlace act τ V = V := by
  rcases place_eq_lift_or_embeddingPlace H.ext V with ⟨W, rfl⟩ | ⟨φ, rfl⟩
  · exact P_up H τ W
  · rw [coordinate_point_eq_apply_X] at hV
    exact constantActPlace_embeddingPlace_of_fixes H hτ φ hV

theorem divisor_action_eq_self_of_coordinateValues_subset (H : isConstantExtensionAction ι act) {T : Set k'} {τ : k' ≃ₐ[k] k'} (hτ : fixesAlgebraicOver T τ) (D : Dv k' M')
    (hD : (coordinateValuesOfDivisor H.ext D : Set k') ⊆ T) : constantActDivisor act τ D = D := by
  classical
  unfold constantActDivisor
  rw [Finsupp.mapDomain_congr (g := id) fun V hV => place_action_eq_self_of_coordinateValue_mem H hτ V (hD (by
    simp only [coordinateValuesOfDivisor, Finset.coe_image]; exact ⟨V, hV, rfl⟩)), Finsupp.mapDomain_id]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
