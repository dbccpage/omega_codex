import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentSubfield
open PadicHodge PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem lies_ex {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (τ : SgK K E) : ∃ σ : Sg E, Lies σ τ := by
  let _ : Algebra K E := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] K E := IsScalarTower.of_algebraMap_eq fun x => (τ.commutes x).symm
  have : Algebra.IsAlgebraic ℚ_[p] E := Algebra.IsAlgebraic.of_finite ℚ_[p] E
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have : Module.IsTorsionFree K E := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree K (Qp p) := DivisionSemiring.to_moduleIsTorsionFree
  let f : E →ₐ[K] Qp p := IsAlgClosed.lift
  refine ⟨f.restrictScalars ℚ_[p], fun b => ?_⟩
  change f (algebraMap K E b) = _
  rw [f.commutes]
  rfl

theorem nonunit_of_th {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (σ : Sg E) (r : IntegersTensorAinf E) (h : thS σ r = 0) :
    ¬ IsUnit (red (jS σ) r) := by
  intro hu
  have h1 : thO σ r = 0 := Subtype.ext h
  have h2 := residue_integralTheta σ r
  rw [h1, map_zero, eq_comm, O.pi0_small] at h2
  rw [integerTilt_isUnit_iff_tiltNorm_eq_one] at hu
  linarith

theorem j_eq_K {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData K E)
    (σ : Sg E) (τ : SgK K E) (h : Lies σ τ) : X.j τ = jS σ := by
  by_contra hne
  exact nonunit_of_th σ (X.ξ τ) (X.ker σ τ _ h (isTheta_thetaEmbedding σ)).1 (X.inact τ (jS σ) (Ne.symm hne))

theorem j_surj_K {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData K E)
    (ψ : SpecialFibreComponents E) : ∃ τ, ψ = X.j τ := by
  by_contra h
  push Not at h
  have := (X.prod.map (red ψ)).isUnit (by
    rw [map_prod]; exact IsUnit.prod_iff.2 fun τ _ => X.inact τ ψ (h τ))
  rw [← ainfInclusion_eq_one_tmul, reduction_ainfInclusion, c0_xi, integerTilt_isUnit_iff_tiltNorm_eq_one, tiltNorm_neg, tiltNorm_pFlat₄] at this
  exact norm_p_lt.ne this

end ArtinAllFieldsProofs.EmbeddingComponentSubfield
