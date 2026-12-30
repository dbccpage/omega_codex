import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.GaloisTower
set_option autoImplicit false
open NumberField DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.CyclicAutomorphicInductionInput

theorem auxComplex {F : Fld} [NumberField F] (hF : IsTotallyComplexField F) : IsTotallyComplex F := by
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hv
  have hr : ComplexEmbedding.IsReal v.embedding := InfinitePlace.isReal_iff.1 hv
  letI : Algebra F ℂ := v.embedding.toAlgebra
  haveI : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φa : Qb →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : Qb →+* ℂ := φa.toRingHom
  letI : Algebra Qb ℂ := φ.toAlgebra
  haveI : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast φ q).symm
  let c : AbsGaloisRat := AlgEquiv.restrictNormal (Complex.conjAe.restrictScalars ℚ) Qb
  have hc : ∀ z, φ (c z) = star (φ z) := fun z =>
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb z
  obtain ⟨x, hx, hne⟩ := hF c ⟨φ, hc⟩
  apply hne
  apply φ.injective
  rw [hc]
  have h1 : φ x = v.embedding ⟨x, hx⟩ := φa.commutes ⟨x, hx⟩
  rw [h1]
  have h2 := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hr) ⟨x, hx⟩
  rw [ComplexEmbedding.conjugate_coe_eq] at h2
  exact h2

end ArtinGaloisProofs.CyclicAutomorphicInductionInput

theorem ArtinGalois.BEnd.cyclicWeakAutomorphicInduction_holds : ArtinGalois.BEnd.CyclicWeakAutomorphicInduction := by
  unfold ArtinGalois.BEnd.CyclicWeakAutomorphicInduction
  intro F K _ _ h hF hex f hf
  obtain ⟨e, he, hc⟩ := hex
  haveI : IsTotallyComplex F := ArtinGaloisProofs.CyclicAutomorphicInductionInput.auxComplex hF
  letI := ArtinGalois.alg h
  have hT : SolubleTowers.IsTower F K := ArtinGaloisProofs.F8B_loc.isTower h he hc
  obtain ⟨S, hr, hu, hsat, -⟩ := ((CyclicBaseChange.baseChangeC F K).1 hT).1 f
  exact ⟨S, ⟨hf, hu, hr, Filter.Eventually.of_forall fun v b hb => hsat v b hb⟩, hsat⟩
