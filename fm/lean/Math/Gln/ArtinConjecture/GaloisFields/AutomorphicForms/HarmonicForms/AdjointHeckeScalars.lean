import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.PairingHeckeAdjoint
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.SphericalEigenvectorAnyLevel
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.HarmonicCochainEigenvectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.CochainInnerProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
set_option maxHeartbeats 800000 in
theorem ArtinGalois.HarmonicCochainModel.heckeAdjointActsByEigenvalue_holds : ArtinGalois.HarmonicCochainModel.HeckeAdjointActsByEigenvalue := by
  unfold ArtinGalois.HarmonicCochainModel.HeckeAdjointActsByEigenvalue
  intro _ B D Uw S A M i hr H c t hc y hy
  have := M.groupStructure₂
  have := M.lgf
  obtain ⟨hF, -, -, hs⟩ := hc
  obtain ⟨hL, hK, -⟩ := ArtinGaloisProofs.cohn.lev_facts M.u M.L M.S0 M.hLev
  have hirr := (M.u.spectralCorrespondence₂.irr M.Zs _ M.cor).1
  have trivL : ∀ (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa D.K (M.n + 1))) (K0 : Subgroup (ArithmeticGroupCohomology.GLa D.K (M.n + 1))),
      L = ArithmeticGroupCohomology.Level.triv ℂ K0 → ∀ x, L.χ x = 1 := by
    rintro L K0 rfl x; rfl
  have hχ : ∀ k, (AutomorphicCohomology.pulledBackGeneralLinearLevel (E := D.K) (n := M.n) M.L).χ k = 1 := fun k => trivL _ _ M.hL _
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
  let P : Submodule ℂ M.u.M.Y := ((Submodule.pi Set.univ fun _ => M.Zs).comap M.u.i) ⊓
    (⨅ p, ⨅ (_ : p.1.card ≠ i), LinearMap.ker ((LinearMap.proj p).comp M.u.i))
  have hP : ∀ u, ∀ z ∈ P, M.u.M.π u z ∈ P := fun u z hz => by
    refine ⟨fun p _ => ?_, ?_⟩
    · rw [M.u.harm.eqv]
      exact hirr.1.2 _ _ (hz.1 p trivial)
    · refine (Submodule.mem_iInf _).2 fun p => (Submodule.mem_iInf _).2 fun hp => ?_
      have h0 : M.u.i z p = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hz.2 p) hp
      show M.u.i (M.u.M.π u z) p = 0
      rw [M.u.harm.eqv, h0, map_zero]
  have inv3 : ∀ z, (∀ k ∈ (AutomorphicCohomology.pulledBackGeneralLinearLevel (E := D.K) (n := M.n) M.L).K, M.u.M.π k z = z) → ∀ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel (E := D.K) (n := M.n) M.L).K,
      z ∈ LinearMap.ker (M.u.M.π k.1 - (((AutomorphicCohomology.pulledBackGeneralLinearLevel (E := D.K) (n := M.n) M.L).χ k : ℂˣ) : ℂ) • LinearMap.id) := fun z hz k => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hχ, Units.val_one, one_smul,
      hz k.1 k.2, sub_self]
  refine ArtinGaloisProofs.HeckeAdjointForm.adj_act M.u.harm.inj M.u.harm.eqv M.u.harm.hm.1 H hL hK hχ hF hs hP ?_ ⟨hy1, hy2⟩ ?_
  · intro z hz hzK
    exact ArtinGalois.HarmonicCochainModel.harmonicCochain_eigenvectors_holds D Uw S A M i z ⟨⟨hz.1, hz.2⟩, (Submodule.mem_iInf _).2 (inv3 z hzK)⟩ t
  · intro k hk
    have h := (Submodule.mem_iInf _).1 hy3 ⟨k, hk⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hχ, Units.val_one, one_smul,
      sub_eq_zero] at h
    exact h
