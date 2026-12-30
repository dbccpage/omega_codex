import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
namespace ArtinGaloisProofs.HarmonicRepresentativeForms
theorem repr_inv {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
    [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {g : Glob G Gf} {v : g.π.E} {f : G × Gf → ℂ}
    (h : LocallySymmetricDeRham.Repr g v f) {γ : G × Gf} (hγ : γ ∈ LocallySymmetricDeRham.latticeImage g) (x : G × Gf) : f (γ * x) = f x := by
  obtain ⟨φ, -, e⟩ := h
  obtain ⟨γ0, hγ0, rfl⟩ := hγ
  have h2 := φ.2.2.1 γ0 hγ0 (g.e.symm x)
  rw [e, e, map_mul, ContinuousMulEquiv.apply_symm_apply] at h2
  exact h2
end ArtinGaloisProofs.HarmonicRepresentativeForms
theorem ArtinGalois.HarmonicFormComparison.harmonicRepIsForm_holds : ArtinGalois.HarmonicFormComparison.HarmonicRepIsForm := by
  unfold ArtinGalois.HarmonicFormComparison.HarmonicRepIsForm
  intro B D Uw S A M hr hh y hy
  refine ⟨⟨fun k hk x => hh.eqK y k hk x, ?_, ?_⟩, hh.sm y⟩
  · intro γ hγ x
    funext p
    exact ArtinGaloisProofs.HarmonicRepresentativeForms.repr_inv (hh.rep y p) hγ x
  · intro u x
    have hu := (Submodule.mem_iInf _).1 hy.2 u
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu
    rw [← hh.eqv, hu, map_smul]
    rfl
