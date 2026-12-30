import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity02
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix Complex Module
open scoped Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.frobi
open SymplecticTransfer
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.Lr.G UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.Wt UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryBaseChange.ExteriorWeightCohomology AutomorphicCohomology.ComplexPlaceStatements AutomorphicCohomology.PrincipalSeriesWeightVector AutomorphicCohomology.FrobeniusReciprocityComplex

theorem frob_one {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (complexGLSymmetricSpace n).CoefficientSystem δ) (σ : URep (GL (Fin n) ℂ))
    (k : Fin n → ℤ) (S : PP k 0 ≃ₗ[ℂ] KFiniteVectorSpace σ)
    (hS : ∀ κ (hκ : κ ∈ UnitaryMaximalCompact ℂ (Fin n)) (f : PP k 0) (hf : rt κ f.1 ∈ PP k 0), S ⟨rt κ f.1, hf⟩ = kV σ hκ (S f)) :
    ∃ φ : σ.E →ₗ[ℂ] ℂ, ∀ x ∈ w.RelativeLieCochains (ur σ), HasTorusWeight w k (fun p => φ (x p)) ∧ ((fun p => φ (x p)) = 0 → x = 0) := by
  let ψ : KFiniteVectorSpace σ →ₗ[ℂ] ℂ :=
    { toFun := fun y => (S.symm y).1 1
      map_add' := fun y z => by simp
      map_smul' := fun r y => by simp }
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
  refine ⟨φ, fun x hx => ?_⟩
  let F : Finset (ιP n) × δ → PP k 0 := fun q => S.symm ⟨x q, ent_kf hx q⟩
  have r : ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin n), ∀ p g, ∑ q, ExteriorTensorAction w κ p q * (F q).1 (g * κ) = (F p).1 g := fun κ hκ p =>
    (rel_iff S hS F hκ p).1 (by simpa only [F, LinearEquiv.apply_symm_apply] using co_iff.1 hx κ hκ p)
  have eF : ∀ q, φ (x q) = (F q).1 1 := fun q => LinearMap.congr_fun hφ ⟨x q, ent_kf hx q⟩
  simp only [eF]
  refine ⟨fun z hz => funext fun q => ?_, fun h => funext fun p => ?_⟩
  · rw [← r _ (tz_mem_KU z hz) q 1]
    rw [Finset.sum_congr rfl fun q' _ => by rw [one_mul, apply_tz_eq_prod_zpow_mul (F q').2, mul_left_comm], ← Finset.mul_sum]
    rfl
  · have e1 : (F p).1 = (0 : PP k 0).1 := principalSeries_ext_maximalCompact (F p).2 (Submodule.zero_mem _) fun y => by
      rw [← r _ (inv_mem y.2) p y.1]
      refine (Finset.sum_eq_zero fun q _ => ?_).trans rfl
      rw [mul_inv_cancel]
      exact mul_eq_zero_of_right _ (congrFun h q)
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff S.symm).1 (Subtype.ext e1 : F p = 0))

end ArtinGaloisProofs.frobi

open scoped ArtinGalois.ArchimedeanStandardDatum in
theorem ArtinGalois.CochainHighestWeightDetection.inertia_frobenius_holds : ArtinGalois.CochainHighestWeightDetection.FrobeniusReciprocityCochains := by
  unfold ArtinGalois.CochainHighestWeightDetection.FrobeniusReciprocityCochains
  intro N δ _ _ c Y u₀ k hu m _
  obtain ⟨S, hS⟩ := UnitaryBaseChange.ExteriorWeightCohomology.ex_iso (k := k) (u := 0) hu (fun _ => rfl) m
  exact ArtinGaloisProofs.frobi.frob_one c Y k S hS
