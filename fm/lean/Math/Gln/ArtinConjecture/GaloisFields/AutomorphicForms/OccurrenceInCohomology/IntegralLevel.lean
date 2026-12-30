import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LevelConjugation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SystemsAreIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.Comparison
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology (TS principalLevel₂ IsSph ActsAsSphericalHeckeOperator heckeEigensystemOfHom matRep coefficientCohomology standardParabolic)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.occ
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.CuspidalOccurrence
variable {B : Base} (D : Datum B)

theorem piOf_ex (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) : ∃ Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N), PiOf D (hn ▸ f.φ) Pi := by
  obtain ⟨n, hn0, φ, hφ⟩ := f
  obtain ⟨π, hU, hs⟩ := ArtinGaloisProofs.l1b.model (⟨n, hn0, φ, hφ⟩ : RamanujanSelberg.Form D.K)
  change n = D.N at hn
  subst hn
  exact ⟨π, hU, hs⟩

theorem mapDomain_finset_sum₄ {M N R ι : Type} [Semiring R] (f : M → N) (s : Finset ι) (x : ι → MonoidAlgebra R M) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, x i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]

theorem dbl_map (w : RamanujanSelberg.Pl D.K) (δ : GL (Fin D.N) (w.adicCompletion D.K))
    (hf : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (δ : GL (Fin D.N) (w.adicCompletion D.K) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin D.N))).Finite) :
    MonoidAlgebra.mapDomain (localToAdelicGL w) (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) δ) =
      dbl ℂ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) δ := by
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, mapDomain_finset_sum₄]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MonoidAlgebra.mapDomain_single]
  rfl

theorem unit_int (w : RamanujanSelberg.Pl D.K) (x : (w.adicCompletion D.K)ˣ) (hx : Valued.v (x : w.adicCompletion D.K) = 1) :
    ∃ u : (w.adicCompletionIntegers D.K)ˣ, ((u : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) = x := by
  have h1 : (x : w.adicCompletion D.K) ∈ w.adicCompletionIntegers D.K := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hx]
  have h2 : ((x⁻¹ : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) ∈ w.adicCompletionIntegers D.K := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one]
  refine ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, rfl⟩

theorem coset_eq (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hU : ∀ g, g ∈ U ↔ g ∈ prodGL Uw) (w : RamanujanSelberg.Pl D.K) (hw : Uw w = RamanujanSelberg.KO w D.N) (j : ℕ)
    (ϖ : (w.adicCompletion D.K)ˣ) (hϖ : RamanujanSelberg.Unif w ϖ) (t : FiniteAdelicGL₁₁ D) (ht : IsLoc D w j ϖ t) :
    (t : FiniteAdelicGL₁₁ D ⧸ U) = (localToAdelicGL w (UnitaryTraceFormula.tk w D.N j) : FiniteAdelicGL₁₁ D ⧸ U) := by
  rw [QuotientGroup.eq, hU, ArtinGaloisProofs.l1a.mem_prod]
  intro w'
  rw [map_mul, map_inv]
  by_cases h : w' = w
  · subst h
    rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc, hw]
    have hv : Valued.v (((SymplecticTransfer.unif w')⁻¹ * ϖ : (w'.adicCompletion D.K)ˣ) : w'.adicCompletion D.K) = 1 := by
      have h0 := ArtinGaloisProofs.l1a.unif_isUniformizer D w'
      unfold RamanujanSelberg.Unif at h0 hϖ
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h0, hϖ, inv_mul_cancel₀ (by simp)]
    obtain ⟨u, hu⟩ := unit_int D w' _ hv
    let d : Fin D.N → (w'.adicCompletionIntegers D.K)ˣ := fun a => if a.val < j then u else 1
    let g : GL (Fin D.N) (w'.adicCompletionIntegers D.K) :=
      ⟨Matrix.diagonal fun a => (d a : w'.adicCompletionIntegers D.K),
        Matrix.diagonal fun a => ((d a)⁻¹ : (w'.adicCompletionIntegers D.K)ˣ),
        by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩
    have key : UnitaryTraceFormula.tk w' D.N j * Matrix.GeneralLinearGroup.map (w'.adicCompletionIntegers D.K).subtype g = localComponentGL w' t := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      have e := ht a b w'
      rw [show (localComponentGL w' t).val a b = comp D t w' a b from rfl, e]
      rw [Units.val_mul]
      simp only [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.GeneralLinearGroup.map, g, d]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a.val < j
        · simp [ha, hu]
        · simp [ha]
      · simp [hab]
    have : (localComponentGL w' t)⁻¹ * UnitaryTraceFormula.tk w' D.N j = (Matrix.GeneralLinearGroup.map (w'.adicCompletionIntegers D.K).subtype g)⁻¹ := by
      rw [← key, mul_inv_rev, inv_mul_cancel_right]
    rw [this]
    exact Subgroup.inv_mem _ ⟨g, rfl⟩
  · have h1 : localComponentGL w' t = 1 := Units.ext (Matrix.ext fun a b => by
      have e := ht a b w'
      rw [dif_neg (fun hh => h hh.1)] at e
      exact e.trans (by by_cases hab : a = b <;> simp [hab]))
    rw [h1, AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc_ne h, inv_one, one_mul]
    exact one_mem _

end ArtinGaloisProofs.occ
