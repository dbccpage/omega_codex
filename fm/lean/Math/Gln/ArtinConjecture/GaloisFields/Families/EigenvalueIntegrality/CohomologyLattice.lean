import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.IntegralCohomologyLattice
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.LatticeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam.Intg
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Fld Qb Zb Ql)
section generalMaps
variable {k G : Type} [CommRing k] [Group G] {X Y : Rep k G} (φ : X ⟶ Y) (n : ℕ)

lemma exists_cocycle_map₂ (z : groupCohomology.cocycles X n) : ∃ z' : groupCohomology.cocycles Y n,
    groupCohomology.π Y n z' = ((groupCohomology.functor k G n).map φ).hom (groupCohomology.π X n z) ∧
    ∀ tup, groupCohomology.iCocycles Y n z' tup = φ.hom (groupCohomology.iCocycles X n z tup) := by
  refine ⟨groupCohomology.cocyclesMap (MonoidHom.id G) φ n z, ?_, fun tup => ?_⟩
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.π_map (MonoidHom.id G) φ n)) z).symm
  · have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (MonoidHom.id G) φ) n)) z
    exact congrFun h tup

end generalMaps

variable {B : Base} {D : Datum B} (W0 : BasicWeightData D)


lemma underlyingVector_smul (z : ℂ) (x : BasicWeightComplexSpace W0) : vv W0 (z • x) = B.iC.symm z • vv W0 x := rfl

theorem sigOfV : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) (complexWeightRep W0) :=
  ⟨WFb W0, AddEquiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩


lemma pPart_mul₂ (g h : FiniteAdelicGL₁₁ D) : pPart D (g * h) = pPart D g * pPart D h := funext fun w => map_mul (atW D w.1) g h

lemma weightRep_mul_apply (g h : PadicGeneralLinearProduct D) (x : AmbientWeightTensorSpace (WFb W0)) : WeylModulePadicRepresentation (WFb W0) (g * h) x = WeylModulePadicRepresentation (WFb W0) g (WeylModulePadicRepresentation (WFb W0) h x) := by
  rw [map_mul]; rfl

lemma inLat_hecke {U : Subgroup (FiniteAdelicGL₁₁ D)} (hU : ∀ u ∈ U, IsIntegralAboveP (pPart D u)) {t : FiniteAdelicGL₁₁ D} {la : Ql B.p}
    (ht : ∀ x ∈ WeylModuleLattice (Zbp B) (WFb W0), la⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D t) x ∈ WeylModuleLattice (Zbp B) (WFb W0))
    {φ : Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0))} (hφ : IsDoubleCosetHeckeOperator₃ D U (complexWeightRep W0) t φ)
    (f : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U) (hf : InLat W0 (f : FiniteAdelicGL₁₁ D → BasicWeightComplexSpace W0)) :
    InLat W0 (((B.iC la)⁻¹ • φ.hom f : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U) : FiniteAdelicGL₁₁ D → BasicWeightComplexSpace W0) := by
  intro g
  show WeylModulePadicRepresentation (WFb W0) (pPart D g⁻¹) (vv W0 ((B.iC la)⁻¹ • ((φ.hom f : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U) : FiniteAdelicGL₁₁ D → BasicWeightComplexSpace W0) g)) ∈ _
  rw [hφ f g, underlyingVector_smul, map_inv₀, RingEquiv.symm_apply_apply, map_smul]
  refine finsum_mem_induction (fun y : BasicWeightComplexSpace W0 => la⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D g⁻¹) (vv W0 y) ∈ WeylModuleLattice (Zbp B) (WFb W0)) ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add, map_add, smul_add]
    exact add_mem hx hy
  · rintro h ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul U (u * t)
    set o := Quotient.out ((⟨u, hu⟩ : U) • (t : FiniteAdelicGL₁₁ D ⧸ U)) with ho
    have e : o = u * t * m.1 := hm
    rw [show pPart D g⁻¹ = pPart D o * pPart D (g * o)⁻¹ by rw [← pPart_mul₂]; congr 1; group, weightRep_mul_apply, e, pPart_mul₂, pPart_mul₂,
      weightRep_mul_apply, weightRep_mul_apply, ← map_smul]
    refine ArtinGaloisProofs.LatticeIntegralStability.VRep_mem_Vlam_of_isIntegralAboveP (hU u hu) (ht _ (ArtinGaloisProofs.LatticeIntegralStability.VRep_mem_Vlam_of_isIntegralAboveP (hU m.1 m.2) ?_))
    exact hf _

set_option maxHeartbeats 800000 in
theorem smul_hecke_mem_cohomologyLattice {U : Subgroup (FiniteAdelicGL₁₁ D)} (hU : ∀ u ∈ U, IsIntegralAboveP (pPart D u)) {t : FiniteAdelicGL₁₁ D} {la : Ql B.p}
    (ht : ∀ x ∈ WeylModuleLattice (Zbp B) (WFb W0), la⁻¹ • WeylModulePadicRepresentation (WFb W0) (pPart D t) x ∈ WeylModuleLattice (Zbp B) (WFb W0))
    {φ : Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0))} (hφ : IsDoubleCosetHeckeOperator₃ D U (complexWeightRep W0) t φ) (i : ℕ) :
    ∀ x ∈ IntegralCohomologySpan W0 U i, (B.iC la)⁻¹ • CohomologyEndomorphism₂ D U (complexWeightRep W0) φ i x ∈ IntegralCohomologySpan W0 U i := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subring.smul_def, map_smul, smul_comm, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨z, rfl, hz⟩ := hx
    obtain ⟨z', h1, h2⟩ := exists_cocycle_map₂ φ i z
    refine Submodule.subset_span ⟨(B.iC la)⁻¹ • z', ?_, fun tup => ?_⟩
    · rw [map_smul, h1]
      rfl
    · rw [map_smul, Pi.smul_apply, h2]
      exact inLat_hecke W0 hU ht hφ _ (hz tup)

end ArtinGaloisProofs.EigenvalueIntegrality
