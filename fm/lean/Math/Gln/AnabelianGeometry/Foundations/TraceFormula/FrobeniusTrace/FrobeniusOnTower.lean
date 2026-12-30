import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.CoverOfField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01 CurveOverIntermediateField
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
open ConstantCompositumTower
theorem exists_towerTopologyClause_cv [Fact p.Prime] [CharP K p] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hZ : Z.Finite) (E : IntermediateField K (Cl K)) [h : FiniteDimensional K E] :
    ∃ rs, AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) (ConstantCompositumTower.CompositumWithConstants₂ p (cv E Z).F) (PlacesOverExcludedSet p (cv E Z)) rs ∧ AffineCurveCorrespondences.TowerTopologyClause p l (cv E Z) (ConstantCompositumTower.CompositumWithConstants₂ p (cv E Z).F) (PlacesOverExcludedSet p (cv E Z)) rs := by
  obtain ⟨-, hpl, _, -, hK⟩ := hB
  replace hpl := hpl.symm
  have hS := cover_excludedPlaces_finite E hZ
  have hst := TowerKernelAdmissible.pStab_holds p l hpl ka K hK (cv E Z) h hS
  have hc := CompositumFixedPlaces.pSc_holds p l hpl ka K hK (cv E Z) h hS hst
  have hC : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) (ConstantCompositumTower.CompositumWithConstants₂ p (cv E Z).F) (PlacesOverExcludedSet p (cv E Z)) (rs p l _ hst) := ⟨CompositumPlaceCompat.compat p E,
    CompositumPlaceCompat.range_eq p E, CompositumFunctionField.pFun p l hpl ka K hK (cv E Z) h, CompositumPlaceCompat.alg p E, pSfin p l hpl ka K hK _ h hS,
    fun w V hw => CompositumPlaceCompat.pl p _ w V hw, fun g t => coe_towerRestriction_apply p l _ hst g t, TowerKernelAdmissible.pKer_holds p l hpl ka K hK _ h hS hst,
    TowerRestrictionSurjective.pSurj p l hpl ka K hK _ h hS hst, TowerFrobenius.pFrob p l hpl ka K hK _ h hS hst, fun a ha => ⟨CompositumHyperbolicity.pHyp_of pSfin p l hpl ka K hK _ a ha,
    TowerAutomorphismLift.pLift p l hpl ka K hK _ a ha, fun dg g₀ hF g n v hn hg =>
      hc a ha.2.2.1 ha.2.2.2.1 v.1 (dg v) v.2.1 (hF v).1 g n hn hg⟩⟩
  exact ⟨_, hC, AffineCurveCorrespondences.towerComparisonWithTopology_holds p l hpl ka K hK _ h hS _ _ _ hC⟩
def IsFrobeniusOnTower (l p n : ℕ) (Z : ValuationSubringSet K) (F : GK K) (L : Subfield (Cl K)) : Prop := ∀ h : kF (K := K) p ≤ L,
  letI := (Subfield.inclusion h).toAlgebra
  ∃ ph, twFrob (k := kF (K := K) p) (L := L) (l := l) (S := {V | ∃ w : ClosureValuationSubring K, w.comap (algebraMap L (Cl K)) = V.1 ∧ below w ∈ Z}) (A := Cl K) (p ^ n) ph ∧
    ∀ y, (ph y : Cl K) = F y
theorem frobeniusOnTower_holds : T0 := by
  intro l p _ ka K _ _ _ hB H Z hH hZ
  have := chp hB
  have : CharP K p := (algebraMap K (Cl K)).charP (algebraMap K (Cl K)).injective p
  have : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨E, _, rfl, hE⟩ := exists_finite_separable_fixingSubgroup_eq hH
  obtain ⟨rs, hC, hT⟩ := exists_towerTopologyClause_cv hB hZ E
  obtain ⟨b, hb⟩ := exists_place_map_of_cover hC
  obtain ⟨res, r1, r2, r3, r4⟩ := exists_restriction_to_towerGaloisGroup hC hT
  refine ⟨kF (K := K) p, ConstantCompositumTower.CompositumWithConstants₂ p (cv E Z).F, _, _, _, _, _, b, res, CcHypTwoB.isAlgClosed_closureConstants (K := K) p, FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hB.1 inferInstance, hC.2.2.1, hC.2.2.2.1,
    fxL hC hE, fun y => ⟨fun h => ⟨⟨y, Subfield.subset_closure h⟩, (hC.1 ⟨y, Subfield.subset_closure h⟩).symm⟩, fun ⟨c, e⟩ => by rw [e, hC.1]; exact FamCut.algebraicConstants_kSet c⟩,
    hb, hC.2.2.2.2.1, r1, r2, r3, fun g hg => (r4 g).2 (mem_nn_of_mem_fixingSubgroup_of_mem_iz g.2.1 hg), fun U hU hi g hg => ?_, fun F n hn hp hF => ?_⟩
  · have : CompactSpace (GeometricGaloisSubgroup₇ p E.fixingSubgroup) := cpt hH
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    obtain ⟨e, he⟩ := hU.exists_card_eq
    exact nn hB E U.toSubgroup U.isOpen hi e (fun g => (QuotientGroup.eq_one_iff _).1 (by
      rw [QuotientGroup.mk_pow, ← he, pow_card_eq_one'])) g ((r4 g).1 hg)
  obtain ⟨H', a1, a2, a3, -⟩ := CurveOverIntermediateField.tw hB hH hn hp hF
  obtain ⟨E', _, rfl, hE'⟩ := exists_finite_separable_fixingSubgroup_eq a1
  obtain ⟨rs', hC', -⟩ := exists_towerTopologyClause_cv hB hZ E'
  have e : ConstantCompositumTower.CompositumWithConstants₂ p (cv E' Z).F = ConstantCompositumTower.CompositumWithConstants₂ p (cv E Z).F := by
    ext y
    have := (fxL hC' hE' y).symm.trans (a3 ▸ fxL hC hE y)
    exact ⟨fun h => let ⟨z, e⟩ := this.1 ⟨⟨y, h⟩, rfl⟩; e ▸ z.2, fun h => let ⟨z, e⟩ := this.2 ⟨⟨y, h⟩, rfl⟩; e ▸ z.2⟩
  have k : IsFrobeniusOnTower l p n Z F (ConstantCompositumTower.CompositumWithConstants₂ p (cv E' Z).F) := fun _ => ⟨rs' ⟨F, a2⟩, hC'.2.2.2.2.2.2.2.2.2.1 ⟨F, a2⟩ n hn hp, hC'.2.2.2.2.2.2.1 _⟩
  rw [e] at k
  exact k (constantField_le_compositum p E)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
