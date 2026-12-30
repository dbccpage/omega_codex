import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial
theorem isGalois_of_adjoin_range_eq_top {k K L F : Type} [Field k] [Field K] [Field L] [Field F] [CharZero L] [Algebra k K] [Algebra k L] [Algebra k F] [Algebra K F] [Algebra L F] [IsScalarTower k K F] [IsScalarTower k L F]
    [Normal k K] (h : adjoin L (Set.range (algebraMap K F)) = ⊤) : IsGalois L F := by
  have s : ∀ x ∈ Set.range (algebraMap K F), IsIntegral L x ∧ ((minpoly L x).map (algebraMap L F)).Splits := by
    rintro _ ⟨x, rfl⟩
    have i := Algebra.IsIntegral.isIntegral (R := k) x
    have u := (Normal.splits ‹_› x).map (algebraMap K F)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at u
    refine ⟨(i.algebraMap (B := F)).tower_top, u.of_dvd (map_ne_zero (minpoly.ne_zero i)) ?_⟩
    rw [IsScalarTower.algebraMap_eq k L F, ← Polynomial.map_map, ← minpoly.algebraMap_eq (algebraMap K F).injective]
    exact Polynomial.map_dvd _ (minpoly.dvd_map_of_isScalarTower k L _)
  have a : Algebra.IsAlgebraic L F := topEquiv.isAlgebraic_iff.1 (h ▸ isAlgebraic_adjoin fun x o => (s x o).1)
  have : Normal L F := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, splits_of_mem_adjoin L F s (h.ge trivial)⟩
  exact {}
theorem auxiliaryStatement_holds₃ : SubPadicGaloisFieldClass := by
  rintro p _ K K' _ _ _ ⟨k, _, _, g, sp⟩
  have : CharZero k := let ⟨F, _, _, _, ⟨j⟩⟩ := sp; have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective; j.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Algebra.IsAlgebraic.trans k K (AlgebraicClosure K)
  refine ⟨(emb p _ k sp).1, fun ⟨s, hs⟩ => ?_⟩
  let _ : Algebra k K' := ((algebraMap K K').comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K K' := .of_algebraMap_eq fun _ => rfl
  let L := adjoin k (s : Set K')
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  refine ⟨L, _, _, isGalois_of_adjoin_range_eq_top (k := k) (K := K) (eq_top_iff.2 fun z _ => ?_), OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p k L sp (fg_top_iff.2 (essFiniteType_iff.2 ⟨s, rfl⟩))⟩
  exact (adjoin_le_iff (T := (adjoin L (Set.range (algebraMap K K'))).toSubfield.toIntermediateField fun c => subset_adjoin L _ ⟨c, rfl⟩)).2
    (fun y o => IntermediateField.algebraMap_mem _ (⟨y, subset_adjoin _ _ o⟩ : L)) (hs.ge trivial)
end ProPGrothendieck.HyperbolicCurves
