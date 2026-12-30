import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummandDefs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.PartialOperators
import Gln.ArtinConjecture.GaloisFields.Families.FreeLimit.ReductionRelations
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
namespace ArtinSoluble.L.PatchedFamilies.OrdinarySummand
open CategoryTheory ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation ArtinGaloisProofs.PartialUOperatorExistence ArtinGaloisProofs.FreeComplexLimit
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D} {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)}
  {π : w.adicCompletion D.K}

theorem exists_isUpOperator (h : TwAt D c W0 n 𝔞 cc) (hπ : IsUnif π) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ := by
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (zd w π)) t
  · obtain ⟨t, ht⟩ := ht
    refine ⟨doubleCosetOperatorBy D _ _ t (normalizedActionOnCoefficients D c W0 n 𝔞 w π), hπ, fun t' ht' => ?_⟩
    rw [locAt_unique ht' ht]
    exact isDoubleCosetOperatorOnReps_dop (comm_z c W0 n 𝔞 cc h w π (unif_ne hπ) _ ht)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

theorem exists_isPartialUpOperator₂ (h : TwAt D c W0 n 𝔞 cc) (hπ : IsUnif π) (i : ℕ) :
    ∃ ψ, IsPartialUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w i π (normalisedDiagonalAction D c W0 n 𝔞 w i π) ψ := by
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (partialOperatorDiagonal w i π)) t
  · obtain ⟨t, ht⟩ := ht
    refine ⟨doubleCosetOperatorBy D _ _ t (normalisedDiagonalAction D c W0 n 𝔞 w i π), hπ, fun t' ht' => ?_⟩
    rw [locAt_unique ht' ht]
    exact isDoubleCosetOperatorOnReps_dop (comm_normalisedDiagonalAction_partialOperatorDiagonal c W0 n 𝔞 cc h w i π (unif_ne hπ) _ ht)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩

theorem qM_baseChange_comm (h : 𝔞 ≤ 𝔟) (f : DescendedBasicLattice c W0 →ₗ[c.O] DescendedBasicLattice c W0) (m : LatticeCoefficientModule D c W0 n 𝔞) :
    coefficientModuleReduction W0 h (f.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) m) = f.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔟) (coefficientModuleReduction W0 h m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | tmul a v => rw [LinearMap.baseChange_tmul, moduleReduction_tmul₂, moduleReduction_tmul₂, LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]

theorem quotientMap_normalizedActionOnCoefficients (h : 𝔞 ≤ 𝔟) (m : LatticeCoefficientModule D c W0 n 𝔞) :
    coefficientModuleReduction W0 h (normalizedActionOnCoefficients D c W0 n 𝔞 w π m) = normalizedActionOnCoefficients D c W0 n 𝔟 w π (coefficientModuleReduction W0 h m) := by
  unfold normalizedActionOnCoefficients scAct
  split_ifs
  · exact qM_baseChange_comm h _ m
  all_goals exact LinearMap.map_zero _

theorem coefficientModuleRep_apply (h : TwAt D c W0 n 𝔞 cc) (u : LevelSubgroup D n cc) (m : LatticeCoefficientModule D c W0 n 𝔞) :
    coefficientModuleRep D c W0 n 𝔞 cc u m = (inverseNebentypus D c n 𝔞 u.1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
      (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (h.1 u)) m := by
  have hρ : coefficientModuleRep D c W0 n 𝔞 cc u = twAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
      (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1) u := by
    unfold coefficientModuleRep twRep; rw [dif_pos ⟨h.2.1, h.2.2⟩]; rfl
  rw [hρ, twAct, dif_pos (h.1 u)]; rfl

theorem qM_coefficientModuleRep₂ (h : 𝔞 ≤ 𝔟) (ha : TwAt D c W0 n 𝔞 cc) (hb : TwAt D c W0 n 𝔟 cc) (u : LevelSubgroup D n cc) (m : LatticeCoefficientModule D c W0 n 𝔞) :
    coefficientModuleReduction W0 h (coefficientModuleRep D c W0 n 𝔞 cc u m) = coefficientModuleRep D c W0 n 𝔟 cc u (coefficientModuleReduction W0 h m) := by
  have : levelQuotientReduction₂ h (inverseNebentypus D c n 𝔞 u.1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) = (inverseNebentypus D c n 𝔟 u.1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔟) := quotientReduction_mk₂ h _
  rw [coefficientModuleRep_apply ha, coefficientModuleRep_apply hb, qM_map_smul, qM_baseChange_comm, this]

theorem related_cochains_upOperator (h : 𝔞 ≤ 𝔟) (h1 : 1 ≤ cc) (ha : TwAt D c W0 n 𝔞 cc) (hb : TwAt D c W0 n 𝔟 cc)
    {φ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {φ' : CoefficientModuleCochains W0 n 𝔟 cc ⟶ CoefficientModuleCochains W0 n 𝔟 cc}
    (hφ : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) φ)
    (hφ' : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔟 w π) φ') {q : ℕ} {y' y}
    (hy : IsCochainReduction W0 cc h q y' y) : IsCochainReduction W0 cc h q (((cochainMapOfHom D φ').f q).hom y') (((cochainMapOfHom D φ).f q).hom y) := by
  obtain ⟨t, ht⟩ := locEx_holds J D w (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal (zd w π)) (by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro j _
    unfold zd; split_ifs <;> simp [unif_ne hφ.1]))
  obtain ⟨-, ho, hc⟩ := levelSubgroupOpenCompactAllBases_holds J D n cc h1
  obtain ⟨Rs, hR, hRt⟩ := repsEx_holds J D _ ho hc t
  intro σ g
  change (Rep.fn D φ' (y' σ)).1 g = coefficientModuleReduction W0 h ((Rep.fn D φ (y σ)).1 g)
  rw [hφ'.2 t ht Rs hR hRt, hφ.2 t ht Rs hR hRt, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (hRt x hx), dif_pos (hRt x hx), LinearMap.comp_apply, LinearMap.comp_apply, qM_coefficientModuleRep₂ h ha hb, quotientMap_normalizedActionOnCoefficients, hy σ]

end ArtinSoluble.L.PatchedFamilies.OrdinarySummand
