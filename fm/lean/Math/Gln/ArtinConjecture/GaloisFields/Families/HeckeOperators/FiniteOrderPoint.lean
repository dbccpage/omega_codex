import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.ResidueDegreeOne
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.opspmf
open ArtinGalois.Fam ArtinGaloisProofs.AuxiliaryPlaceOperator
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}

theorem twAct_of_hom (W0 : BasicWeightData D) (hcc : 1 ≤ cc)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v) :
    TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) := by
  apply ArtinGaloisProofs.TwistedLevelAction.twIsAct_of
  · intro u y hy
    exact ArtinGalois.Fam.descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds hcc u.2) y hy
  · funext w; simp [pPart]
  · intro u v; funext w; simp [pPart]
  · simpa using ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm
  · intro u v; exact hm u.1 u.2 v.1 v.2

theorem rep_eq_smul_baseChange (W0 : BasicWeightData D)
    (H : TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1)) (u : LevelSubgroup D n cc) :
    twistedLevelRepAtPoint₂ W0 f cc u = ((invNebentypusAtPoint f u.1 : (Ql B.p)ˣ) : Ql B.p) •
      LinearMap.baseChange (Ql B.p) (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (H.1 u)) :=
  ArtinGaloisProofs.LocalLevelHeckeOperator.twRep_eq D (DescendedBasicLattice c W0) (Ql B.p) _ _ H u

theorem monoidActionAtPoint_doubleCoset_compatible (W0 : BasicWeightData D) (hcc : 1 ≤ cc)
    (H : TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1))
    {w0 : RamanujanSelberg.Pl D.K} (hw0 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w0) (k : ℕ) {t0 : FiniteAdelicGL₁₁ D}
    (ht0 : Good D w0 k t0) : Cmp (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) t0 (monoidActionAtPoint W0 f) := by
  have hEU : EUnif := ArtinGalois.Fam.eUnif_holds
  have hRO : ResOne := ArtinGalois.Fam.resOne_holds
  intro u1 u2
  obtain ⟨i0, hi0⟩ := rn_above hw0
  have ht1 : ∀ w, w ≠ w0 → atW D w t0 = 1 := by
    have ht0' := ht0
    obtain ⟨n', j, hj, e, he, -⟩ := ht0'
    exact (good_diag hEU ht0 hj e he).2
  have hxw : ∀ w, w ≠ w0 → atW D w ((u1 : FiniteAdelicGL₁₁ D) * t0 * u2) = atW D w ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) := by
    intro w hw
    rw [map_mul, map_mul, ht1 w hw, mul_one, Subgroup.coe_mul, map_mul]
  have hp : pPart D ((u1 : FiniteAdelicGL₁₁ D) * t0 * u2) = pPart D ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) :=
    funext fun wp => hxw wp.1 (not_p hi0 wp)
  have hneb : normDetCharacter D ((u1 : FiniteAdelicGL₁₁ D) * t0 * u2) = normDetCharacter D ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) := by
    unfold normDetCharacter
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    rw [hxw w (fun h => not_P hi0 (h ▸ hw))]
  have hlog : logUnitPartLeviLowerBlockDet D n ((u1 : FiniteAdelicGL₁₁ D) * t0 * u2) = logLowerBlockDet D n ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) := by
    unfold logUnitPartLeviLowerBlockDet logLowerBlockDet
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    have hJ : ∀ v : LevelSubgroup D n cc, atW D w v.1 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := fun v => localComponent_mem_parahoric_at_auxiliary_place hcc v hw
    have hJ' : ∀ v : LevelSubgroup D n cc, (atW D w v.1)⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := fun v => by
      rw [← map_inv]; exact hJ v⁻¹
    refine term_eq n w _ _ (valued_blockDet_eq_one_of_mem_parahoric (hJ _) (hJ' _)) (fun i hi => hRO B D i n w hi)
      (fun i hi => hEU B D i n w hi) fun i hi e0 he0 => ?_
    by_cases hw' : w = w0
    · subst hw'
      have hd := good_diag hEU ht0 hi e0 he0
      have hx : atW D w ((u1 : FiniteAdelicGL₁₁ D) * t0 * u2) = atW D w u1.1 * atW D w t0 * atW D w u2.1 := by
        rw [map_mul, map_mul]
      have hu : atW D w ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) = atW D w u1.1 * atW D w u2.1 := by
        rw [Subgroup.coe_mul, map_mul]
      rw [hx, hu]
      refine localTerm_w0 (hJ u1) (hJ' u1) (hJ u2) (hJ' u2) (by rw [← hu]; exact hJ _) (by rw [← hu]; exact hJ' _)
        _ ((hEU B D i n w hi).2 e0 e0 he0 he0).1 (unif_ne e0) k hd.1
    · rw [hxw w hw']; exact localTerm_triv (hJ _) (hJ' _) _
  rw [rep_eq_smul_baseChange W0 H (u1 * u2)]
  unfold monoidActionAtPoint
  rw [hp, hneb, hlog]
  have h1 : ∀ y ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => by rw [one_smul]; exact H.1 (u1 * u2) y hy
  unfold scAct
  rw [dif_pos h1]
  congr 1
  congr 1
  ext y
  simp

theorem exists_operator_monoidActionAtPoint (W0 : BasicWeightData D) (hcc : 1 ≤ cc)
    (H : TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1))
    {w0 : RamanujanSelberg.Pl D.K} (hw0 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w0) (k : ℕ) :
    ∃ ψ, IsPosK D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w0 k (monoidActionAtPoint W0 f) ψ := by
  by_cases hex : ∃ t, Good D w0 k t
  · obtain ⟨t0, ht0⟩ := hex
    obtain ⟨ψ, hψ⟩ := exists_isDoubleCosetOperator_of_compatible (monoidActionAtPoint_doubleCoset_compatible W0 hcc H hw0 k ht0)
    refine ⟨ψ, fun n' j hj e he t ht => ?_⟩
    rw [t_unique ArtinGalois.Fam.eUnif_holds ⟨n', j, hj, e, he, ht⟩ ht0]
    exact hψ
  · exact ⟨𝟙 _, fun n' j hj e he t ht => absurd ⟨t, n', j, hj, e, he, ht⟩ hex⟩

theorem ops_hom (W0 : BasicWeightData D) (hcc : 1 ≤ cc)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    (∀ i ≤ B.b + 1, ∃ ψ, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ) ∧
    (∀ i ≤ B.b, ∃ ψ, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ) :=
  have key := exists_operator_monoidActionAtPoint W0 hcc (twAct_of_hom W0 hcc hm) hw
  ⟨fun i hi => (key i).imp fun _ h => ⟨hi, h⟩, fun i hi => (key _).imp fun _ h => ⟨hi, h⟩⟩

theorem ops_fin (W0 : BasicWeightData D) (χ : Arith D) (hfin : IsOfFinOrder χ.μ)
    (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) :
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w →
      (∀ i ≤ B.b + 1, ∃ ψ, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ) ∧
      (∀ i ≤ B.b, ∃ ψ, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w i (monoidActionAtPoint W0 f) ψ) := by
  obtain ⟨c0, hc⟩ := ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_hom hfin hE
  exact ⟨c0, fun cc h w hw => ops_hom W0 (hc cc h).1 (hc cc h).2 hw⟩

end ArtinGaloisProofs.opspmf
