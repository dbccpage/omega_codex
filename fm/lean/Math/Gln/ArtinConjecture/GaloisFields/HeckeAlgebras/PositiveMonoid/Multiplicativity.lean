import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveMonoid.TwoDiagonalElements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.ResidueDegreeOne
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.MonoidMultiplicativity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonoidActionMultiplicative₂
open ArtinGalois.Fam ArtinGaloisProofs.AuxiliaryPlaceOperator
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B}

theorem monoid_action_mul_positive_double_cosets (hEU : EUnif) {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}
    (hop : OpHyp D c W0 n 𝔞 cc) {w0 : RamanujanSelberg.Pl D.K} (hw0 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w0) {k k' : ℕ} {t t' : FiniteAdelicGL₁₁ D}
    (ht : Good D w0 k t) (ht' : Good D w0 k' t') (U1 U2 V1 V2 : LevelSubgroup D n cc) :
    positiveMonoidAction D c W0 n 𝔞 ((U1 : FiniteAdelicGL₁₁ D) * t * U2 * ((V1 : FiniteAdelicGL₁₁ D) * t' * V2)) =
      coefficientModuleRep D c W0 n 𝔞 cc (U1 * U2 * (V1 * V2)) := by
  obtain ⟨i0, hi0⟩ := rn_above hw0
  obtain ⟨-, hcc, H⟩ := hop
  have ht1 : ∀ w, w ≠ w0 → atW D w t = 1 := by
    obtain ⟨-, -, -, -, -, -, h2⟩ := ht; exact h2
  have ht1' : ∀ w, w ≠ w0 → atW D w t' = 1 := by
    obtain ⟨-, -, -, -, -, -, h2⟩ := ht'; exact h2
  have hxw : ∀ w, w ≠ w0 → atW D w ((U1 : FiniteAdelicGL₁₁ D) * t * U2 * ((V1 : FiniteAdelicGL₁₁ D) * t' * V2)) =
      atW D w ((U1 * U2 * (V1 * V2) : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) := by
    intro w hw
    simp only [map_mul, ht1 w hw, ht1' w hw, mul_one, Subgroup.coe_mul]
  have hp : pPart D ((U1 : FiniteAdelicGL₁₁ D) * t * U2 * ((V1 : FiniteAdelicGL₁₁ D) * t' * V2)) = pPart D ((U1 * U2 * (V1 * V2) : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) :=
    funext fun wp => hxw wp.1 (not_p hi0 wp)
  have hneb : normDetCharacter D ((U1 : FiniteAdelicGL₁₁ D) * t * U2 * ((V1 : FiniteAdelicGL₁₁ D) * t' * V2)) = normDetCharacter D ((U1 * U2 * (V1 * V2) : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) := by
    unfold normDetCharacter
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    rw [hxw w (fun h => not_P hi0 (h ▸ hw))]
  have hlog : logUnitPartLeviLowerBlockDet D n ((U1 : FiniteAdelicGL₁₁ D) * t * U2 * ((V1 : FiniteAdelicGL₁₁ D) * t' * V2)) = logLowerBlockDet D n ((U1 * U2 * (V1 * V2) : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) := by
    unfold logUnitPartLeviLowerBlockDet logLowerBlockDet
    refine finprod_congr fun w => finprod_congr fun hw => ?_
    have hJ : ∀ v : LevelSubgroup D n cc, atW D w v.1 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := fun v => localComponent_mem_parahoric_at_auxiliary_place hcc v hw
    have hJ' : ∀ v : LevelSubgroup D n cc, (atW D w v.1)⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := fun v => by
      rw [← map_inv]; exact hJ v⁻¹
    refine term_eq n w _ _ (valued_blockDet_eq_one_of_mem_parahoric (hJ _) (hJ' _)) (fun i hi => ArtinGalois.Fam.resOne_holds B D i n w hi)
      (fun i hi => hEU B D i n w hi) fun i hi e0 he0 => ?_
    by_cases hw' : w = w0
    · subst hw'
      have hd := good_diag hEU ht hi e0 he0
      have hd' := good_diag hEU ht' hi e0 he0
      have hx : atW D w ((U1 : FiniteAdelicGL₁₁ D) * t * U2 * ((V1 : FiniteAdelicGL₁₁ D) * t' * V2)) =
          atW D w U1.1 * atW D w t * atW D w (U2 * V1 : LevelSubgroup D n cc).1 * atW D w t' * atW D w V2.1 := by
        simp only [map_mul, mul_assoc, Subgroup.coe_mul]
      have hu : atW D w ((U1 * U2 * (V1 * V2) : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D) =
          atW D w U1.1 * atW D w (U2 * V1 : LevelSubgroup D n cc).1 * atW D w V2.1 := by
        simp only [map_mul, mul_assoc, Subgroup.coe_mul]
      rw [hx, hu]
      refine lowerBlockDet_mul_two_positive_diagonals (hJ U1) (hJ' U1) (hJ (U2 * V1)) (hJ' (U2 * V1)) (hJ V2) (hJ' V2) ?_ ?_ ?_ ?_ _
        ((hEU B D i n w hi).2 e0 e0 he0 he0).1 (unif_ne e0) k k' hd.1 hd'.1
      · rw [← map_mul, ← Subgroup.coe_mul]; exact hJ (U1 * (U2 * V1))
      · rw [← map_mul, ← Subgroup.coe_mul]; exact hJ' ((U2 * V1) * V2)
      · rw [← map_mul, ← map_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul]; exact hJ (U1 * (U2 * V1) * V2)
      · rw [← map_mul, ← map_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul]; exact hJ' (U1 * (U2 * V1) * V2)
    · rw [hxw w hw']; exact localTerm_triv (hJ _) (hJ' _) _
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc H (U1 * U2 * (V1 * V2))]
  unfold positiveMonoidAction
  rw [hp, hneb, hlog]
  have h1 : ∀ y ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D ((U1 * U2 * (V1 * V2) : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => by rw [one_smul]; exact H.1 (U1 * U2 * (V1 * V2)) y hy
  unfold scAct
  rw [dif_pos h1]
  congr 1
  congr 1
  ext y
  simp

theorem main (hEU : EUnif) : MonoidActionMultiplicative := by
  unfold MonoidActionMultiplicative
  intro B D c W0 n 𝔞 cc w hop hw
  obtain ⟨i0, hi0⟩ := rn_above hw
  refine ⟨fun u => ?_, ?_⟩
  · obtain ⟨⟨e, he⟩, -⟩ := hEU B D i0 n w hi0
    have hg : Good D w 0 1 := by
      refine ⟨n, i0, hi0, e, he, ?_, fun w' _ => map_one _⟩
      rw [map_one, Units.val_one, ← Matrix.diagonal_one]
      congr 1
    have h := cmp hEU ArtinGalois.Fam.resOne_holds hop hw 0 hg u 1
    simp only [mul_one, Subgroup.coe_one] at h
    exact h
  · intro j n' hj e he k k' _ _ t t' ht ht' x y hx hy
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := hx
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := hy
    have hg : Good D w k t := ⟨n', j, hj, e, he, ht⟩
    have hg' : Good D w k' t' := ⟨n', j, hj, e, he, ht'⟩
    have c1 := cmp hEU ArtinGalois.Fam.resOne_holds hop hw k hg ⟨u1, hu1⟩ ⟨u2, hu2⟩
    have c2 := cmp hEU ArtinGalois.Fam.resOne_holds hop hw k' hg' ⟨v1, hv1⟩ ⟨v2, hv2⟩
    have c3 := monoid_action_mul_positive_double_cosets hEU hop hw hg hg' ⟨u1, hu1⟩ ⟨u2, hu2⟩ ⟨v1, hv1⟩ ⟨v2, hv2⟩
    simp only at c1 c2 c3
    rw [c1, c2, c3, map_mul, Module.End.mul_eq_comp]

end ArtinGaloisProofs.MonoidActionMultiplicative₂

theorem ArtinGalois.Fam.monoidActionMulOfUniformiser_holds : ArtinGalois.Fam.MonoidActionMulOfUniformiser := by
  unfold ArtinGalois.Fam.MonoidActionMulOfUniformiser
  exact fun hEU => ArtinGaloisProofs.MonoidActionMultiplicative₂.main hEU
