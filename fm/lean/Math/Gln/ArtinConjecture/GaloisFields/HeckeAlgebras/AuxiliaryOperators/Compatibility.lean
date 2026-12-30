import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.MonoidDoubleCoset
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.LocalTerms
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ResidueDegreeOne
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPlaceOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B}

theorem rn_above {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) := by
  obtain ⟨v, hv, hov⟩ := hw
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split_ifs at hv with hn
  · exact hv.elim
  · obtain ⟨i, rfl⟩ := hv; exact ⟨i, hov⟩

theorem q_eq {w : RamanujanSelberg.Pl D.K} {i j : Fin D.r} {n m : ℕ} (h : PlaceLiesAbove w (D.q i n)) (h' : PlaceLiesAbove w (D.q j m)) :
    i = j ∧ n = m := by
  have h1 : D.q i n = D.q j m := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D h h'
  have h2 : ((i, n) : Fin D.r × ℕ) = (j, m) := D.hq h1
  simp only [Prod.mk.injEq] at h2; exact h2

theorem not_P {n : ℕ} {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} (h : PlaceLiesAbove w (D.q i n)) : ¬ D.LiesAbovePlaceSet₂ D.P w := by
  rintro ⟨v, hv, hov⟩
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov h] at hv
  exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)

theorem not_p {n : ℕ} {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} (h : PlaceLiesAbove w (D.q i n)) (wp : PlP D) : wp.1 ≠ w := by
  intro he
  exact D.qS i n (D.hS0 _ ((ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver h B.p).1 (he ▸ wp.2)))

theorem localComponent_mem_parahoric_at_auxiliary_place {n cc : ℕ} (hcc : 1 ≤ cc) (u : LevelSubgroup D n cc) {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    atW D w u.1 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 := by
  have hu : u.1 ∈ LevelSubgroupConditions D n cc := by
    rw [← (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc).1]; exact u.2
  exact (hu w).2.2.1 hw

theorem unif_ne {w : RamanujanSelberg.Pl D.K} {j : Fin D.r} {n : ℕ} (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K) :
    e (D.unif j n) ≠ 0 := by
  rw [Ne, map_eq_zero_iff e e.injective]
  intro h0; have := D.hunif j n; rw [h0, Valuation.map_zero] at this; exact WithZero.zero_ne_coe this

def Good (D : Datum B) (w0 : RamanujanSelberg.Pl D.K) (k : ℕ) (t : FiniteAdelicGL₁₁ D) : Prop :=
  ∃ (n' : ℕ) (j : Fin D.r), PlaceLiesAbove w0 (D.q j n') ∧ ∃ e : (D.q j n').adicCompletion D.F →+* w0.adicCompletion D.K,
    (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w0 x) ∧
    IsLocAt D w0 (Matrix.diagonal fun j' : Fin D.N => if j'.val < k then
      (if Str D w0 then e (D.unif j n') else (e (D.unif j n'))⁻¹) else 1) t

theorem good_diag (hEU : EUnif) {w0 : RamanujanSelberg.Pl D.K} {k : ℕ} {t : FiniteAdelicGL₁₁ D} (ht : Good D w0 k t) {i : Fin D.r} {n : ℕ}
    (hi : PlaceLiesAbove w0 (D.q i n)) (e0 : (D.q i n).adicCompletion D.F →+* w0.adicCompletion D.K)
    (he0 : ∀ x : D.F, e0 (algebraMap D.F _ x) = baseToCompletion (D := D) w0 x) :
    (atW D w0 t).val = Matrix.diagonal (fun j' : Fin D.N => if j'.val < k then
      (if Str D w0 then e0 (D.unif i n) else (e0 (D.unif i n))⁻¹) else 1) ∧ ∀ w, w ≠ w0 → atW D w t = 1 := by
  obtain ⟨n', j, hj, e, he, ht1, ht2⟩ := ht
  obtain ⟨rfl, rfl⟩ := q_eq hj hi
  rw [← ((hEU B D j n' w0 hj).2 e e0 he he0).2]
  exact ⟨ht1, ht2⟩

theorem t_unique (hEU : EUnif) {w0 : RamanujanSelberg.Pl D.K} {k : ℕ} {t t' : FiniteAdelicGL₁₁ D} (ht : Good D w0 k t) (ht' : Good D w0 k t') :
    t = t' := by
  obtain ⟨n', j, hj, e, he, h1, h2⟩ := ht'
  have hd := good_diag hEU ht hj e he
  refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w => ?_
  by_cases hw : w = w0
  · subst hw; exact Units.ext (hd.1.trans h1.symm)
  · rw [hd.2 w hw, h2 w hw]

theorem cmp (hEU : EUnif) (hRO : ResOne) {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}
    (hop : OpHyp D c W0 n 𝔞 cc) {w0 : RamanujanSelberg.Pl D.K} (hw0 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w0) (k : ℕ) {t0 : FiniteAdelicGL₁₁ D}
    (ht0 : Good D w0 k t0) : Cmp (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) t0 (positiveMonoidAction D c W0 n 𝔞) := by
  intro u1 u2
  obtain ⟨i0, hi0⟩ := rn_above hw0
  obtain ⟨-, hcc, H⟩ := hop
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
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc H (u1 * u2)]
  unfold positiveMonoidAction
  rw [hp, hneb, hlog]
  have h1 : ∀ y ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => by rw [one_smul]; exact H.1 (u1 * u2) y hy
  unfold scAct
  rw [dif_pos h1]
  congr 1
  congr 1
  ext y
  simp

end ArtinGaloisProofs.AuxiliaryPlaceOperator
