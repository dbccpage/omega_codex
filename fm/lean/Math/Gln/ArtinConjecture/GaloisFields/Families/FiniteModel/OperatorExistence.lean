import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalConjugation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.ConvolutionOperator
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.ResidueDegreeOne
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
open ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {R : Type} [CommRing R] [Algebra c.O R]
  {φ : LevelWeightDiamondAlgebra D c n →+* R}

theorem invNebentypusInRing_congr (φ : LevelWeightDiamondAlgebra D c n →+* R) {x y : FiniteAdelicGL₁₁ D}
    (hP : ∀ w, D.LiesAbovePlaceSet₂ D.P w → lowerBlockDet D (D.N - 1) (atW D w x) = lowerBlockDet D (D.N - 1) (atW D w y))
    (hR : ∀ w, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → lowerBlockDet D (B.b + 1) (atW D w x) = lowerBlockDet D (B.b + 1) (atW D w y)) :
    invNebentypusInRing φ x = invNebentypusInRing φ y := by
  have h1 : normDetCharacter D x = normDetCharacter D y := by
    unfold normDetCharacter
    exact finprod_congr fun w => finprod_congr fun hw => by rw [hP w hw]
  have h2 : logLowerBlockDet D n x = logLowerBlockDet D n y := by
    unfold logLowerBlockDet
    exact finprod_congr fun w => finprod_congr fun hw => by rw [hR w hw]
  unfold invNebentypusInRing
  rw [h1, h2]

theorem invNebentypusInRing_congr2 (φ : LevelWeightDiamondAlgebra D c n →+* R) (x y : FiniteAdelicGL₁₁ D)
    (h : ∀ (w' : RamanujanSelberg.Pl D.K) (k : ℕ), lowerBlockDet D k (atW D w' x) = lowerBlockDet D k (atW D w' y)) : invNebentypusInRing φ x = invNebentypusInRing φ y :=
  invNebentypusInRing_congr φ (fun w _ => h w _) (fun w _ => h w _)

theorem coefficientAction_eq_one {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ∀ u : LevelSubgroup D n cc, u.1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w → baseChangeTwistedRep W0 φ cc u = 1 := by
  intro u hu
  have hp : pPart D u.1 = pPart D 1 := ArtinGaloisProofs.DoubleCosetSumOperator.pPart_eq hw hu
  have hn : invNebentypusInRing φ u.1 = invNebentypusInRing φ 1 := by
    simp only [invNebentypusInRing, ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hu, ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hu]
  unfold baseChangeTwistedRep
  exact ArtinGaloisProofs.DoubleCosetSumOperator.twRep_triv _ _ _ _ hp hn

theorem exT (w : PlaceOutsideLevel D n) (i : Fin D.N) :
    ∃ ψ, IsTop D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w.1 (i.val + 1) ψ := by
  have hw := w.2
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.DoubleCosetSumOperator.exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := baseChangeTwistedRep W0 φ cc)
    (Good := fun t => ∃ π, IsUnif π ∧
      IsLocAt D w.1 (Matrix.diagonal fun j => if j.val < i.val + 1 then π else 1) t)
    (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w.1) (coefficientAction_eq_one (W0 := W0) (φ := φ) hw) (fun t ⟨_, _, ht⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 ht.2)
    (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ => ArtinGaloisProofs.DoubleCosetSumOperator.ratio_mem hw
      (fun π (j : Fin D.N) => if j.val < i.val + 1 then π else 1)
      (fun π π' h h' j => by
        by_cases hj : j.val < i.val + 1
        · simp only [hj, if_true]; exact ⟨ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h, ArtinGaloisProofs.DoubleCosetSumOperator.unif_ratio h h'⟩
        · simp [hj])
      hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩

theorem comm_coefficientAction_normalizedAction (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D)
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) t (centralElementAction W0 R w π) := by
  intro u hu v
  unfold baseChangeTwistedRep twRep
  split_ifs with hact
  · show centralElementAction W0 R w π (twAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1) u v) =
      twAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1) ⟨_, hu⟩ (centralElementAction W0 R w π v)
    unfold centralElementAction
    split_ifs with hp
    swap
    · simp
    by_cases hpres : ∀ u : LevelSubgroup D n cc, ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (pPart D u.1) x ∈ DescendedBasicLattice c W0
    · have hε : invNebentypusInRing φ (t * u * t⁻¹) = invNebentypusInRing φ u := invNebentypusInRing_congr2 φ _ _ (ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht u)
      have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
        ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩) (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
      exact ArtinGaloisProofs.UOperatorCommutation.comm_abs _ _ (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1) u ⟨_, hu⟩ _ _ hpres hε
        (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact ArtinGaloisProofs.UOperatorCommutation.pPart_conj _ _) v
    · push Not at hpres
      obtain ⟨u0, x0, hx0, hnot⟩ := hpres
      have h0 : twAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1) u0 = 0 := by
        unfold twAct
        rw [dif_neg]
        exact fun h => hnot (h x0 hx0)
      have hall : ∀ m : BasicLatticeBaseChange W0 (c := c) R, m = 0 := fun m => by
        have := congrArg (fun F => F m) (hact.2 u0 u0⁻¹)
        simp only [mul_inv_cancel, hact.1, h0, zero_mul] at this
        simpa using this
      exact (hall _).trans (hall _).symm
  · rfl

theorem exU (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif π) :
    ∃ ψ, IsUpOperator D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w π (centralElementAction W0 R w π) ψ := by
  have hπ0 : π ≠ 0 := by
    intro h
    unfold IsUnif at hπ
    rw [h] at hπ
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  by_cases ht : ∃ t, IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t
  · refine ⟨ArtinGaloisProofs.UOperatorCommutation.doubleCosetOperatorBy D _ _ ht.choose (centralElementAction W0 R w π), hπ, fun t ht' => ?_⟩
    have e : t = ht.choose := ArtinGaloisProofs.UOperatorCommutation.locAt_unique ht' ht.choose_spec
    rw [e]
    exact ArtinGaloisProofs.UOperatorCommutation.isDoubleCosetOperatorOnReps_dop (comm_coefficientAction_normalizedAction (W0 := W0) (φ := φ) (cc := cc) w π hπ0 _ ht.choose_spec)
  · exact ⟨0, hπ, fun t ht' => absurd ⟨t, ht'⟩ ht⟩


section act
variable (H : TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1))

theorem coefficientAction_eq_smul_baseChange (u : LevelSubgroup D n cc) : baseChangeTwistedRep W0 φ cc u = ((invNebentypusInRing φ u.1 : Rˣ) : R) •
    LinearMap.baseChange R (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (H.1 u)) :=
  ArtinGaloisProofs.LocalLevelHeckeOperator.twRep_eq D (DescendedBasicLattice c W0) R _ _ H u

open ArtinGaloisProofs.LocalLevelHeckeOperator in
theorem compat (hh : RamifiedHeckeFunction D c W0) (F : Fu D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc)) (g : FiniteAdelicGL₁₁ D) (u : LevelSubgroup D n cc) (x x' : FiniteAdelicGL₁₁ D)
    (hx : hh.h x ≠ 0) (hx' : hh.h x' ≠ 0) (hm : x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x) ∈ LocalLevelProductSet D) (H' : TwIsAct (DescendedBasicLattice c W0)
      R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1)) :
    scAct D (DescendedBasicLattice c W0) R ((hh.h x : c.O) : Ql B.p) (pPart D x) (F.1 (g * u.1 * x)) =
      baseChangeTwistedRep W0 φ cc u⁻¹ (scAct D (DescendedBasicLattice c W0) R ((hh.h x' : c.O) : Ql B.p) (pPart D x') (F.1 (g * x'))) := by
  have huS := maskG_mem_tameLevelSet D u.2
  have huo : adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1 ∈ LevelSubgroup D n cc := by
    have e : adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1 = (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1)⁻¹ * u.1 := adelicGroup_eq_of_localComponent_eq D fun w => by
      rw [map_mul, map_inv, localComponent_adelicRestrictToPlaces, localComponent_adelicRestrictToPlaces]
      by_cases hw : IsPlaceOutsideP D w
      · rw [if_neg (not_not.mpr hw), if_pos hw, inv_mul_cancel]
      · rw [if_pos hw, if_neg hw, inv_one, one_mul]
    rw [e]
    exact (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem (mem_levelSubgroup_of_mem_tameLevelSet D huS)) u.2
  have hv : x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x) * adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1 ∈ LevelSubgroup D n cc :=
    (LevelSubgroup D n cc).mul_mem (mem_levelSubgroup_of_mem_tameLevelSet D hm) huo
  have key1 : g * u.1 * x = g * x' * (x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x) * adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1) :=
    adelicGroup_eq_of_localComponent_eq D fun w => by
      simp only [map_mul, map_inv, localComponent_adelicRestrictToPlaces]
      by_cases hw : IsPlaceOutsideP D w
      · rw [if_pos hw, if_neg (not_not.mpr hw)]
        group
      · rw [if_neg hw, if_pos hw, hh.supp x hx w hw, hh.supp x' hx' w hw]
        group
  rw [key1, F.2 ⟨_, hv⟩ (g * x'), coefficientAction_eq_smul_baseChange H', LinearMap.smul_apply, map_smul,
    scaledAction_baseChange_apply D _ _ _ _ _ (hh.integ x), coefficientAction_eq_smul_baseChange H', LinearMap.smul_apply,
    baseChange_scaledAction_apply D _ _ _ _ _ (hh.integ x')]
  have e_neb : invNebentypusInRing φ ((⟨_, hv⟩ : LevelSubgroup D n cc)⁻¹ : LevelSubgroup D n cc).1 = invNebentypusInRing φ (u⁻¹ : LevelSubgroup D n cc).1 := by
    have key : ∀ w, ¬ IsPlaceOutsideP D w → atW D w ((⟨_, hv⟩ : LevelSubgroup D n cc)⁻¹ : LevelSubgroup D n cc).1 = atW D w (u⁻¹ : LevelSubgroup D n cc).1 := by
      intro w hc
      simp only [InvMemClass.coe_inv, map_inv, map_mul, localComponent_adelicRestrictToPlaces, if_neg hc, if_pos hc, hh.supp x hx w hc,
        hh.supp x' hx' w hc]
      group
    refine invNebentypusInRing_congr φ (fun w hw => ?_) (fun w hw => ?_)
    · rw [key w fun h => not_in_P_of_isPlaceOutsideP D h hw]
    · rw [key w fun h => not_in_auxiliary_of_isPlaceOutsideP D h hw]
  have e_h : hh.h x = hh.h x' := by
    have := hh.binv x' (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1)⁻¹ (x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x)) ((TameLocalLevelSubgroup D).inv_mem huS) hm
    rw [← this]
    congr 1
    group
  have e_p : pPart D x * pPart D ((⟨_, hv⟩ : LevelSubgroup D n cc)⁻¹ : LevelSubgroup D n cc).1 = pPart D (u⁻¹ : LevelSubgroup D n cc).1 * pPart D x' := by
    rw [← pPart_mul, ← pPart_mul]
    congr 1
    apply adelicGroup_eq_of_localComponent_eq D
    intro w
    simp only [InvMemClass.coe_inv, map_inv, map_mul, localComponent_adelicRestrictToPlaces]
    by_cases hw : IsPlaceOutsideP D w
    · rw [if_pos hw, if_neg (not_not.mpr hw)]
      group
    · rw [if_neg hw, if_pos hw, hh.supp x hx w hw, hh.supp x' hx' w hw]
      group
  rw [e_neb, e_h, e_p]

def psiL (hh : RamifiedHeckeFunction D c W0) (Rs0 : Finset (FiniteAdelicGL₁₁ D)) (hR : ArtinGaloisProofs.LocalLevelHeckeOperator.Valid D hh Rs0) :
    Fu D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) →ₗ[R] Fu D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) where
  toFun F := ⟨fun g => ∑ x ∈ Rs0, scAct D (DescendedBasicLattice c W0) R ((hh.h x : c.O) : Ql B.p) (pPart D x) (F.1 (g * x)),
    fun u g => by
      rw [map_sum]
      exact ArtinGaloisProofs.LocalLevelHeckeOperator.sum_reindex D hh hR hR (ArtinGaloisProofs.LocalLevelHeckeOperator.maskG_mem_tameLevelSet D u.2) _ _ fun x hx x' hx' hm =>
        compat hh F g u x x' (hR.1 x hx) (hR.1 x' hx') hm H⟩
  map_add' F F' := Subtype.ext (funext fun g => by
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib])
  map_smul' r F := Subtype.ext (funext fun g => by
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply])

include H in
theorem exists_isHeckeElementOperator (hh : RamifiedHeckeFunction D c W0) : ∃ ψ, IsHeckeElementOperator W0 φ cc hh ψ := by
  by_cases hex : ∃ Rs, ArtinGaloisProofs.LocalLevelHeckeOperator.Valid D hh Rs
  · obtain ⟨Rs0, hR⟩ := hex
    refine ⟨Rep.ofHom ⟨psiL H hh Rs0 hR, fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => by
      show ∑ x ∈ Rs0, _ = ∑ x ∈ Rs0, _
      simp only [mul_assoc]
      rfl)⟩, fun Rs h1 h2 F g => ?_⟩
    show ∑ x ∈ Rs0, _ = _
    refine (ArtinGaloisProofs.LocalLevelHeckeOperator.sum_reindex D hh ⟨h1, h2⟩ hR (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem _ _ fun x hx x' hx' hm => ?_).symm
    have := compat hh F g 1 x x' (h1 x hx) (hR.1 x' hx') (by rw [OneMemClass.coe_one, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces_outsideP_one]; exact hm) H
    rw [OneMemClass.coe_one, mul_one, inv_one, map_one] at this
    exact this
  · exact ⟨0, fun Rs h1 h2 => absurd ⟨Rs, h1, h2⟩ hex⟩

section brk
open ArtinGaloisProofs.AuxiliaryPlaceOperator

include H in
theorem cmp (hcc : 1 ≤ cc) {w0 : RamanujanSelberg.Pl D.K} (hw0 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w0) (k : ℕ) {t0 : FiniteAdelicGL₁₁ D}
    (ht0 : Good D w0 k t0) : Cmp (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) t0 (monoidActionOverRing W0 φ) := by
  intro u1 u2
  obtain ⟨i0, hi0⟩ := rn_above hw0
  have hEU := ArtinGalois.Fam.eUnif_holds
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
    refine term_eq n w _ _ (valued_blockDet_eq_one_of_mem_parahoric (hJ _) (hJ' _)) (fun i hi => ArtinGalois.Fam.resOne_holds B D i n w hi)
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
  rw [coefficientAction_eq_smul_baseChange H (u1 * u2)]
  unfold monoidActionOverRing
  rw [hp, hneb, hlog]
  have h1 : ∀ y ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D ((u1 * u2 : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D))) y ∈ DescendedBasicLattice c W0 :=
    fun y hy => by rw [one_smul]; exact H.1 (u1 * u2) y hy
  unfold scAct
  rw [dif_pos h1]
  congr 1
  congr 1
  ext y
  simp

include H in
theorem exists_bracketOperator_overRing (hcc : 1 ≤ cc) (w0 : RamanujanSelberg.Pl D.K) (hw0 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w0) :
    (∀ i ≤ B.b + 1, ∃ ψ, IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w0 i (monoidActionOverRing W0 φ) ψ) ∧
      (∀ i ≤ B.b, ∃ ψ, IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w0 i (monoidActionOverRing W0 φ) ψ) := by
  have key : ∀ k : ℕ, ∃ ψ, IsPosK D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc) w0 k (monoidActionOverRing W0 φ) ψ := by
    intro k
    by_cases hex : ∃ t, Good D w0 k t
    · obtain ⟨t0, ht0⟩ := hex
      obtain ⟨ψ, hψ⟩ := exists_isDoubleCosetOperator_of_compatible (cmp H hcc hw0 k ht0)
      refine ⟨ψ, fun n' j hj e he t ht => ?_⟩
      rw [t_unique ArtinGalois.Fam.eUnif_holds ⟨n', j, hj, e, he, ht⟩ ht0]
      exact hψ
    · exact ⟨𝟙 _, fun n' j hj e he t ht => absurd ⟨t, n', j, hj, e, he, ht⟩ hex⟩
  exact ⟨fun i hi => (key i).imp fun ψ h => ⟨hi, h⟩, fun i hi => (key _).imp fun ψ h => ⟨hi, h⟩⟩
end brk

include H in
theorem exists_operator_over_ring (hcc : 1 ≤ cc) (πU : ∀ w : PPl D, w.1.adicCompletion D.K) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (x : AllOperatorIndex D c W0 n) : ∃ ψ, IsIndexedOperatorOverRing W0 φ cc πU x ψ := by
  rcases x with (w | ⟨w, j⟩ | ⟨w, j⟩) | ⟨w, j⟩ | hh
  · exact exU w.1 (πU w) (hπ w)
  · exact (exists_bracketOperator_overRing H hcc w.1 w.2).1 j.val (by omega)
  · exact (exists_bracketOperator_overRing H hcc w.1 w.2).2 j.val (by omega)
  · exact exT w j
  · exact exists_isHeckeElementOperator H hh

end act
end ArtinGaloisProofs.CochainReductionModIdeal
