import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField

noncomputable section

def absoluteValueOfRingHom {R S : Type*} [Field R] [NormedField S] (φ : R →+* S) : AbsoluteValue R ℝ where
  toFun y := ‖φ y‖
  map_mul' a b := by simp
  nonneg' a := norm_nonneg _
  eq_zero' a := by simp
  add_le' a b := by simpa using norm_add_le (φ a) (φ b)

theorem absoluteValueOfRingHom_apply {R S : Type*} [Field R] [NormedField S] (φ : R →+* S) (y : R) :
    absoluteValueOfRingHom φ y = ‖φ y‖ := rfl

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
attribute [-instance] IsTopologicalAddTorsor.regularSpace IsTopologicalAddTorsor.t0Space IsTopologicalTorsor.regularSpace IsTopologicalTorsor.t0Space PolynormableSpace.continuousSMul instNontrivialTopologyOfT0SpaceOfNontrivial Ring.HasFiniteQuotients.instFiniteQuotientIdealOfNeZero IsLocalRing.instFiniteQuotientIdealHPowNatMaximalIdealOfIsNoetherianRingOfResidueField instIsMulCommutativeSubtypeMemMinOfIsConcreteLE instIsMulCommutativeSubtypeMemMinOfIsConcreteLE_1 instInfiniteSubtypeMemSubgroupOfIsCyclicOfNontrivial instInfiniteSubtypeMemAddSubgroupOfIsAddCyclicOfNontrivial Matrix.instBorelSpaceOfCountableOfSecondCountableTopology Pi.instCharZero Pi.instExpChar Matrix.instCharZero Matrix.instExpChar Algebra.HasSeparableResidueFieldsAt.isSeparable Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient UniqueFactorizationMonoid.instWfDvdMonoidOfSubsingleton Sigma.isEmpty_fibers CategoryTheory.instIsDiscreteOfSubsingletonOfIsThin CategoryTheory.instLocallySmallOfIsAccessibleCategory in
attribute [local instance 2000] Module.Free.of_divisionRing DivisionSemiring.to_moduleIsTorsionFree FiniteDimensional.finiteDimensional_submodule MeasureTheory.Measure.IsHaarMeasure.sigmaFinite MeasureTheory.Measure.IsAddHaarMeasure.sigmaFinite MeasureTheory.instSFiniteOfSigmaFinite IsTopologicalGroup.regularSpace instR1Space sigmaCompactSpace_of_locallyCompact_secondCountable TopologicalSpace.SecondCountableTopology.to_firstCountableTopology BorelSpace.opensMeasurable Subtype.borelSpace Prod.borelSpace secondCountableTopologyEither_of_right in
set_option synthInstance.maxHeartbeats 1600000 in
theorem mem_fieldRange_completedMaxUnramified_of_isAlgebraic (P : GaussField (completedMaxUnramified p) d) (x : P.H)
    (hx : IsAlgebraic P.iK.fieldRange x) : x ∈ P.iK.fieldRange := by
  classical
  letI : Algebra (completedMaxUnramified p) P.H := P.iK.toAlgebra
  have hx' : IsAlgebraic (completedMaxUnramified p) x := by
    let e : completedMaxUnramified p ≃+* P.iK.fieldRange :=
      RingEquiv.ofBijective P.iK.rangeRestrictField
        ⟨fun a b h => P.iK.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hy
          exact ⟨a, rfl⟩⟩
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (RingHom.id P.H) Function.injective_id
      (RingHom.ext fun a => rfl)).mp hx
  haveI hEfin : FiniteDimensional (completedMaxUnramified p) (completedMaxUnramified p)⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional hx'.isIntegral
  haveI : Algebra.IsAlgebraic (completedMaxUnramified p) (completedMaxUnramified p)⟮x⟯ := Algebra.IsAlgebraic.of_finite _ _
  let ℓ : (completedMaxUnramified p)⟮x⟯ →ₐ[completedMaxUnramified p] ℂ_[p] := IsAlgClosed.lift
  have hnorm : ∀ y : (completedMaxUnramified p)⟮x⟯, ‖ℓ y‖ = ‖(y : P.H)‖ := by
    intro y
    have h1 := spectralNorm_unique_field_norm_ext (K := completedMaxUnramified p) (L := (completedMaxUnramified p)⟮x⟯)
      (f := absoluteValueOfRingHom ℓ.toRingHom) (fun a => by
        rw [absoluteValueOfRingHom_apply]
        change ‖ℓ (algebraMap (completedMaxUnramified p) _ a)‖ = _
        rw [AlgHom.commutes]
        rfl) y
    have h2 := spectralNorm_unique_field_norm_ext (K := completedMaxUnramified p) (L := (completedMaxUnramified p)⟮x⟯)
      (f := absoluteValueOfRingHom (algebraMap (completedMaxUnramified p)⟮x⟯ P.H)) (fun a => by
        rw [absoluteValueOfRingHom_apply]
        exact P.baseEmbedding_norm a) y
    rw [absoluteValueOfRingHom_apply] at h1 h2
    exact h1.trans h2.symm
  let eL : (completedMaxUnramified p)⟮x⟯ ≃ₐ[completedMaxUnramified p] ℓ.fieldRange := AlgEquiv.ofInjectiveField ℓ
  haveI : FiniteDimensional (completedMaxUnramified p) ℓ.fieldRange :=
    LinearEquiv.finiteDimensional eL.toLinearEquiv
  have hrank : Module.finrank (completedMaxUnramified p) ℓ.fieldRange =
      Module.finrank (completedMaxUnramified p) (completedMaxUnramified p)⟮x⟯ := eL.toLinearEquiv.finrank_eq.symm
  obtain ⟨vp, hvpL, hv0, hv1, -, hK, -⟩ :=
    (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).KPrimeExtensionsTotallyRamified ℓ.fieldRange inferInstance
  obtain ⟨w, hw⟩ := AlgHom.mem_fieldRange.mp hvpL
  have hwn : ‖(w : P.H)‖ = ‖vp‖ := by rw [← hnorm, hw]
  have hw0 : (w : P.H) ≠ 0 := by
    intro h; rw [h, norm_zero] at hwn; exact hv0.ne hwn
  obtain ⟨c, hc⟩ := P.val (w : P.H) hw0
  have hc0 : (c : ℂ_[p]) ≠ 0 := by
    intro h
    have : ‖c‖ = 0 := by rw [norm_coe_completedMaxUnramified, h, norm_zero]
    rw [← hc, hwn] at this
    exact hv0.ne' this
  obtain ⟨k, hk⟩ := hK (c : ℂ_[p]) c.2 hc0
  have hk' : ‖vp‖ ^ (1 : ℤ) = ‖vp‖ ^ ((Module.finrank (completedMaxUnramified p) ℓ.fieldRange : ℤ) * k) := by
    rw [zpow_one, ← hk, ← hwn, hc]
    rfl
  have h1 : (1 : ℤ) = (Module.finrank (completedMaxUnramified p) ℓ.fieldRange : ℤ) * k :=
    (zpow_right_strictAnti₀ hv0 hv1).injective hk'
  have hn : (Module.finrank (completedMaxUnramified p) ℓ.fieldRange : ℤ) = 1 :=
    Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) h1.symm
  have hn' : Module.finrank (completedMaxUnramified p) (completedMaxUnramified p)⟮x⟯ = 1 := by
    rw [← hrank]; exact_mod_cast hn
  have hbot : (completedMaxUnramified p)⟮x⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp hn'
  have hxE : x ∈ (completedMaxUnramified p)⟮x⟯ := IntermediateField.mem_adjoin_simple_self _ x
  rw [hbot] at hxE
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hxE
  exact RingHom.mem_fieldRange.mpr ⟨a, ha⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
