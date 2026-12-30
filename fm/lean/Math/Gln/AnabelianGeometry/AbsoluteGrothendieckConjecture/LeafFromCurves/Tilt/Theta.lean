import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.Tilt.NormedField

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 WittVector Ideal

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [hK : Fact (‖(p : K)‖ = (p : ℝ)⁻¹)] [IsAlgClosed K]

def preTiltToUnitBall : unitBallPreTilt p K →+* ultrametricClosedUnitBallSubring (tiltFractionField₂ p K) :=
  (preTiltInclusion p K).codRestrict (ultrametricClosedUnitBallSubring (tiltFractionField₂ p K)) (fun a => by
    show ‖preTiltInclusion p K a‖ ≤ 1
    rw [norm_preTiltInclusion]; exact norm_untiltToField_le_one a)

theorem toO_bij : Function.Bijective (preTiltToUnitBall p K) := by
  refine ⟨fun a b h => preTiltInclusion_injective (congrArg Subtype.val h), fun y => ?_⟩
  obtain ⟨a, ha⟩ := exists_preTiltInclusion_of_norm_tiltSharp_le_one (p := p) (K := K) (x := (y : tiltFractionField₂ p K)) (by
    rw [← tiltFractionField_norm_def]; exact y.2)
  exact ⟨a, Subtype.ext ha.symm⟩

def preTiltEquivUnitBall : unitBallPreTilt p K ≃+* ultrametricClosedUnitBallSubring (tiltFractionField₂ p K) := RingEquiv.ofBijective (preTiltToUnitBall p K) (toO_bij p K)

variable {p K}

theorem coe_preTiltEquivUnitBall (a : unitBallPreTilt p K) : ((preTiltEquivUnitBall p K a : ultrametricClosedUnitBallSubring (tiltFractionField₂ p K)) : tiltFractionField₂ p K) = preTiltInclusion p K a :=
  rfl

theorem wittVector_map_tiltIso_map_symm (x : WittVectorUnitBall p (tiltFractionField₂ p K)) :
    WittVector.map (preTiltEquivUnitBall p K).toRingHom (WittVector.map (preTiltEquivUnitBall p K).symm.toRingHom x) = x := by
  ext n; simp [WittVector.map_coeff]

theorem witt_map_symm_map_preTiltEquivUnitBall (x : WittVector p (unitBallPreTilt p K)) :
    WittVector.map (preTiltEquivUnitBall p K).symm.toRingHom (WittVector.map (preTiltEquivUnitBall p K).toRingHom x) = x := by
  ext n; simp [WittVector.map_coeff]

variable (p K)

def tiltTheta : WittVectorUnitBall p (tiltFractionField₂ p K) →+* K :=
  (ultrametricClosedUnitBallSubring K).subtype.comp
    ((fontaineTheta (ultrametricClosedUnitBallSubring K) p).comp (WittVector.map (preTiltEquivUnitBall p K).symm.toRingHom))

variable {p K}

theorem tiltTheta_apply (x : WittVectorUnitBall p (tiltFractionField₂ p K)) :
    tiltTheta p K x = ((fontaineTheta (ultrametricClosedUnitBallSubring K) p (WittVector.map (preTiltEquivUnitBall p K).symm.toRingHom x) :
      ultrametricClosedUnitBallSubring K) : K) := rfl

theorem norm_tiltTheta_le_one (x : WittVectorUnitBall p (tiltFractionField₂ p K)) : ‖tiltTheta p K x‖ ≤ 1 := by
  rw [tiltTheta_apply]; exact (fontaineTheta (ultrametricClosedUnitBallSubring K) p _).2

theorem exists_tiltTheta_eq_of_norm_le_one (y : K) (hy : ‖y‖ ≤ 1) : ∃ x : WittVectorUnitBall p (tiltFractionField₂ p K), tiltTheta p K x = y := by
  obtain ⟨w, hw⟩ := surjective_fontaineTheta (R := ultrametricClosedUnitBallSubring K) (p := p) isSemiperfectModP_closedUnitBall ⟨y, hy⟩
  refine ⟨WittVector.map (preTiltEquivUnitBall p K).toRingHom w, ?_⟩
  rw [tiltTheta_apply, witt_map_symm_map_preTiltEquivUnitBall, hw]

theorem tiltTheta_teichmuller (x : ultrametricClosedUnitBallSubring (tiltFractionField₂ p K)) :
    tiltTheta p K (teichmuller p x) = tiltSharp p K (x : tiltFractionField₂ p K) := by
  obtain ⟨a, rfl⟩ := (preTiltEquivUnitBall p K).surjective x
  rw [tiltTheta_apply, WittVector.map_teichmuller, fontaineTheta_teichmuller, coe_preTiltEquivUnitBall, tiltSharp_preTiltInclusion,
    untiltToField_apply]
  simp

end

end AbsoluteGrothendieck.TiltCurvesLeaf
