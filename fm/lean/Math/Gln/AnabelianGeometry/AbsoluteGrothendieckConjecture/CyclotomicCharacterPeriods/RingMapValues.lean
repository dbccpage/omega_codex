import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem cyclotomicWittLift_root {B : Type} [CommRing B] (f : wittTiltIntegers p →+* B) (x : B)
    (hx : (cyclotomic (p ^ (k + 1)) B).eval x = 0) : cyclotomicWittLift (k := k) f x hx (cyclotomicWittRoot p k) = x := by
  simp [cyclotomicWittLift, cyclotomicWittRoot]

theorem cyclotomicWittLift_of {B : Type} [CommRing B] (f : wittTiltIntegers p →+* B) (x : B)
    (hx : (cyclotomic (p ^ (k + 1)) B).eval x = 0) (a : wittTiltIntegers p) :
    cyclotomicWittLift (k := k) f x hx (cyclotomicWittOf p k a) = f a := by
  simp [cyclotomicWittLift, cyclotomicWittOf]

theorem cyclotomicWitt_ringHom_ext {B : Type} [CommRing B] {f g : cyclotomicWittRing p k →+* B}
    (h1 : ∀ a : wittTiltIntegers p, f (cyclotomicWittOf p k a) = g (cyclotomicWittOf p k a)) (h2 : f (cyclotomicWittRoot p k) = g (cyclotomicWittRoot p k)) :
    f = g :=
  AdjoinRoot.ringHom_ext (RingHom.ext h1) h2

theorem cyclotomicWittFrobenius_root : cyclotomicWittFrobenius p k (cyclotomicWittRoot p k) = cyclotomicWittRoot p k := cyclotomicWittLift_root _ _ _

theorem cyclotomicWittFrobenius_of (a : wittTiltIntegers p) :
    cyclotomicWittFrobenius p k (cyclotomicWittOf p k a) = cyclotomicWittOf p k (WittVector.frobenius a) :=
  cyclotomicWittLift_of _ _ _ a

theorem frobenius_teichmullerLift (x : TiltIntegers p) : cyclotomicWittFrobenius p k (cyclotomicWittTeichmuller p k x) = cyclotomicWittTeichmuller p k (x ^ p) := by
  show cyclotomicWittFrobenius p k (cyclotomicWittOf p k (WittVector.teichmuller p x)) =
    cyclotomicWittOf p k (WittVector.teichmuller p (x ^ p))
  rw [cyclotomicWittFrobenius_of, WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def]

theorem cyclotomicWittAction_root (σ : padicInertiaSubgroup p) : cyclotomicWittAction p k σ (cyclotomicWittRoot p k) = cyclotomicWittRoot p k := cyclotomicWittLift_root _ _ _

theorem cyclotomicWittAction_of (σ : padicInertiaSubgroup p) (x : wittTiltIntegers p) :
    cyclotomicWittAction p k σ (cyclotomicWittOf p k x) = cyclotomicWittOf p k (WittVector.map (galoisHomTiltIntegers p σ) x) :=
  cyclotomicWittLift_of _ _ _ x

theorem action_teichmullerLift (σ : padicInertiaSubgroup p) (x : TiltIntegers p) :
    cyclotomicWittAction p k σ (cyclotomicWittTeichmuller p k x) = cyclotomicWittTeichmuller p k (σ • x) := by
  show cyclotomicWittAction p k σ (cyclotomicWittOf p k (WittVector.teichmuller p x)) =
    cyclotomicWittOf p k (WittVector.teichmuller p (σ • x))
  rw [cyclotomicWittAction_of, WittVector.map_teichmuller, tiltIntegers_smul_def]

theorem cyclotomicWittAction_frobenius (σ : padicInertiaSubgroup p) (a : cyclotomicWittRing p k) :
    cyclotomicWittAction p k σ (cyclotomicWittFrobenius p k a) = cyclotomicWittFrobenius p k (cyclotomicWittAction p k σ a) := by
  have h : (cyclotomicWittAction p k σ).comp (cyclotomicWittFrobenius p k) = (cyclotomicWittFrobenius p k).comp (cyclotomicWittAction p k σ) := by
    refine cyclotomicWitt_ringHom_ext (fun x => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, cyclotomicWittFrobenius_of, cyclotomicWittAction_of]
      congr 1
      ext n
      simp only [WittVector.map_coeff, WittVector.coeff_frobenius_charP, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, cyclotomicWittFrobenius_root, cyclotomicWittAction_root]
  exact RingHom.congr_fun h a

theorem cyclotomicWittReduction_root : cyclotomicWittReduction p k (cyclotomicWittRoot p k) = 1 := cyclotomicWittLift_root _ _ _

theorem cyclotomicWittReduction_of (x : wittTiltIntegers p) : cyclotomicWittReduction p k (cyclotomicWittOf p k x) = x.coeff 0 := by
  rw [cyclotomicWittReduction, cyclotomicWittLift_of, WittVector.constantCoeff_apply]

theorem reduction_teichmullerLift (x : TiltIntegers p) : cyclotomicWittReduction p k (cyclotomicWittTeichmuller p k x) = x := by
  show cyclotomicWittReduction p k (cyclotomicWittOf p k (WittVector.teichmuller p x)) = x
  rw [cyclotomicWittReduction_of, WittVector.teichmuller_coeff_zero]

theorem cyclotomicWittReduction_frobenius (a : cyclotomicWittRing p k) : cyclotomicWittReduction p k (cyclotomicWittFrobenius p k a) = cyclotomicWittReduction p k a ^ p := by
  have h : (cyclotomicWittReduction p k).comp (cyclotomicWittFrobenius p k) = (frobenius (TiltIntegers p) p).comp (cyclotomicWittReduction p k) := by
    refine cyclotomicWitt_ringHom_ext (fun x => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, cyclotomicWittFrobenius_of, cyclotomicWittReduction_of,
        WittVector.coeff_frobenius_charP, frobenius_def]
    · simp only [RingHom.coe_comp, Function.comp_apply, cyclotomicWittFrobenius_root, cyclotomicWittReduction_root, map_one]
  have h2 := RingHom.congr_fun h a
  rwa [RingHom.comp_apply, RingHom.comp_apply, frobenius_def] at h2

theorem cyclotomicWittTheta_root (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) :
    cyclotomicWittTheta k η hη (cyclotomicWittRoot p k) = η := cyclotomicWittLift_root _ _ _

theorem cyclotomicWittTheta_of (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (x : wittTiltIntegers p) :
    cyclotomicWittTheta k η hη (cyclotomicWittOf p k x) = fontaineThetaComplexPadic p x := cyclotomicWittLift_of _ _ _ x

theorem theta_teichmullerLift_eq_untilt (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (x : TiltIntegers p) :
    cyclotomicWittTheta k η hη (cyclotomicWittTeichmuller p k x) = untiltHom p x := by
  show cyclotomicWittTheta k η hη (cyclotomicWittOf p k (WittVector.teichmuller p x)) = untiltHom p x
  rw [cyclotomicWittTheta_of, untiltHom_apply]
  show ((WittVector.fontaineTheta (unitBallSubring ℂ_[p]) p (WittVector.teichmuller p x) :
    unitBallSubring ℂ_[p]) : ℂ_[p]) = _
  rw [WittVector.fontaineTheta_teichmuller]

theorem cyclotomicWittTheta_action (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (σ : padicInertiaSubgroup p)
    (a : cyclotomicWittRing p k) (hσ : σ • η = η) :
    cyclotomicWittTheta k η hη (cyclotomicWittAction p k σ a) = σ • cyclotomicWittTheta k η hη a := by
  have h : (cyclotomicWittTheta k η hη).comp (cyclotomicWittAction p k σ) =
      ((galoisRingEquivCp p σ : ℂ_[p] ≃+* ℂ_[p]) : ℂ_[p] →+* ℂ_[p]).comp (cyclotomicWittTheta k η hη) := by
    refine cyclotomicWitt_ringHom_ext (fun x => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, cyclotomicWittAction_of, cyclotomicWittTheta_of,
        RingEquiv.coe_toRingHom, galoisRingEquivCp_apply]
      exact AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂.thetaGaloisEquivariant_holds σ x
    · simp only [RingHom.coe_comp, Function.comp_apply, cyclotomicWittAction_root, cyclotomicWittTheta_root,
        RingEquiv.coe_toRingHom, galoisRingEquivCp_apply, hσ]
  have h2 := RingHom.congr_fun h a
  rwa [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom, galoisRingEquivCp_apply] at h2

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
