import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.KernelGenerator

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.MultivariableSenOperator.Inst WittVector

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂

variable (p : ℕ) [hp : Fact p.Prime]

theorem norm_pPowerRootOfP_zero_le_one : ‖pPowerRootOfP p 0‖ ≤ 1 := (padicComplex_norm_prime_lt_one₄ p).le

def pFlatElement : TiltIntegers p := preTiltOfRootSystem (pPowerRootOfP p) (norm_pPowerRootOfP_zero_le_one p) pPowerRootOfP_succ

def thetaKernelGenerator : WittVector p (TiltIntegers p) := teichmuller p (pFlatElement p) - (p : WittVector p (TiltIntegers p))

variable {p}

theorem norm_compatRootOfUnity_pow_appr_le_one (z : ℤ_[p]) : ‖(fun n => compatRootOfUnity p n ^ z.appr n) 0‖ ≤ 1 := by
  show ‖compatRootOfUnity p 0 ^ z.appr 0‖ ≤ 1
  rw [show compatRootOfUnity p 0 = 1 from rfl, one_pow, norm_one]

theorem appr_succ (z : ℤ_[p]) (n : ℕ) : ((z.appr (n + 1) : ℕ) : ZMod (p ^ n)) = z.appr n := by
  have h := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n)) z
  rw [RingHom.comp_apply, toZModPow_appr, toZModPow_appr, map_natCast] at h
  exact h

theorem compatRootOfUnity_pow_appr_succ_pow (z : ℤ_[p]) (n : ℕ) :
    (fun n => compatRootOfUnity p n ^ z.appr n) (n + 1) ^ p = (fun n => compatRootOfUnity p n ^ z.appr n) n := by
  show (compatRootOfUnity p (n + 1) ^ z.appr (n + 1)) ^ p = compatRootOfUnity p n ^ z.appr n
  rw [← pow_mul, mul_comm, pow_mul, compatRootOfUnity_succ]
  exact compatRootOfUnity_pow_eq n _ _ (appr_succ z n)

def rootOfUnityTiltPow (z : ℤ_[p]) : TiltIntegers p :=
  preTiltOfRootSystem (fun n => compatRootOfUnity p n ^ z.appr n) (norm_compatRootOfUnity_pow_appr_le_one z) (compatRootOfUnity_pow_appr_succ_pow z)

open Classical in
def teichmullerSubOneQuotient (η : TiltIntegers p) : WittVector p (TiltIntegers p) :=
  if h : ∃ q, teichmuller p η - 1 = thetaKernelGenerator p * q then Classical.choose h else 0

def thetaTiltLog (η : TiltIntegers p) : ℂ_[p] :=
  ((fontaineTheta (unitBallSubring ℂ_[p]) p (teichmullerSubOneQuotient η) : unitBallSubring ℂ_[p]) : ℂ_[p])

variable (p)

def thetaTiltLogEpsilon : ℂ_[p] := thetaTiltLog (rootOfUnityTiltPow (1 : ℤ_[p]))

def kerThetaEqSpanXi : Prop :=
  RingHom.ker (fontaineTheta (unitBallSubring ℂ_[p]) p) = Ideal.span {thetaKernelGenerator p}

def tiltPowAdditiveUntiltOne : Prop :=
  (∀ z w : ℤ_[p], rootOfUnityTiltPow (z + w) = rootOfUnityTiltPow z * rootOfUnityTiltPow w) ∧
    ∀ z : ℤ_[p], (rootOfUnityTiltPow z).untilt = 1

def thetaTiltLogAdditive : Prop :=
  ∀ η η' : TiltIntegers p, η.untilt = 1 → η'.untilt = 1 → thetaTiltLog (η * η') = thetaTiltLog η + thetaTiltLog η'

def thetaTiltLogOfTiltPow : Prop :=
  ∀ z : ℤ_[p], thetaTiltLog (rootOfUnityTiltPow z) = (rankOneBaseCp p).ι z * thetaTiltLogEpsilon p

def galoisActionOnPFlat : Prop :=
  ∀ σ : padicInertiaSubgroup p, σ • pFlatElement p = rootOfUnityTiltPow (kummerCocycleOfP p σ) * pFlatElement p ∧
    σ • rootOfUnityTiltPow (1 : ℤ_[p]) = rootOfUnityTiltPow (inertiaCyclotomicCharVal p σ)

def thetaGaloisEquivariant : Prop :=
  ∀ (σ : padicInertiaSubgroup p) (x : WittVector p (TiltIntegers p)),
    ((fontaineTheta (unitBallSubring ℂ_[p]) p (WittVector.map (galoisHomTiltIntegers p σ) x) : unitBallSubring ℂ_[p]) : ℂ_[p]) =
      σ • ((fontaineTheta (unitBallSubring ℂ_[p]) p x : unitBallSubring ℂ_[p]) : ℂ_[p])

def thetaTiltLogGaloisRelation : Prop :=
  ∀ σ : padicInertiaSubgroup p, (1 + (p : ℂ_[p]) * (rankOneBaseCp p).ι (kummerCocycleOfP p σ) * thetaTiltLogEpsilon p) * σ • thetaTiltLogEpsilon p =
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * thetaTiltLogEpsilon p

def normThetaTiltLogEpsilon : Prop :=
  ‖thetaTiltLogEpsilon p‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))

def invSolvesKummerCoboundary : Prop :=
  ∀ σ : padicInertiaSubgroup p, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • ((p : ℂ_[p]) * thetaTiltLogEpsilon p)⁻¹ -
    ((p : ℂ_[p]) * thetaTiltLogEpsilon p)⁻¹ = (rankOneBaseCp p).ι (kummerCocycleOfP p σ)

def kummerCoboundarySolutionUnique : Prop :=
  ∀ δ δ' : ℂ_[p], (∀ σ : padicInertiaSubgroup p, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ - δ = (rankOneBaseCp p).ι (kummerCocycleOfP p σ)) →
    (∀ σ : padicInertiaSubgroup p, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ' - δ' = (rankOneBaseCp p).ι (kummerCocycleOfP p σ)) → δ = δ'

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂
