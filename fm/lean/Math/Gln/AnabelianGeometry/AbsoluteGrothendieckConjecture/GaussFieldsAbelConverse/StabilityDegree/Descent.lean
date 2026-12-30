import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.Equivariance

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem weightedEtaCoeff_weight_relation (hEta : EtaFormProperties) (hN : NaturalityStatement) (hR : RestrictionStatement) {S : gaussFieldSetting p CC}
    (A : GaussFieldArithmeticForm S) {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res) {ε : ℕ → CC}
    {D : Fin S.g → CC → CC} {h : ℕ} {ρ : Rep A.U h} {P : isometricAutFixing A.H → Fin h → ℤ_[p]}
    (hε : isCompatibleRootsOfUnity p ε) (hD : isLogDerivations S D) (hP : Coc A res ρ P)
    (m : ℤ) (w : Fin h → ℂ_[p]) (hw : LinearFormHasWeight ρ m w) (σ : isometricAutFixing A.H) (k : Fin S.g) :
    S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]) * σ.1 (weightedEtaCoeff A ε D P w k) =
      S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * weightedEtaCoeff A ε D P w k := by
  classical
  have hzc := (hR p CC S A).2.1
  have heq := fun i => eta_geometricComponent_equivariant hEta hN hR A hres hε hD hP σ i k
  have hWi : ∀ i', ∑ i, S.zp (ρ (res σ) (Pi.single i' 1) i) * A.io (w i) =
      S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]) *
        A.io ((res σ : padicInertiaSubgroup p) • w i') := by
    intro i'
    have h1 := congrArg A.io (hw (res σ) (Pi.single i' 1))
    have hs : ∑ i, zc p ((Pi.single i' (1 : ℤ_[p]) : Fin h → ℤ_[p]) i) * w i = w i' := by
      simp [Pi.single_apply]
    rw [hs, map_sum, map_mul] at h1
    simp only [map_mul, ← hzc] at h1
    exact h1
  unfold weightedEtaCoeff
  rw [Finset.mul_sum]
  have e1 : ∑ i, S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) *
      (A.io (w i) * eta S ε D (geometricComponent A P i) k) =
      ∑ i, A.io (w i) * ∑ i', S.zp (ρ (res σ) (Pi.single i' 1) i) *
        σ.1 (eta S ε D (geometricComponent A P i') k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heq i]; ring
  rw [e1]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have e2 : ∑ i, A.io (w i) * (S.zp (ρ (res σ) (Pi.single i' 1) i) *
      σ.1 (eta S ε D (geometricComponent A P i') k)) =
      (∑ i, S.zp (ρ (res σ) (Pi.single i' 1) i) * A.io (w i)) *
        σ.1 (eta S ε D (geometricComponent A P i') k) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, hWi i', map_mul, hres σ]
  ring

theorem descentTheorem_of_etaFormProperties (hEta : EtaFormProperties) (hN : NaturalityStatement) (hR : RestrictionStatement) (hA : AxFixedFieldsTwistedInvariants) :
    DescentTheorem := by
  intro p _ CC _ _ _ _ _ S A res ε D h ρ P hp3 hres hε hD hP
  have hAx := hA p CC S A res hp3 hres
  refine ⟨fun i => hom_geometricComponent hR A hres hP i,
    fun σ i k => eta_geometricComponent_equivariant hEta hN hR A hres hε hD hP σ i k, fun w hw k => ?_,
    fun m w hm hw k => ?_⟩
  · apply hAx.2.1
    intro σ
    have h1 := weightedEtaCoeff_weight_relation hEta hN hR A hres hε hD hP 1 w hw σ k
    rw [zpow_one] at h1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (zp_unit_mul_zp_inv S _)) h1
  · apply (hAx.2.2 ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ)).1 (m - 1) _
      (sub_ne_zero.mpr hm)
    intro σ _
    have h1 := weightedEtaCoeff_weight_relation hEta hN hR A hres hε hD hP m w hw σ k
    have hu := zp_unit_mul_zp_inv S (inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p))
    rw [zpow_sub_one, Units.val_mul, map_mul]
    linear_combination (S.zp (((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * h1 +
      weightedEtaCoeff A ε D P w k * hu

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
