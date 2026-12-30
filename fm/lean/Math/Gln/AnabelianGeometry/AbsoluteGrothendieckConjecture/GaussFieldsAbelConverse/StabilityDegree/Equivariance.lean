import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.DescentLemmas

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem eta_geometricComponent_equivariant (hEta : EtaFormProperties) (hN : NaturalityStatement) (hR : RestrictionStatement) {S : gaussFieldSetting p CC}
    (A : GaussFieldArithmeticForm S) {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res) {ε : ℕ → CC}
    {D : Fin S.g → CC → CC} {h : ℕ} {ρ : Rep A.U h} {P : isometricAutFixing A.H → Fin h → ℤ_[p]}
    (hε : isCompatibleRootsOfUnity p ε) (hD : isLogDerivations S D) (hP : Coc A res ρ P)
    (σ : isometricAutFixing A.H) (i : Fin h) (k : Fin S.g) :
    ∑ i', S.zp (ρ (res σ) (Pi.single i' 1) i) * σ.1 (eta S ε D (geometricComponent A P i') k) =
      S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * eta S ε D (geometricComponent A P i) k := by
  obtain ⟨r, κ, hK⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.exists_isKummerData_of_compatibleRoots S hε
  have hE := hEta p CC S ε r κ D hK hD
  have hRA := (hR p CC S A).2.2.2.2 res hres
  have hstab := hRA.1
  have hk := hRA.2.1
  have hHom := fun i => hom_geometricComponent hR A hres hP i
  let φ : CC →+* CC := (σ⁻¹).1.toRingHom
  have hφn : ∀ a, ‖φ a‖ = ‖a‖ := fun a => (σ⁻¹).2.1 a
  have hφC : ∀ c ∈ S.C', φ c ∈ S.C' := by
    intro c hc
    obtain ⟨z, rfl⟩ := (A.memIffMemRangeEmbedding c).mp hc
    show (σ⁻¹).1 (A.io z) ∈ S.C'
    rw [hres σ⁻¹]; exact (A.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hφF : ∀ a ∈ S.FF, φ a ∈ S.FF := fun a ha => hstab σ⁻¹ a ha
  have hss : ∀ a, σ.1 ((σ⁻¹).1 a) = a := fun a =>
    congrArg (fun g : isometricAutFixing A.H => g.1 a) (mul_inv_cancel σ)
  have hss' : ∀ a, (σ⁻¹).1 (σ.1 a) = a := fun a =>
    congrArg (fun g : isometricAutFixing A.H => g.1 a) (inv_mul_cancel σ)
  have hmem : ∀ t : isometricAutFixing S.FF, σ.1 * t.1 * (σ⁻¹).1 ∈ isometricAutFixing S.FF := by
    intro t
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show ‖σ.1 (t.1 ((σ⁻¹).1 a))‖ = ‖a‖
      rw [σ.2.1, t.2.1, (σ⁻¹).2.1]
    · show σ.1 (t.1 ((σ⁻¹).1 a)) = a
      rw [t.2.2 _ (hstab σ⁻¹ a ha)]
      exact hss a
  let π : isometricAutFixing S.FF → isometricAutFixing S.FF := fun t => ⟨σ.1 * t.1 * (σ⁻¹).1, hmem t⟩
  have hπ : ∀ t a, φ ((π t).1 a) = t.1 (φ a) := by
    intro t a
    show (σ⁻¹).1 (σ.1 (t.1 ((σ⁻¹).1 a))) = t.1 ((σ⁻¹).1 a)
    exact hss' _
  obtain ⟨-, hNat⟩ := hN p CC CC S S φ hφn hφC hφF
  have hNi := hNat π hπ ε D D (geometricComponent A P i) hε hD hD (hHom i)
  have hRHS : ∑ j, φ (eta S ε D (geometricComponent A P i) j) * (D k (φ (S.y j)) / φ (S.y j)) =
      φ (eta S ε D (geometricComponent A P i) k) := by
    have hy : ∀ j, φ (S.y j) = S.y j := fun j => (σ⁻¹).2.2 _ (y_mem_H A j)
    simp only [hy, (hD k).2.2.2.2.1]
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, div_self (gaussField_variable_ne_zero S k), mul_one]
    · intro j _ hj; rw [if_neg (Ne.symm hj), zero_div, mul_zero]
    · simp
  have hε' : (fun n => φ (ε n)) = fun n => ε n ^ (PadicInt.toZModPow n
      ((inertiaCyclotomicChar p (res σ⁻¹ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p])).val :=
    funext fun n => sig_eps A hres hε σ⁻¹ n
  have h1 := hNi.2 k
  rw [hε', hE.2.2.2 _ _ hNi.1 k, hRHS] at h1
  have hQ : (fun t => geometricComponent A P i (π t)) =
      fun t => ∑ i', ρ (res σ) (Pi.single i' 1) i * geometricComponent A P i' t := by
    funext t
    show P (inc A (π t)) i = _
    have e : inc A (π t) = σ * inc A t * σ⁻¹ := Subtype.ext rfl
    rw [e, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.re_conj hP hk σ (inc A t) t.2.2, linearEquiv_apply_eq_sum_single₂]
    exact Finset.sum_congr rfl fun i' _ => mul_comm _ _
  obtain ⟨-, hsum⟩ := eta_sum_mul hEta S ε r κ D hK hD Finset.univ
    (fun i' => ρ (res σ) (Pi.single i' 1) i) (fun i' => geometricComponent A P i') hHom
  rw [hQ, hsum k] at h1
  have h2 := congrArg (fun z => σ.1 z) h1
  simp only [map_mul, map_sum, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.apply_zp_of_isRes hR A hres σ] at h2
  rw [show σ.1 (φ (eta S ε D (geometricComponent A P i) k)) = eta S ε D (geometricComponent A P i) k from hss _] at h2
  have e : (inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p)) * (inertiaCyclotomicChar p (res σ⁻¹ : padicInertiaSubgroup p)) = 1 := by
    rw [← map_mul, ← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one, Subgroup.coe_one,
      map_one]
  have hunit : S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) *
      S.zp ((inertiaCyclotomicChar p (res σ⁻¹ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← map_mul, ← Units.val_mul, e, Units.val_one, map_one]
  rw [← h2, ← mul_assoc, hunit, one_mul]

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
