import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.ExponentialSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Collected

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

omit [IsUltrametricDist CC] [CharZero CC] in
theorem as_add (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (a b : Fin h → ℤ_[p]) :
    β (a + b) = β a + β b := by
  rw [hβ (a + b), hβ a, hβ b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp [add_mul]

omit [IsUltrametricDist CC] [CharZero CC] in
theorem as_smul (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    β (t • a) = io (GaussFieldAbelConverse.zc p t) * β a := by
  rw [hβ (t • a), hβ a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]

omit [IsUltrametricDist CC] [CharZero CC] in
theorem form_prime_pow_smul (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (k : ℕ) (a : Fin h → ℤ_[p]) :
    β ((p : ℤ_[p]) ^ k • a) = (p : CC) ^ k * β a := by
  rw [as_smul hβ]; simp

omit [IsUltrametricDist CC] [CharZero CC] in
theorem as_neg (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (a : Fin h → ℤ_[p]) :
    β (-a) = -β a := by
  simpa using as_smul hβ (-1) a

def as_sub (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (j : ℕ) :
    AddSubgroup (Fin h → ℤ_[p]) where
  carrier := {a | ∃ a', β a = (p : CC) ^ j * β a'}
  zero_mem' := ⟨0, by
    have : β 0 = 0 := by simpa using as_smul hβ 0 0
    simp [this]⟩
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', by rw [as_add hβ, as_add hβ, ha, hb, mul_add]⟩
  neg_mem' := by
    rintro a ⟨a', ha⟩
    exact ⟨-a', by rw [as_neg hβ, as_neg hβ, ha, mul_neg]⟩

omit [IsUltrametricDist CC] [CharZero CC] in
theorem as_open (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (j : ℕ) :
    IsOpen (as_sub hβ j : Set (Fin h → ℤ_[p])) := by
  have hp : (0 : ℝ) < p := zero_lt_one.trans c1_p_one
  refine AddSubgroup.isOpen_of_mem_nhds (g := 0) _
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (zpow_pos hp (-(j : ℤ)))) fun a ha => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (zpow_pos hp _).le] at ha
  have : ∀ l, ∃ c, a l = (p : ℤ_[p]) ^ j * c := fun l =>
    Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ j).1 (ha l))
  choose c hc using this
  refine ⟨c, ?_⟩
  rw [← form_prime_pow_smul hβ]
  congr 1
  funext l
  simp [hc l]

theorem as_cont (hio : ∀ x, ‖io x‖ = ‖x‖) (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) :
    Continuous β := by
  let φ : (Fin h → ℤ_[p]) →+ CC := AddMonoidHom.mk' β (as_add hβ)
  refine AddMonoidHomClass.continuous_of_bound φ (∑ i, ‖β (Pi.single i 1)‖) fun a => ?_
  rw [mul_comm]
  exact W71.Fn.fn_beta_le hio hβ a fun i => norm_le_pi_norm a i

theorem as_big (hio : ∀ x, ‖io x‖ = ‖x‖) (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (j : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a, ‖β a‖ < η → ∃ a', β a = (p : CC) ^ j * β a' := by
  have hc : IsCompact (as_sub hβ j : Set (Fin h → ℤ_[p]))ᶜ := (as_open hβ j).isClosed_compl.isCompact
  rcases (as_sub hβ j : Set (Fin h → ℤ_[p]))ᶜ.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun a _ => ?_⟩
    by_contra hn
    have : a ∈ (as_sub hβ j : Set (Fin h → ℤ_[p]))ᶜ := hn
    rw [he] at this
    exact this
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn hne (as_cont hio hβ).norm.continuousOn
  refine ⟨‖β x‖, norm_pos_iff.2 fun h0 => hx ⟨0, ?_⟩, fun a ha => ?_⟩
  · have : β 0 = 0 := by simpa using as_smul hβ 0 0
    simp [this, h0]
  · by_contra hn
    exact absurd (hm (show a ∈ (as_sub hβ j : Set (Fin h → ℤ_[p]))ᶜ from hn)) (not_le.2 ha)

omit [IsUltrametricDist CC] [CharZero CC] in
theorem as_reps (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) (j : ℕ) :
    ∃ (N : ℕ) (ξ : Fin N → Fin h → ℤ_[p]), ∀ a, ∃! i, ∃ a', β (a - ξ i) = (p : CC) ^ j * β a' := by
  have := AddSubgroup.quotient_finite_of_isOpen _ (as_open hβ j)
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Fin h → ℤ_[p]) ⧸ as_sub hβ j)
  refine ⟨N, fun i => (e.symm i).out, fun a => ?_⟩
  have key : ∀ i, (∃ a', β (a - (e.symm i).out) = (p : CC) ^ j * β a') ↔ i = e (QuotientAddGroup.mk a) := fun i => by
    change a - (e.symm i).out ∈ as_sub hβ j ↔ _
    rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq', ← e.symm_apply_eq, eq_comm]
  exact ⟨_, (key _).2 rfl, fun i hi => (key i).1 hi⟩

theorem exists_generic_radius_zpow [CompleteSpace CC] [IsAlgClosed CC] (hio : ∀ x, ‖io x‖ = ‖x‖) (h0 : β ≠ 0)
    (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) :
    ∃ s : ℝ, ∀ t : ℤ, Gen1 β ((p : ℝ) ^ t * s) := by
  have hL : Lin io (fun _ : Fin (0 + 1) => β) := ⟨hio, fun _ => ⟨h0, hβ⟩⟩
  have hp : (0 : ℝ) < p := zero_lt_one.trans c1_p_one
  have hnp := c1_norm_p hL
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨η, hη, hb⟩ := as_big hio hβ 1
  obtain ⟨s, hs, hs0, ⟨u, hu⟩, hg⟩ := c1_gen_big hL (expConvergenceRadius p / η)
  have up : ∀ (k : ℕ) a, (p : ℝ) ^ k * s * ‖β a‖ ≠ expConvergenceRadius p := fun k => by
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      intro a ha
      have h1 : s * ‖β a‖ < expConvergenceRadius p := by
        refine lt_of_le_of_ne ?_ (hg a)
        rw [← ha, mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ c1_p_one.le)
      have h2 : ‖β a‖ < η := by
        rw [div_le_iff₀ hη] at hs
        exact lt_of_mul_lt_mul_left (h1.trans_le hs) hs0.le
      obtain ⟨a', ha'⟩ := hb a h2
      refine ih a' (Eq.trans ?_ ha)
      rw [ha', norm_mul, pow_one, hnp]
      field_simp
      ring
  refine ⟨s, fun t => ⟨by positivity, ⟨(p : CC) ^ (-t) * u, ?_⟩, fun a => ?_⟩⟩
  · rw [norm_mul, norm_zpow, hnp, hu, inv_zpow', neg_neg]
  · obtain ⟨k, rfl | rfl⟩ := t.eq_nat_or_neg
    · simpa using up k a
    · refine fun e => hg ((p : ℤ_[p]) ^ k • a) (Eq.trans ?_ e)
      simp only [form_prime_pow_smul hβ, norm_mul, norm_pow, hnp, zpow_neg, zpow_natCast, inv_pow]
      ring

omit [IsUltrametricDist CC] [CharZero CC] in
theorem exists_fractionEquiv_twist {m : ℕ} (γ : CC →+* CC) (hγ : Function.Surjective γ) (u : Fin (m + 1) → CC) (hu : ∀ i, u i ≠ 0) :
    ∃ τ : LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC, ∀ f, τ (ik f) = ik (tw γ u f) := by
  have hI : ∀ I : Fin (m + 1) →₀ ℕ, ∏ i, u i ^ I i ≠ 0 := fun I =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hu i)
  have hb : Function.Bijective (seriesTwistRingHom γ u) := by
    refine ⟨fun f g e => MvPowerSeries.ext fun I => ?_, fun g => ?_⟩
    · have := congrArg (MvPowerSeries.coeff I) e
      rw [seriesTwistRingHom_apply, seriesTwistRingHom_apply, coeff_seriesTwist, coeff_seriesTwist] at this
      exact γ.injective (mul_left_cancel₀ (hI I) this)
    · choose γ' hγ' using hγ
      refine ⟨fun I => γ' ((∏ i, u i ^ I i)⁻¹ * MvPowerSeries.coeff I g), MvPowerSeries.ext fun I => ?_⟩
      change (∏ i, u i ^ I i) * γ (γ' ((∏ i, u i ^ I i)⁻¹ * MvPowerSeries.coeff I g)) = _
      rw [hγ', mul_inv_cancel_left₀ (hI I)]
  exact ⟨IsFractionRing.ringEquivOfRingEquiv (RingEquiv.ofBijective _ hb), fun f =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
