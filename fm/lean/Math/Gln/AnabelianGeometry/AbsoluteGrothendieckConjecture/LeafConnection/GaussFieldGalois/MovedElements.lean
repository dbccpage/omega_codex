import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AxLemma.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.RootOfUnityPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.OpenImages

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.TA AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.GaussFields.HyodoTheorem Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_sub₂ (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem gl_add_le {a b : ℂ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

def gl_near (x : ℂ_[p]) (r : ℝ) (hr : 0 ≤ r) : Subgroup (padicInertiaSubgroup p) where
  carrier := {q | ‖q • x - x‖ ≤ r}
  one_mem' := by
    show ‖(1 : padicInertiaSubgroup p) • x - x‖ ≤ r
    rw [inertia_one_smul, sub_self, norm_zero]; exact hr
  mul_mem' := by
    intro a b ha hb
    show ‖(a * b) • x - x‖ ≤ r
    have e : (a * b) • x - x = a • (b • x - x) + (a • x - x) := by rw [inertia_mul_smul₂, inertia_smul_sub₂]; ring
    rw [e]
    exact gl_add_le (by rw [norm_inertia_smul]; exact hb) ha
  inv_mem' := by
    intro a ha
    show ‖a⁻¹ • x - x‖ ≤ r
    rw [← norm_inertia_smul a, inertia_smul_sub₂, ← inertia_mul_smul₂, mul_inv_cancel, inertia_one_smul, norm_sub_rev]
    exact ha

theorem gl_move (U : Subgroup (padicInertiaSubgroup p)) [U.Normal] (n : padicInertiaSubgroup p) (hn : n ∈ cyclotomicCharKer p) (x : ℂ_[p])
    (hx : ∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • x = x) (q : padicInertiaSubgroup p)
    (hq : q ∈ (Subgroup.zpowers n ⊔ U) ⊓ cyclotomicCharKer p) : ‖q • x - x‖ ≤ ‖n • x - x‖ := by
  have h1 : q ∈ ((Subgroup.zpowers n ⊔ U : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hq.1
  rw [Subgroup.mul_normal] at h1
  obtain ⟨a, ha, u, hu, rfl⟩ := h1
  have ha0 : a ∈ cyclotomicCharKer p := (Subgroup.zpowers_le.2 hn) ha
  have hu0 : u ∈ cyclotomicCharKer p := (Subgroup.mul_mem_cancel_left _ ha0).1 hq.2
  have h2 : a ∈ gl_near x ‖n • x - x‖ (norm_nonneg _) := (Subgroup.zpowers_le.2 (le_refl ‖n • x - x‖)) ha
  show ‖(a * u) • x - x‖ ≤ _
  rw [inertia_mul_smul₂, hx u ⟨hu, hu0⟩]
  exact h2

theorem gl_moved (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p))) (n : padicInertiaSubgroup p) (hn : n ∉ U) :
    ∃ y : ℂ_[p], (∀ σ ∈ U, σ • y = y) ∧ n • y ≠ y := by
  have hc : IsClosed ((U.map (padicInertiaSubgroup p).subtype : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact ((U.isClosed_of_isOpen hU).isCompact.image continuous_subtype_val).isClosed
  have hg : (IntermediateField.fixedField (U.map (padicInertiaSubgroup p).subtype)).fixingSubgroup =
      U.map (padicInertiaSubgroup p).subtype :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨_, hc⟩ : ClosedSubgroup (padicAbsGaloisGroup p))
  by_contra h
  push Not at h
  have h1 : (n : padicAbsGaloisGroup p) ∈ U.map (padicInertiaSubgroup p).subtype := by
    rw [← hg]
    rintro ⟨a, ha⟩
    have h2 := h (a : ℂ_[p]) fun σ hσ => by
      show (σ : padicAbsGaloisGroup p) • (a : ℂ_[p]) = a
      rw [padicAbsGalois_smul_coe]
      exact congrArg _ (ha ⟨σ, σ, hσ, rfl⟩)
    have h3 : (n : padicAbsGaloisGroup p) • (a : ℂ_[p]) = a := h2
    rw [padicAbsGalois_smul_coe] at h3
    exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective h3
  obtain ⟨u, hu, e⟩ := h1
  exact hn ((Subtype.ext e : u = n) ▸ hu)

theorem gl_lam (η : ℝ) (hη : 0 < η) : ∃ l : ℂ_[p], (∀ σ ∈ cyclotomicCharKer p, σ • l = l) ∧ 0 < ‖l‖ ∧ ‖l‖ < 1 ∧
    ‖l‖⁻¹ ≤ (p : ℝ) ^ η := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / η) hp1
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (k + 1))
  have h := AbsoluteGrothendieck.AbelRelationTateTwists.U.norm_primitiveRoot_sub_one_pow_eq_inv hζ
  have hN : p ^ k * (p - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by have := hp.one_lt; omega)
  have h0 : 0 < ‖ζ - 1‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
    rw [← e, zero_pow hN] at h
    exact (inv_pos.2 (by linarith : (0 : ℝ) < p)).ne h
  refine ⟨ζ - 1, fun σ hσ => ?_, h0, ?_, ?_⟩
  · have : Fact (1 < p ^ (k + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt⟩
    rw [inertia_smul_sub₂, inertiaCyclotomicChar_cyc (k + 1) ζ hζ.pow_eq_one, MonoidHom.mem_ker.1 hσ, Units.val_one, map_one,
      ZMod.val_one, pow_one]
    congr 1
    exact map_one (galoisExtendCompletion (σ : padicAbsGaloisGroup p))
  · rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) hN, h]
    exact inv_lt_one_of_one_lt₀ hp1
  · rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hN, inv_pow, h, inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    conv_lhs => rw [← Real.rpow_one (p : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    have h1 : ((p ^ k : ℕ) : ℝ) ≤ ((p ^ k * (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (by have := hp.one_lt; omega)
    rw [div_lt_iff₀ hη] at hk
    push_cast at h1 ⊢
    nlinarith

theorem exists_fixed_moved_by_cyclotomicCharKer (hp3 : 3 ≤ p) (U : Subgroup (padicInertiaSubgroup p)) [hN : U.Normal] (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (η : ℝ) (hη : 0 < η) (n : padicInertiaSubgroup p) (hn0 : n ∈ cyclotomicCharKer p) (hn : n ∉ U) :
    ∃ x : ℂ_[p], (∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • x = x) ∧ ‖x‖ ≤ (p : ℝ) ^ η ∧ 1 ≤ ‖n • x - x‖ := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨α, hα, hαn, Q, hQ, hQu, hQs⟩ := AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3 (min η (1 / 2))
    (lt_min hη one_half_pos) U (Subgroup.zpowers n ⊔ U) hU le_sup_right
    (fun g _ h hh => hN.conj_mem h hh g)
  have hsum : ∀ x : ℂ_[p], (∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • x = x) →
      ‖∑ q ∈ Q, q • x - (Q.card : ℂ_[p]) * x‖ ≤ ‖n • x - x‖ := by
    intro x hx
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun q hq => gl_move U n hn0 x hx q (hQ q hq)
  by_cases hd : p ∣ Q.card
  · refine ⟨α, hα, hαn.trans (Real.rpow_le_rpow_of_exponent_le hp1.le (min_le_left _ _)), ?_⟩
    by_contra hlt
    have h1 := (hsum α hα).trans_lt (not_le.1 hlt)
    rw [hQs] at h1
    obtain ⟨k, hk⟩ := hd
    have h2 : ‖(Q.card : ℂ_[p]) * α‖ < 1 := by
      rw [hk, Nat.cast_mul, norm_mul, norm_mul, (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).norm_p]
      have h3 : ‖α‖ < p := hαn.trans_lt (by
        conv_rhs => rw [← Real.rpow_one (p : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt hp1 ((min_le_right _ _).trans_lt (by norm_num)))
      have h4 : ‖(k : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
      rw [mul_assoc, inv_mul_lt_iff₀ (by linarith), mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt h3
    have h5 := IsUltrametricDist.norm_add_le_max (1 - (Q.card : ℂ_[p]) * α) ((Q.card : ℂ_[p]) * α)
    rw [sub_add_cancel, norm_one] at h5
    exact absurd (h5.trans_lt (max_lt h1 h2)) (lt_irrefl _)
  · obtain ⟨y, hy, hny⟩ := gl_moved U hU n hn
    have hz : ∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • (n • y - y) = n • y - y := by
      intro σ hσ
      have e : σ * n = n * (n⁻¹ * σ * n⁻¹⁻¹) := by group
      rw [inertia_smul_sub₂, ← inertia_mul_smul₂, e, inertia_mul_smul₂, hy _ (hN.conj_mem σ hσ.1 n⁻¹), hy σ hσ.1]
    have hn2 : n ∈ (Subgroup.zpowers n ⊔ U) ⊓ cyclotomicCharKer p :=
      ⟨Subgroup.mem_sup_left (Subgroup.mem_zpowers n), hn0⟩
    choose f hf using fun q : Q => (hQu (q * n) (Subgroup.mul_mem _ (hQ q q.2) hn2)).exists
    have hinj : Function.Injective fun q : Q => (⟨f q, (hf q).1⟩ : Q) := by
      intro a b hab
      have e : f a = f b := congrArg Subtype.val hab
      have h1 := U.mul_mem (U.inv_mem (hf a).2) (hf b).2
      rw [e] at h1
      have h2 := hN.conj_mem _ h1 n
      have h3 : (a : padicInertiaSubgroup p)⁻¹ * b ∈ U := by
        convert h2 using 1
        group
      exact Subtype.ext ((hQu b (hQ b b.2)).unique ⟨a.2, h3⟩ ⟨b.2, by simp⟩)
    have h0 : ∑ q ∈ Q, q • (n • y - y) = 0 := by
      simp_rw [inertia_smul_sub₂]
      rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_coe_sort, ← Finset.sum_coe_sort Q,
        ← (Finite.injective_iff_bijective.1 hinj).sum_comp fun q : Q => (q : padicInertiaSubgroup p) • y]
      refine Finset.sum_congr rfl fun q _ => ?_
      have e : (q : padicInertiaSubgroup p) * n = f q * ((f q)⁻¹ * (q * n)) := by group
      have e2 := hy _ (hf q).2
      show (q : padicInertiaSubgroup p) • n • y = f q • y
      rw [← e2, ← inertia_mul_smul₂ (f q), ← e, e2, inertia_mul_smul₂]
    have hm1 : ‖(Q.card : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hd
    have h1 := hsum _ hz
    rw [h0, zero_sub, norm_neg, norm_mul, hm1, one_mul] at h1
    set z := n • y - y
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (sub_ne_zero.2 hny)
    obtain ⟨l, hl, hl0, hl1, hl2⟩ := gl_lam (p := p) η hη
    obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow hz0 ((one_lt_inv₀ hl0).2 hl1)
    have hlj : ∀ σ ∈ cyclotomicCharKer p, σ • l ^ j = l ^ j := fun σ hσ =>
      (map_zpow₀ (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) l j).trans (congrArg (· ^ j) (hl σ hσ))
    have hj0 : 0 < ‖l‖ ^ j := zpow_pos hl0 j
    rw [inv_zpow, inv_le_iff_one_le_mul₀ hj0] at hj1
    rw [zpow_add_one₀ (inv_pos.2 hl0).ne', inv_zpow, lt_inv_mul_iff₀ hj0] at hj2
    refine ⟨z * l ^ j, fun σ hσ => by rw [inertia_smul_mul₂, hz σ hσ, hlj σ hσ.2], ?_, ?_⟩
    · rw [norm_mul, norm_zpow, mul_comm]
      exact hj2.le.trans hl2
    · rw [inertia_smul_mul₂, hlj n hn0, ← sub_mul, norm_mul, norm_zpow]
      exact hj1.trans (mul_le_mul_of_nonneg_right h1 hj0.le)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
