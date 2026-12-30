import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.ClassicalResults.PS
open C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (U : Unif p K)

theorem sum_self {M : Type} [AddCommGroup M] {s : Finset M} {L : M → M} (inj : Function.Injective L) (h : ∀ x ∈ s, L x ∈ s) :
    ∑ x ∈ s, L x = ∑ x ∈ s, x :=
  Finset.sum_nbij L h inj.injOn (Finset.surjOn_of_injOn_of_card_le L h inj.injOn le_rfl) fun _ _ => rfl

def ball (b : K) (j : ℤ) (x : K) : ℂ_[p] := if ‖x - b‖ ≤ ‖U.π‖ ^ j then ((p : ℂ_[p]) ^ U.f) ^ j else 0

theorem Q_ne : (p : ℂ_[p]) ^ U.f ≠ 0 := by simp [hp.out.ne_zero]

theorem haar_one (b : K) (j : ℤ) : haar p K (ball U b j) = 1 := by
  rw [show ball U b j = ((p : ℂ_[p]) ^ U.f) ^ j • Set.indicator {a | ‖a - b‖ ≤ ‖U.π‖ ^ j} 1 by funext x; simp [ball, Set.indicator_apply],
    map_smul, haar_ball, smul_eq_mul, ← zpow_add₀ (Q_ne U)]
  simp

variable {W : Submodule ℂ_[p] (K → ℂ_[p])} (aff : ∀ F ∈ W, ∀ c ≠ 0, ∀ b, (fun x => F (c * x + b)) ∈ W)
  (ne : ∃ F ∈ W, IsSchwartz F ∧ F 0 ≠ 0)
include aff ne

theorem sibling_mem {d : K} (hd : ‖d‖ ≤ 1) : (fun x => (if ‖x - d‖ < 1 then 1 else 0) - if ‖x‖ < 1 then 1 else 0) ∈ W := by
  have := LF.ultra p K; have := LF.proper p K
  obtain ⟨G, hG, lc, rad, ex⟩ : ∃ G ∈ W, IsLocallyConstant G ∧ (∀ u x, ‖u‖ = 1 → G (u * x) = G x) ∧ ∃ x, G x ≠ G 0 := by
    obtain ⟨F, hF, S, h0⟩ := ne
    obtain ⟨R, hR⟩ := S.compact.isBounded.exists_norm_le
    have far x (h : R < ‖x‖) : F x = 0 := image_eq_zero_of_notMem_tsupport fun c => (hR x c).not_gt h
    have lc : IsLocallyConstant fun (u : Metric.sphere (0 : K) 1) x => F (u * x) := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
      filter_upwards [(isCompact_closedBall (0 : K) R).eventually_forall_of_forall_eventually (x₀ := u)
        (P := fun u' x => F (u' * x) = F (u * x)) fun x _ => by
          filter_upwards [(S.smooth.comp_continuous (f := fun z : Metric.sphere (0 : K) 1 × K => z.1 * z.2) (by fun_prop)).eventually_eq (u, x),
            (S.smooth.comp_continuous (f := fun z : Metric.sphere (0 : K) 1 × K => u * z.2) (by fun_prop)).eventually_eq (u, x)] with z a b
          exact a.trans b.symm] with u' h
      funext x
      rcases le_or_gt ‖x‖ R with c | c
      · exact h x (by simpa)
      · rw [far _ (by simpa), far _ (by simpa)]
    obtain ⟨s, hs⟩ := lc.range_finite.exists_finset
    obtain ⟨q, hq⟩ := NormedField.exists_lt_norm ℚ_[p] R
    refine ⟨∑ f ∈ s, f, W.sum_mem fun f hf => ?_, Finset.sum_induction _ _ (fun _ _ a b => a.add b) .zero fun f hf => ?_, fun u x hu => ?_,
      algebraMap _ _ q, ?_⟩
    · obtain ⟨u, rfl⟩ := (hs f).1 hf
      simpa using aff F hF u (ne_zero_of_mem_unit_sphere u) 0
    · obtain ⟨u, rfl⟩ := (hs f).1 hf
      exact S.smooth.comp_continuous (by fun_prop)
    · refine .trans (by simp) (congrFun (sum_self (mul_left_surjective₀ (a := u) (by rintro rfl; simp at hu)).injective_comp_right fun f hf => ?_) x)
      obtain ⟨u', rfl⟩ := (hs f).1 hf
      exact (hs _).2 ⟨⟨u' * u, by simp [hu]⟩, by simp [Function.comp_def, mul_assoc]⟩
    · rw [Finset.sum_apply, Finset.sum_eq_zero, Finset.sum_apply, Finset.sum_eq_card_nsmul (b := F 0)]
      · simp [h0, Finset.ne_empty_of_mem ((hs _).2 ⟨1, rfl⟩)]
      all_goals intro f hf; obtain ⟨u, rfl⟩ := (hs f).1 hf
      · simp
      · exact far _ (by simpa)
  obtain ⟨a, ha, mn⟩ : ∃ a, G a ≠ G 0 ∧ ∀ x, ‖x‖ < ‖a‖ → G x = G 0 := by
    obtain ⟨a, ha, e⟩ := (lc.isOpen_fiber (G 0)).isClosed_compl.exists_infDist_eq_dist ex 0
    exact ⟨a, ha, fun x hx => not_not.1 (Metric.notMem_of_dist_lt_infDist (y := x) (lt_of_lt_of_eq (by simpa) e.symm))⟩
  have a0 : a ≠ 0 := ne_of_apply_ne G ha
  have val x (h : ‖x‖ ≤ 1) : G (a * x) = G a + (G 0 - G a) * if ‖x‖ < 1 then 1 else 0 := by
    split_ifs with c
    · rw [mn _ (by simpa [a0])]; ring
    · rw [mul_comm, rad _ _ (h.eq_of_not_lt c)]; ring
  refine (W.smul_mem_iff (sub_ne_zero.2 ha.symm)).1 ?_
  convert sub_mem (aff G hG a a0 (-(a * d))) (aff G hG a a0 0) using 1
  funext x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← sub_eq_add_neg, ← mul_sub, add_zero]
  rcases le_or_gt ‖x‖ 1 with c | c
  · rw [val x c, val _ ((LF.norm_sub_le_max x 0 d).trans (by simp [c, hd]))]; ring
  · have e : ‖x - d‖ = ‖x‖ := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; linarith), norm_neg, max_eq_left (by linarith)]
    have x0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [e, ← rad ((x - d) / x) (a * x) (by simp [e, x0]), show (x - d) / x * (a * x) = a * (x - d) by field_simp]
    simp

variable (null : ∀ F ∈ W, haar p K F = 0)
include null

theorem ball_eq (b : K) (j : ℤ) : W.mkQ (ball U b j) = W.mkQ (ball U 0 0) := by
  have := LF.ultra p K
  have pos := norm_pos_iff.2 U.ne
  have key : (fun x => (if ‖x‖ ≤ 1 then 1 else 0) - (p : ℂ_[p]) ^ U.f * if ‖x‖ ≤ ‖U.π‖ then 1 else 0) ∈ W := by
    have := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (U.card_digits.trans_ne (pow_ne_zero _ hp.out.ne_zero)))
    convert W.sum_mem fun (d : {t : K // t ^ p ^ U.f = t}) (_ : d ∈ Finset.univ) => sibling_mem aff ne (LF.norm_digit U d.2) using 1
    funext x
    rw [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, U.card_digits]
    refine congrArg₂ _ ?_ (by simp [show ‖x‖ < 1 ↔ ‖x‖ ≤ ‖U.π‖ from ⟨U.max x, (·.trans_lt U.lt)⟩])
    split_ifs with c
    · obtain ⟨t, ht, un⟩ := U.existsUnique_digit c
      rw [Fintype.sum_eq_single ⟨t, ht.1⟩, if_pos ht.2]
      exact fun d n => if_neg fun h => n (Subtype.ext (un d ⟨d.2, h⟩))
    · exact (Finset.sum_eq_zero fun d _ => if_neg fun h => c (LF.norm_le_of_near (LF.norm_digit U d.2) (by rwa [norm_sub_rev]))).symm
  have per b : Function.Periodic (fun j => W.mkQ (ball U b j)) 1 := fun j => by
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    convert W.smul_mem (((p : ℂ_[p]) ^ U.f) ^ j) (aff _ key (U.π ^ j)⁻¹ (inv_ne_zero (zpow_ne_zero _ U.ne)) (-((U.π ^ j)⁻¹ * b))) using 1
    funext x
    simp only [← sub_eq_add_neg, ← mul_sub, norm_mul, norm_inv, norm_zpow, inv_mul_le_iff₀ (zpow_pos pos j)]
    simp [ball, zpow_add_one₀ pos.ne', zpow_add_one₀ (Q_ne U), mul_sub]
  have e b j : W.mkQ (ball U b j) = W.mkQ (ball U b 0) := by simpa using (per b).int_mul_eq j
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_inv₀ pos).2 U.lt)
  rw [e b j, ← e b (-n), ← e 0 (-n)]
  refine congrArg _ (funext fun x => if_congr ?_ rfl rfl)
  simpa [sub_eq_add_neg] using (LF.B (U.π ^ (-n : ℤ))).add_mem_cancel_right (x := -b) (y := x) (by simpa using hn.le)

theorem special {μ : Kˣ → ℂ_[p]} (lc : IsLocallyConstant μ)
    (inv : ∀ F ∈ W, F 0 = 0 → ∃ G ∈ W, G 0 = 0 ∧ ∀ x : Kˣ, G x = μ x * F (-(x : K)⁻¹)) {a : Kˣ} {m : ℤ} (ha : ‖(a : K)‖ = ‖U.π‖ ^ m) :
    μ a * (((p : ℂ_[p]) ^ U.f) ^ (-m)) ^ 2 = μ 1 := by
  have := LF.ultra p K
  have pos := norm_pos_iff.2 U.ne
  have key (a : Kˣ) (m : ℤ) (ha : ‖(a : K)‖ = ‖U.π‖ ^ m) : ∃ F G, W.mkQ F = W.mkQ (ball U 0 0) ∧ F 0 = 0 ∧ G 0 = 0 ∧
      haar p K G = μ a * (((p : ℂ_[p]) ^ U.f) ^ (-m)) ^ 2 ∧ ∀ x : Kˣ, G x = μ x * F (-(x : K)⁻¹) := by
    have ev := lc.eventually_eq a
    rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at ev
    have a0 := norm_pos_iff.2 a.ne_zero
    obtain ⟨n, h1, h2⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one pos.le U.lt).eventually
      ((eventually_lt_nhds a0).and (eventually_closedBall_subset ev))).exists
    have r : ‖U.π‖ ^ (n - m - m) = ‖U.π‖ ^ n / ‖(a : K)‖ / ‖(a : K)‖ := by simp [zpow_sub₀ pos.ne', ha]
    refine ⟨ball U (-(a : K)⁻¹) (n - m - m), (μ a * (((p : ℂ_[p]) ^ U.f) ^ (-m)) ^ 2) • ball U a n, ball_eq U aff ne null _ _,
      if_neg ?_, by simp [ball, h1.not_ge], by rw [map_smul, haar_one]; simp, fun x => ?_⟩
    · rw [r, le_div_iff₀ a0, le_div_iff₀ a0]; simpa
    have x0 := norm_pos_iff.2 x.ne_zero
    have e : ‖-(x : K)⁻¹ - -(a : K)⁻¹‖ ≤ ‖U.π‖ ^ (n - m - m) ↔ ‖(x - a : K)‖ ≤ ‖U.π‖ ^ n := by
      rw [r, show -(x : K)⁻¹ - -(a : K)⁻¹ = (x - a) / x / a by field_simp; ring, norm_div, norm_div, div_le_div_iff_of_pos_right a0]
      by_cases c : ‖(x : K)‖ = ‖(a : K)‖
      · rw [c, div_le_div_iff_of_pos_right a0]
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]), norm_neg]
      exact iff_of_false (((div_lt_one a0).2 h1).trans_le ((one_le_div x0).2 (le_max_left _ _))).not_ge (h1.trans_le (le_max_right _ _)).not_ge
    simp only [Pi.smul_apply, smul_eq_mul, ball, e, zpow_natCast, zpow_sub₀ (Q_ne U), zpow_neg]
    split_ifs with c
    · rw [h2 (mem_closedBall_iff_norm.2 c) x rfl]; ring
    · simp
  obtain ⟨F, G, h1, h2, h3, h4, h5⟩ := key a m ha
  obtain ⟨F', G', k1, k2, k3, k4, k5⟩ := key 1 0 (by simp)
  obtain ⟨H, hH, z, e⟩ := inv (F - F') ((Submodule.Quotient.eq _).1 (h1.trans k1.symm)) (by simp [h2, k2])
  have : H = G - G' := funext fun x => by
    rcases GroupWithZero.eq_zero_or_unit x with rfl | ⟨x, rfl⟩
    · simp [z, h3, k3]
    · simp [e, h5, k5, mul_sub]
  simpa [this, h4, k4, sub_eq_zero] using null H hH

end ArtinSoluble.ClassicalResults.PS
