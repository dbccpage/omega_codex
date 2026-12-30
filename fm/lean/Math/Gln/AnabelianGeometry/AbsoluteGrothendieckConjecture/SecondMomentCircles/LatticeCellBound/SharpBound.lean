import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.LocalOrbitBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.EigenformMean
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.RadonLatticeBounds

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inverse_cont : Continuous (Ring.inverse : ℤ_[p] → ℤ_[p]) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : IsUnit z
  · obtain ⟨w, rfl⟩ := hz; exact NormedRing.inverse_continuousAt w
  · have hz1 : ‖z‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one z) (fun h => hz (PadicInt.isUnit_iff.mpr h))
    apply ContinuousAt.congr (continuousAt_const (y := (0 : ℤ_[p])))
    have hb : z ∈ Metric.ball (0 : ℤ_[p]) 1 := by simpa using hz1
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
    symm
    apply Ring.inverse_non_unit
    rw [PadicInt.isUnit_iff]
    simp only [Metric.mem_ball, dist_zero_right] at hy
    exact hy.ne

theorem locallyConstant_finset_sum_apply₃ {Z A : Type} [TopologicalSpace Z] (F : A → LocallyConstant Z ℂ_[p])
    (T : Finset A) (y : Z) : (∑ a ∈ T, F a) y = ∑ a ∈ T, F a y := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | insert b T hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, LocallyConstant.add_apply, ih]

theorem Pn_mul_Pn_sub (κ K : ℕ) (h : κ ≤ K) : InvPrimePow₂ p κ * InvPrimePow₂ p (K - κ) = InvPrimePow₂ p K := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [InvPrimePow₂]
  rw [← zpow_add₀ hp0]
  congr 1
  push_cast [Nat.cast_sub h]
  ring

theorem zero_lt_Pn (n : ℕ) : 0 < InvPrimePow₂ p n := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact zpow_pos hp0 _

theorem existsUnique_one_add_pow_mul_congr (κ K : ℕ) (hκK : κ ≤ K) (a b : ℤ_[p]) (hb : ‖b‖ = 1)
    (hab : ‖a - b‖ ≤ InvPrimePow₂ p κ) :
    ∃! t : ℕ, t < p ^ (K - κ) ∧ ‖a - (1 + (p : ℤ_[p]) ^ κ * t) * b‖ ≤ InvPrimePow₂ p K := by
  have hbu : IsUnit b := PadicInt.isUnit_iff.mpr hb
  have hbi : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel b hbu
  have hpk : ‖(p : ℤ_[p]) ^ κ‖ = InvPrimePow₂ p κ := PadicInt.norm_p_pow κ
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hab
  obtain ⟨c, hc⟩ := hab
  refine ⟨(PadicInt.toZModPow (K - κ) (c * Ring.inverse b)).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
  · set t := (PadicInt.toZModPow (K - κ) (c * Ring.inverse b)).val
    have ht : ‖c * Ring.inverse b - (t : ℤ_[p])‖ ≤ InvPrimePow₂ p (K - κ) := by
      rw [← toZModPow_eq_iff_norm_le_invPrimePow, map_natCast, ZMod.natCast_zmod_val]
    have e : a - (1 + (p : ℤ_[p]) ^ κ * t) * b =
        (p : ℤ_[p]) ^ κ * b * (c * Ring.inverse b - t) := by
      have : a = b + (p : ℤ_[p]) ^ κ * c := by rw [← hc]; ring
      rw [this]
      linear_combination (-(↑p ^ κ * c)) * hbi
    rw [e, norm_mul, norm_mul, hpk, hb, mul_one, ← Pn_mul_Pn_sub κ K hκK]
    exact mul_le_mul_of_nonneg_left ht (zero_lt_Pn κ).le
  · intro t' ⟨ht'lt, ht'⟩
    set t := (PadicInt.toZModPow (K - κ) (c * Ring.inverse b)).val
    have ht : ‖c * Ring.inverse b - (t : ℤ_[p])‖ ≤ InvPrimePow₂ p (K - κ) := by
      rw [← toZModPow_eq_iff_norm_le_invPrimePow, map_natCast, ZMod.natCast_zmod_val]
    have e : a - (1 + (p : ℤ_[p]) ^ κ * t') * b =
        (p : ℤ_[p]) ^ κ * b * (c * Ring.inverse b - t') := by
      have : a = b + (p : ℤ_[p]) ^ κ * c := by rw [← hc]; ring
      rw [this]
      linear_combination (-(↑p ^ κ * c)) * hbi
    rw [e, norm_mul, norm_mul, hpk, hb, mul_one, ← Pn_mul_Pn_sub κ K hκK] at ht'
    have ht'' : ‖c * Ring.inverse b - (t' : ℤ_[p])‖ ≤ InvPrimePow₂ p (K - κ) :=
      le_of_mul_le_mul_left ht' (zero_lt_Pn κ)
    have h2 : ‖(t' : ℤ_[p]) - (t : ℤ_[p])‖ ≤ InvPrimePow₂ p (K - κ) := by
      have : (t' : ℤ_[p]) - t = (c * Ring.inverse b - t) - (c * Ring.inverse b - t') := by ring
      rw [this, sub_eq_add_neg]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ht ?_)
      rw [norm_neg]; exact ht''
    rw [← toZModPow_eq_iff_norm_le_invPrimePow, map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff' t' t (p ^ (K - κ)),
      Nat.mod_eq_of_lt ht'lt, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h2
    exact h2

theorem L4C_of (hA : PushforwardRationalBounded p) (hBc : PlanarPushforwardMeanBound p) (hC : BoundFromPushforwardBound p) (hRAD : RadonProductBound p)
    (hIND : TopologicalExistenceClaim p) : SharpPrincipalUnitMassBound p := by
  intro ι _ μ Φ S u u' K κ s s' G _ _ ρ hSU hΦ hu hu' hK hκ hκK hs hs' hss hρΦ hρs hρs' hρI
    hfree hO hF hR hI hSc f hf
  classical
  have hsc : Continuous s := LinearMap.continuous_on_pi s
  have hs'c : Continuous s' := LinearMap.continuous_on_pi s'
  let Y : C(Lat p ι, Lat p ι × Lat p ι) :=
    ⟨fun x => (Ring.inverse (s x) • aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) x,
      Ring.inverse (s' x) • aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u')) x),
     Continuous.prodMk ((inverse_cont.comp hsc).smul (LinearMap.continuous_on_pi _))
      ((inverse_cont.comp hs'c).smul (LinearMap.continuous_on_pi _))⟩
  have hY : ∀ x, s' x ∈ U2 p →
      s x • (Y x).1 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u)) x ∧
      s' x • (Y x).2 = aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C u')) x := by
    intro x hx
    have h1 : IsUnit (s x) := PadicInt.isUnit_iff.mpr (norm_eq_one_of_close_principalUnit κ hκ s s' hss x hx)
    have h2 : IsUnit (s' x) := PadicInt.isUnit_iff.mpr (U2_norm hx)
    constructor
    · show s x • (Ring.inverse (s x) • _) = _
      rw [smul_smul, Ring.mul_inverse_cancel _ h1, one_smul]
    · show s' x • (Ring.inverse (s' x) • _) = _
      rw [smul_smul, Ring.mul_inverse_cancel _ h2, one_smul]
  let γ : ℕ → ℤ_[p] := fun t => 1 + (p : ℤ_[p]) ^ κ * t
  let Ug : ℕ → Set (Lat p ι) := fun t => {x | s' x ∈ U2 p ∧ ‖s x - γ t * s' x‖ ≤ InvPrimePow₂ p K}
  have hUg : ∀ t, IsClopen (Ug t) := by
    intro t
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : {x : Lat p ι | s' x ∈ U2 p} = s' ⁻¹' Metric.closedBall 1 ((p : ℝ) ^ (-2 : ℤ)) := by
      ext x; simp [U2, dist_eq_norm]
    have e2 : {x : Lat p ι | ‖s x - γ t * s' x‖ ≤ InvPrimePow₂ p K} =
        (fun x => s x - γ t * s' x) ⁻¹' Metric.closedBall 0 (InvPrimePow₂ p K) := by
      ext x; simp [dist_eq_norm]
    have : Ug t = {x : Lat p ι | s' x ∈ U2 p} ∩ {x : Lat p ι | ‖s x - γ t * s' x‖ ≤ InvPrimePow₂ p K} := rfl
    rw [this, e1, e2]
    refine IsClopen.inter ?_ ?_
    · exact IsClopen.preimage ⟨Metric.isClosed_closedBall,
        IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne'⟩ hs'c
    · exact IsClopen.preimage ⟨Metric.isClosed_closedBall,
        IsUltrametricDist.isOpen_closedBall _ (zero_lt_Pn K).ne'⟩
        (hsc.sub (continuous_const.mul hs'c))
  choose gg hgg using fun t => hIND (Lat p ι) (Ug t) (hUg t)
  have hγ : ∀ t, ‖γ t - 1‖ ≤ InvPrimePow₂ p κ := by
    intro t
    show ‖1 + (p : ℤ_[p]) ^ κ * t - 1‖ ≤ _
    rw [add_sub_cancel_left, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (zero_lt_Pn κ).le (PadicInt.norm_le_one _)
  have hsum : f = ∑ t ∈ Finset.range (p ^ (K - κ)), gg t := by
    ext x
    rw [locallyConstant_finset_sum_apply₃]
    by_cases hx : s' x ∈ U2 p
    · have hx1 : ‖s' x‖ = 1 := U2_norm hx
      have hxs : ‖s x - s' x‖ ≤ InvPrimePow₂ p κ := hss x
      obtain ⟨t0, ⟨ht0, ht0'⟩, huniq⟩ := existsUnique_one_add_pow_mul_congr κ K hκK (s x) (s' x) hx1 hxs
      rw [(hf x).1 hx, Finset.sum_eq_single t0]
      · exact ((hgg t0 x).1 ⟨hx, ht0'⟩).symm
      · intro t ht htt0
        apply (hgg t x).2
        intro hm
        exact htt0 (huniq t ⟨Finset.mem_range.mp ht, hm.2⟩)
      · intro h; exact absurd (Finset.mem_range.mpr ht0) h
    · rw [(hf x).2 hx]
      symm
      apply Finset.sum_eq_zero
      intro t _
      exact (hgg t x).2 (fun hm => hx hm.1)
  have exists_opens_agree_mem : ∀ t, ‖μ (gg t)‖ ≤ (p : ℝ) ^ (3 + K - κ) * ‖((Nat.card G : ℕ) : ℚ_[p])‖ := by
    intro t
    obtain ⟨hFT, hRat, hBd⟩ := hA ι μ Φ S u u' K κ s s' (γ t) Y (gg t) hSU hΦ hu hu' hK hκ hκK
      hs hs' hss hO hF hR hI hSc hY (hγ t) (hgg t)
    have h2 := hBc ι μ Φ S u u' K κ s s' (γ t) Y (gg t) hSU hΦ hu hu' hK hκ hκK hs hs' hss hI
      hSc hY (hγ t) (hgg t) hFT hBd
    obtain ⟨R₀, hR₀⟩ := hBd
    have h3 : BddInd p (push p (res p μ (gg t)) Y) ((p : ℝ) ^ (3 + K - κ)) :=
      hRAD ι ι (push p (res p μ (gg t)) Y) R₀ _ hRat hR₀ (fun l l' f' h T hT hf' => h2 l l' h T f' hT hf')
    exact hC ι μ Φ S u u' K κ s s' G ρ (γ t) Y (gg t) _ hSU hΦ hu hu' hK hκ hκK hs hs' hss
      hρΦ hρs hρs' hρI hfree hO hF hR hI hSc hY (hγ t) (hgg t) (by positivity) h3
  rw [hsum, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    (fun t _ => exists_opens_agree_mem t)

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
