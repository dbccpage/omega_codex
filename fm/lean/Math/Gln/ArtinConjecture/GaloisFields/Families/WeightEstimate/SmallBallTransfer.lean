import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.TraceMeasurable
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem haarSmallW_of_haarSmall (hHS : HaarSmall) : HaarSmallW := by
  intro hWU hWS c B W hN hW s b hsS hnm hb0 η hη
  haveI : ∀ v, IsProbabilityMeasure (W.hμ v) := hW.a3.prob
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  haveI : IsProbabilityMeasure W.μK := hP.1
  obtain ⟨p₀, hp₀, hb₀⟩ := hb0
  set v := pl p₀ with hvd
  set m := deg p₀ with hmd
  have hn1 : 1 ≤ W.n := by
    have : W.N = 2 * W.n + 1 := rfl
    omega
  have hm1 : 1 ≤ m := p₀.1.2.2.pos
  obtain ⟨δ₀, hδ₀, hHv⟩ := hHS hWU hWS W.n (B.split v) m hn1 hm1 (W.hμ v) inferInstance (hW.a3.inv v) η hη
  have hq2 : 2 ≤ B.q v := hW.pl.1 v
  have hdeg : ∀ p ∈ s, pl p = v → deg p = m := by
    intro p hp hpv
    have e := hnm p hp p₀ hp₀
    unfold nm at e
    rw [hpv] at e
    exact Nat.pow_right_injective hq2 e
  set sv := s.filter (fun p => pl p = v) with hsv
  have hp₀v : p₀ ∈ sv := Finset.mem_filter.2 ⟨hp₀, rfl⟩
  have huniq : ∀ p ∈ sv, p.1.2.1 = p₀.1.2.1 → p = p₀ := fun p hp hs' => by
    have hpv := (Finset.mem_filter.1 hp).2
    exact P_ext p p₀ hpv hs' (hdeg p (Finset.mem_filter.1 hp).1 hpv)
  set A : ℂ := ∑ p ∈ sv, if p.1.2.1 then 0 else b p with hA
  set Bt : ℂ := ∑ p ∈ sv, if p.1.2.1 then b p else 0 with hBt
  have hAB : (p₀.1.2.1 = false → A = b p₀) ∧ (p₀.1.2.1 = true → Bt = b p₀) := by
    constructor
    · intro hs0
      rw [hA, ← Finset.add_sum_erase _ _ hp₀v, if_neg (by simp [hs0]),
        Finset.sum_eq_zero fun p hp => ?_, add_zero]
      have hne := Finset.ne_of_mem_erase hp
      have hpsv := Finset.mem_of_mem_erase hp
      by_cases hs : p.1.2.1 = true
      · rw [if_pos hs]
      · exact absurd (huniq p hpsv (by rw [hs0]; simpa using hs)) hne
    · intro hs0
      rw [hBt, ← Finset.add_sum_erase _ _ hp₀v, if_pos hs0,
        Finset.sum_eq_zero fun p hp => ?_, add_zero]
      have hne := Finset.ne_of_mem_erase hp
      have hpsv := Finset.mem_of_mem_erase hp
      by_cases hs : p.1.2.1 = true
      · exact absurd (huniq p hpsv (by rw [hs0, hs])) hne
      · rw [if_neg hs]
  set lam := max ‖A‖ ‖Bt‖ with hlam
  have hlam0 : 0 < lam := by
    cases h : p₀.1.2.1
    · exact lt_of_lt_of_le (by rw [hAB.1 h]; exact norm_pos_iff.2 hb₀) (le_max_left _ _)
    · exact lt_of_lt_of_le (by rw [hAB.2 h]; exact norm_pos_iff.2 hb₀) (le_max_right _ _)
  have hBt0 : ¬ B.split v → Bt = 0 := fun hs => by
    rw [hBt]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpv := (Finset.mem_filter.1 hp).2
    by_cases hside : p.1.2.1 = true
    · exact absurd (hpv ▸ p.2 hside) hs
    · rw [if_neg hside]
  refine ⟨lam * δ₀, by positivity, fun i z => ?_⟩
  set ζm : ℂ := (W.ζ i v : ℂ) ^ m with hζm
  have hζ1 : ‖ζm‖ = 1 := by rw [hζm, norm_pow, Circle.norm_coe, one_pow]
  set α : ℂ := (if B.split v then ζm else 1) * A with hα
  set β : ℂ := conj ζm * Bt with hβ
  set fu : ∀ u : B.V, grp W.n (B.split u) → ℂ :=
    fun u h => ∑ p ∈ s.filter (fun p => pl p = u), b p * W.tracePowerAtPrime i p (Function.update 1 u h) with hfu
  have hfu_meas : ∀ u, Measurable (fu u) := fun u =>
    Finset.measurable_sum _ fun p _ => measurable_const.mul ((measurable_trp_apply W i p).comp (measurable_update 1))
  have hfv : ∀ h, fu v h = α * ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace +
      β * conj ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace := fun h =>
    traceTerm_local W i s b v m hdeg h
  set T := (s.image pl).erase v with hT
  have hvT : v ∉ T := Finset.notMem_erase v _
  have hind0 := iIndepFun_infinitePi (P := W.hμ) (X := fu) hfu_meas
  have hmeasf : ∀ u, Measurable fun ω : W.K => fu u (ω u) := fun u => (hfu_meas u).comp (measurable_pi_apply u)
  have hind := hind0.indepFun_finsetSum_of_notMem hmeasf hvT
  have hRfun : (∑ j ∈ T, fun ω : W.K => fu j (ω j)) = fun ω => ∑ j ∈ T, fu j (ω j) := by
    funext ω; simp [Finset.sum_apply]
  rw [hRfun] at hind
  have hb : ∀ w, W.μK {ω | ‖fu v (ω v) - w‖ ≤ lam * δ₀} ≤ ENNReal.ofReal η := by
    intro w
    have hmset : MeasurableSet {h : grp W.n (B.split v) | ‖fu v h - w‖ ≤ lam * δ₀} :=
      measurableSet_le (((hfu_meas v).sub_const w).norm) measurable_const
    have e1 : W.μK {ω | ‖fu v (ω v) - w‖ ≤ lam * δ₀} = W.hμ v {h | ‖fu v h - w‖ ≤ lam * δ₀} := by
      rw [← Measure.infinitePi_map_eval W.hμ v, Measure.map_apply (measurable_pi_apply v) hmset]
      rfl
    rw [e1]
    have e2 : {h : grp W.n (B.split v) | ‖fu v h - w‖ ≤ lam * δ₀} =
        {h | ‖(α / lam) * ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace +
          (β / lam) * conj ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace - w / lam‖ ≤ δ₀} := by
      ext h
      simp only [Set.mem_ofPred_eq, hfv]
      have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
      have : (α / lam) * ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace +
          (β / lam) * conj ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace - w / lam =
          (α * ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace +
            β * conj ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace - w) / lam := by
        field_simp
      rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0, div_le_iff₀ hlam0, mul_comm δ₀ lam]
    rw [e2]
    refine hHv (α / lam) (β / lam) (w / lam) ?_ ?_
    · have hna : ‖α / lam‖ = ‖A‖ / lam := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0, hα, norm_mul]
        split_ifs <;> simp [hζ1]
      have hnb : ‖β / lam‖ = ‖Bt‖ / lam := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0, hβ, norm_mul, Complex.norm_conj, hζ1,
          one_mul]
      rcases le_total ‖Bt‖ ‖A‖ with h | h
      · left; rw [hna, hlam, max_eq_left h, div_self (ne_of_gt (lt_of_lt_of_le hlam0 (le_of_eq (max_eq_left h))))]
      · right; rw [hnb, hlam, max_eq_right h, div_self (ne_of_gt (lt_of_lt_of_le hlam0 (le_of_eq (max_eq_right h))))]
    · intro hs
      rw [hβ, hBt0 hs, mul_zero, zero_div]
  have hsplit := small_split W.μK (fun ω => fu v (ω v)) (fun ω => ∑ j ∈ T, fu j (ω j)) (hmeasf v)
    (Finset.measurable_sum _ fun j _ => hmeasf j) hind (lam * δ₀) (ENNReal.ofReal η) hb z
  have hv : v ∈ s.image pl := Finset.mem_image_of_mem _ hp₀
  have eset : {g : W.K | ‖∑ p ∈ s, b p * W.tracePowerAtPrime i p g - z‖ ≤ lam * δ₀} =
      {ω | ‖fu v (ω v) + ∑ j ∈ T, fu j (ω j) - z‖ ≤ lam * δ₀} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [F_split W i s b g v hv]
  rw [eset]
  exact hsplit

end ArtinGaloisProofs.TraceWeightEstimate
