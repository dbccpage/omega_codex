import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanSquareBound.SchurTest
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.MeanSquareLineBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

lemma main (hT : MeanValueTheory.BasicEstimatesConjunction) (hS : A6.Schur) (ha : A6.ContourWeightEstimate) (hb : A6.ContourDecomposition) : A6.LongDataEstimate := by
  obtain ⟨⟨hM, -⟩, -, ⟨hcut, G, hGd, -, hGk, hGb⟩, hV, -⟩ := hT
  have hG : GBd G := ⟨hGd, hGk, hGb⟩
  intro c
  obtain ⟨C', hC'⟩ := ha c
  have hth := theta_pos c
  set E := 4 * (c.C * c.ϑ + 1) with hE
  refine ⟨max 0 ((3 * E * c.C₁ + C') * 2 / c.ϑ), fun e₁ he₁ B W hA ε hε => ?_⟩
  obtain ⟨he0, he⟩ := max_le_iff.1 he₁
  obtain ⟨⟨Ka, Ta, hKa, hLa⟩, -⟩ := hC' B W hA
  obtain ⟨Kb, Tb, hKb, hLb⟩ := hb B c W hA (ε / 2) (by linarith)
  obtain ⟨Q, hQ, hDH⟩ := norm_DH_le_polynomial_growth hA.a4 (by linarith [hA.A1.2.2.1])
  have hE0 : 0 ≤ E := by have := hA.A1.2.2.1; positivity
  set n := ⌈E⌉₊ + 2
  have hn : E + 2 ≤ (n : ℝ) := by push_cast [n]; linarith [Nat.le_ceil E]
  obtain ⟨Kg', hKg'⟩ := hGb n 1
  set Kg := max Kg' 1
  have hKg1 : 0 < Kg := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKg : 0 ≤ Kg := hKg1.le
  have hK : ∀ z : ℂ, |z.re| ≤ 1 → ‖G z‖ ≤ Kg * (1 + ‖z‖) ^ (-(n : ℝ)) := fun z hz =>
    (hKg' z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set NA : ℝ := (W.N : ℝ) * c.A
  have hNA0 : 0 ≤ NA := by positivity
  have hQ0 : 0 < Q := by linarith
  set Λ := 2 * Real.exp (c.ϑ / 2) / (c.ϑ / 2) * Kg * Q with hΛ
  set R₁ := Kb * ((NA + 1) * Real.exp (3 * (NA + 1)) * Kg) * (1 / (ε / 2)) with hR₁
  refine ⟨Λ * Ka + 8 * (R₁ * (8 * Real.pi)), max (max Ta Tb) (Real.exp (16 / c.ϑ)), by positivity, fun i hi M hMc g hg s hs half hh => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hia, hib⟩, hic⟩ := hi
  obtain ⟨hρ', hI⟩ := hLa i hia M hMc
  have hT0 : 0 < W.T i := by linarith [hA.T1 i]
  have hT1 : 1 ≤ W.T i := by linarith [hA.T1 i]
  have h16 : 16 / c.ϑ ≤ W.𝓛 i := (Real.le_log_iff_exp_le hT0).2 hic
  have hL16 : 16 ≤ W.𝓛 i := le_trans (by rw [le_div_iff₀ hth]; linarith [theta_le c]) h16
  have hι : W.ι i ≤ c.ϑ / 16 := by
    rw [TowerWithFamilies.ι, div_le_div_iff₀ (by linarith) (by norm_num)]
    rw [div_le_iff₀ hth] at h16
    linarith
  have hρ : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ := fun κ hκ =>
    pos_of_mul_pos_right ((Real.rpow_pos_of_pos hT0 _).trans_le (hρ' κ hκ)) hKa.le
  by_cases hg0 : g = 0
  · subst hg0
    simp [A6.im, A6.ev, gsq]
  obtain ⟨μ₀, hμ₀⟩ := Finsupp.support_nonempty_iff.2 hg0
  obtain ⟨-, hfin, -, hlen, -⟩ := hM _ hA.pl
  set L₁ := NA * W.𝓛 i with hL₁
  set L₀ := e₁ * W.𝓛 i - 1 with hL₀
  have hlong : ∀ μ ∈ g.support, L₀ + 1 ≤ Real.log (len μ) ∧ Real.log (len μ) ≤ L₁ := by
    intro μ hμ
    obtain ⟨l1, l2⟩ := hg μ hμ
    have hp : (0 : ℝ) < len μ := by exact_mod_cast (hlen μ μ).2.1
    constructor
    · rw [hL₀, sub_add_cancel, TowerWithFamilies.𝓛, ← Real.log_rpow hT0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hT0 _) l1
    · refine (Real.log_le_log hp l2).trans (le_of_eq ?_)
      rw [hL₁, TowerWithFamilies.X, ← pow_mul, Real.log_pow]
      push_cast
      rfl
  have hL : L₀ ≤ L₁ := by linarith [(hlong μ₀ hμ₀).1, (hlong μ₀ hμ₀).2]
  set J := (hfin (Real.exp (L₁ + 1))).2.toFinset with hJ'
  have hJ : ∀ μ : B.P →₀ ℕ, Real.log (len μ) < L₁ + 1 → μ ∈ J := by
    intro μ h
    have hp : (0 : ℝ) < len μ := by exact_mod_cast (hlen μ μ).2.1
    simpa [hJ'] using ((Real.log_lt_iff_lt_exp hp).1 h).le
  set P := W.H c i ^ (3 * E) * Real.exp (-c.ϑ / 2 * L₀)
  have hH1 : 1 ≤ W.H c i := Real.one_le_rpow hT1 (by linarith [hA.A1.2.1])
  have hP : 2 * Real.exp (-c.ϑ / 2 * L₀) / (c.ϑ / 2) * Kg * (Q * W.H c i ^ (3 * E)) =
      Λ * (W.T i ^ (3 * E * c.C₁ - c.ϑ / 2 * e₁)) := by
    rw [hΛ, TowerWithFamilies.H, ← Real.rpow_mul hT0.le, show -c.ϑ / 2 * L₀ = c.ϑ / 2 + W.𝓛 i * (-(c.ϑ / 2 * e₁)) by rw [hL₀]; ring,
      Real.exp_add, TowerWithFamilies.𝓛, ← Real.rpow_def_of_pos hT0, show 3 * E * c.C₁ - c.ϑ / 2 * e₁ = c.C₁ * (3 * E) + -(c.ϑ / 2 * e₁) by ring,
      Real.rpow_add hT0]
    ring
  refine im_le hA hS hM hρ hh hs g J (fun μ hμ => hJ μ (by linarith [(hlong μ hμ).2])) (fun μ => logLengthCutoffWeight L₁ μ - logLengthCutoffWeight L₀ μ)
    (fun μ => sub_nonneg.2 (eta_anti (by linarith))) (fun μ hμ => ?_)
    (A₀ := Λ * W.T i ^ (3 * E * c.C₁ - c.ϑ / 2 * e₁)) (R₀ := R₁ * W.T i ^ ε) (I₀ := Ka * W.T i ^ C')
    (by positivity) (by positivity) (by positivity) hI ?_ ?_
  · rw [logLengthCutoffWeight, logLengthCutoffWeight, eta_one (by linarith [(hlong μ hμ).2]), eta_zero (by linarith [(hlong μ hμ).1]), sub_zero]
  · have h1 : W.T i ^ (3 * E * c.C₁ - c.ϑ / 2 * e₁) * W.T i ^ C' ≤ 1 := by
      rw [← Real.rpow_add hT0]
      refine Real.rpow_le_one_of_one_le_of_nonpos hT1 ?_
      rw [div_le_iff₀ hth] at he
      linarith
    have h2 : 1 ≤ W.T i ^ ε := Real.one_le_rpow hT1 hε.le
    have h3 : Λ * W.T i ^ (3 * E * c.C₁ - c.ϑ / 2 * e₁) * (Ka * W.T i ^ C') ≤ Λ * Ka * W.T i ^ ε := by
      calc _ = Λ * Ka * (W.T i ^ (3 * E * c.C₁ - c.ϑ / 2 * e₁) * W.T i ^ C') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    linarith
  intro κ t hκ ht
  have hL1 : 1 ≤ W.𝓛 i := by linarith
  obtain ⟨F, hF, hFl⟩ := hLb i hib M hMc (pt W i M κ t) ⟨hκ, t, ht, rfl⟩
  obtain ⟨hok, -⟩ := admissible_half_and_im_eq hA hL1 hκ (hρ κ hκ) ht hh
  refine ⟨F, hF, fun κ₁ hκ₁ => ⟨(ys κ₁).flatMap fun y => (half (pt W i M κ t)).flatMap fun a => [y + a.2.im, y - a.2.im], ?_, fun t₁ ht₁ => ?_⟩⟩
  · refine (flat_len 4 _ _ fun y _ => (flat_len 2 _ _ fun a _ => by simp).trans (by linarith [hok.1])).trans ?_
    rcases κ₁ with π | ⟨π, π', z⟩ <;> simp [ys]
  obtain ⟨hok₁, him⟩ := admissible_half_and_im_eq hA hL1 hκ₁ (hρ κ₁ hκ₁) ht₁ hh
  set l := half (pt W i M κ t) with hl
  set l₁ := half (pt W i M κ₁ t₁) with hl₁
  obtain ⟨Gh, z₀, r, Z, hGh, hz₀, hr, hrF, hrep⟩ := hFl (pt W i M κ₁ t₁) ⟨hκ₁, t₁, ht₁, rfl⟩ l
    (by rcases hh with rfl | rfl <;> simp [Halves, hl]) (cjL l₁) (by rcases hh with rfl | rfl <;> simp [Halves, hl₁])
  have hιs : W.ι i ≤ 1 / 16 := by linarith [theta_le c]
  have hok' := admissible_conjList hA.a4 hok₁
  rw [kernel_id hA hM hcut hG (fun a ha => (hok.2 a ha).1) (fun a ha => (hok₁.2 a ha).1)
    (fun a ha b hb => by
      have := re_add_bd (hok.2 a ha).2.2.1 (show |(conj b.2).re| ≤ 2 * W.ι i by simpa using (hok₁.2 b hb).2.2.1) 1
      simp only [one_re] at this
      linarith) hL J hJ]
  refine (shift_bd hA hV hG hn hKg hK (Qh := Q * W.H c i ^ (3 * E)) (by positivity) hok hok' hι
    (fun z hz h => hDH i hH1 (by linarith) l _ hok hok' z hz h) hGh hz₀ hrep hL).trans ?_
  rw [hP]
  refine add_le_add le_rfl ?_
  by_cases hr0 : r = 0
  · have : 0 ≤ rho W κ₁ := (hρ κ₁ hκ₁).le
    subst hr0
    simp only [norm_zero, zero_mul]
    split_ifs
    · refine mul_nonneg (by positivity) (List.sum_nonneg fun x hx => ?_)
      simp only [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact (f_pos _).le
    · exact le_rfl
  rw [if_pos (show κ₁ ∈ F from not_not.1 fun h => hr0 (hrF h))]
  have hz₀' : -c.ϑ / 2 < z₀.re := by linarith [(abs_le.1 hz₀).1]
  obtain ⟨a, ha', b, hb', hz⟩ := pole_of hA hok hok' hι hGh hz₀' hrep hr0
  simp only [cjL, List.mem_map] at hb'
  obtain ⟨e, he', rfl⟩ := hb'
  obtain ⟨y, hy, hey⟩ := him e he'
  have hf : f z₀.im ≤ (((ys κ₁).flatMap fun y => l.flatMap fun a => [y + a.2.im, y - a.2.im]).map fun y => f (t₁ - y)).sum := by
    have hz' : z₀.im = -a.2.im + e.2.im := by rw [hz]; simp; ring
    have h1 : ∃ u ∈ [y + a.2.im, y - a.2.im], f z₀.im = f (t₁ - u) := by
      rcases hey with h | h
      · exact ⟨y + a.2.im, by simp, by rw [hz', h]; ring_nf⟩
      · exact ⟨y - a.2.im, by simp, by rw [← f_neg (t₁ - _), hz', h]; ring_nf⟩
    obtain ⟨u, hu, hu'⟩ := h1
    rw [hu']
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨u, List.mem_flatMap.2 ⟨y, hy, List.mem_flatMap.2 ⟨a, ha', hu⟩⟩, rfl⟩)
    simp only [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact (f_pos _).le
  have hNA : 0 ≤ NA := by positivity
  have hz1 : |z₀.re| ≤ 1 := by linarith
  have hLι : W.𝓛 i * W.ι i = 1 := by rw [TowerWithFamilies.ι]; field_simp
  have hbd : ∀ L : ℝ, |L| ≤ (NA + 1) * W.𝓛 i → |L * z₀.re| ≤ 3 * (NA + 1) := fun L h => by
    rw [abs_mul]
    refine (mul_le_mul h hz₀ (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    linear_combination 3 * (NA + 1) * hLι
  have he1L : 0 ≤ e₁ * W.𝓛 i := mul_nonneg he0 (by linarith)
  have hd := dslope_bd hL (z := z₀) (M := 3 * (NA + 1))
    (hbd L₀ (abs_le.2 ⟨by linarith [mul_nonneg hNA (by linarith : 0 ≤ W.𝓛 i)], by linarith⟩))
    (hbd L₁ (abs_le.2 ⟨by linarith [mul_nonneg hNA (by linarith : 0 ≤ W.𝓛 i)], by linarith⟩))
  have hPh : ‖ExpSlopeProduct G L₀ L₁ z₀‖ ≤ (NA + 1) * W.𝓛 i * Real.exp (3 * (NA + 1)) * (Kg * f z₀.im) := by
    rw [ExpSlopeProduct, norm_mul]
    refine mul_le_mul (hd.trans ?_) ((hK z₀ hz1).trans (mul_le_mul_of_nonneg_left (rpow_le_f _ (by linarith)) hKg)) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hlog : W.T i ^ (ε / 2) * W.𝓛 i ≤ 1 / (ε / 2) * W.T i ^ ε := by
    calc _ ≤ W.T i ^ (ε / 2) * (W.T i ^ (ε / 2) / (ε / 2)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hT0.le (by linarith)) (by positivity)
      _ = _ := by rw [show W.T i ^ ε = W.T i ^ (ε / 2) * W.T i ^ (ε / 2) by rw [← Real.rpow_add hT0]; ring_nf]; ring
  have hρ1 := (hρ κ₁ hκ₁).le
  refine (mul_le_mul (hr : ‖r‖ ≤ Kb * W.T i ^ (ε / 2) * rho W κ₁) (hPh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf hKg) (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
  have hf0 := le_trans (f_pos z₀.im).le hf
  set S := (((ys κ₁).flatMap fun y => l.flatMap fun a => [y + a.2.im, y - a.2.im]).map fun y => f (t₁ - y)).sum
  calc _ = Kb * ((NA + 1) * Real.exp (3 * (NA + 1)) * Kg) * rho W κ₁ * S * (W.T i ^ (ε / 2) * W.𝓛 i) := by
        rw [show (pt W i M κ₁ t₁).1 = κ₁ from rfl]; ring
    _ ≤ Kb * ((NA + 1) * Real.exp (3 * (NA + 1)) * Kg) * rho W κ₁ * S * (1 / (ε / 2) * W.T i ^ ε) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by rw [hR₁]; ring

end ArtinGaloisProofs.MeanSquareLineBound

theorem ArtinGalois.MeanValueTheory.longDataEstimateReduction_holds : ArtinGalois.MeanValueTheory.LongDataEstimateReduction := ArtinGaloisProofs.MeanSquareLineBound.main
