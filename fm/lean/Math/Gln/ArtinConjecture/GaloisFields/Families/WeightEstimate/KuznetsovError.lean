import Gln.ArtinConjecture.GaloisFields.Parts.Part10
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.ShiftedNormBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
open ArtinGaloisProofs.ConfigMeasureFubini (tup finite_tup pool_finite box dens nu_eq theta_pos)
open ArtinGaloisProofs.A6Mass (norm_sh nu_split part_bound y_pos theta_le_one X_one)
variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

lemma J_boundsS (ax : W.Ax c) (σ : ℝ) (hσ0 : 0 < σ) (hσy : σ ≤ c.y) (hnm : ∀ p : B.P, 2 ≤ nm p) {δ : ℝ} (hδ : 0 < δ) : ∃ M T₀ : ℝ, 9 ≤ T₀ ∧ ∀ i, T₀ ≤ W.T i →
    ∀ cf : List (Ptc B), cf.length ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ) →
      (∀ p, ‖W.J cf p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) ∧
      Summable (fun p => ‖sh (W.J cf) ((2 * σ : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.J cf) ((2 * σ : ℝ) : ℂ)) ≤ 4 * (c.R : ℝ) ^ 2 * δ * W.𝓛 i := by
  obtain ⟨K, hK, -⟩ := ax.a4.b41
  obtain ⟨T1, h43⟩ := ax.a4.b43 c.C₁ δ hδ
  refine ⟨2 * c.R * |K|, max (max 9 T1) (Real.exp (1 / σ + 1)), le_max_of_le_left (le_max_left _ _), fun i hi cf hlen hcf => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hT, hT1⟩, hTy⟩ := hi
  have hy : 0 < σ := hσ0
  have hy0 := y_pos c
  have hθy : c.y = c.ϑ / 20 := rfl
  have hlog : 1 / σ + 1 ≤ W.𝓛 i := (Real.le_log_iff_exp_le (by linarith)).2 hTy
  have hlow : W.𝓛 i ^ (-10 : ℝ) ≤ σ := by
    have h1 : 1 ≤ W.𝓛 i := by linarith [one_div_pos.2 hy]
    refine (Real.rpow_le_rpow_of_exponent_le h1 (show (-10 : ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ (by linarith) hy, ← one_div]
    linarith
  set L : List (B.Form × ℂ) := cf.map (fun ξ => (B.star ξ.1, -ξ.2)) ++ cf with hL
  have hpool : ∀ e ∈ L, W.Pool c i e.1 ∧ (e.2.re = -σ ∨ e.2.re = σ) := by
    intro e he
    rw [hL, List.mem_append, List.mem_map] at he
    rcases he with ⟨ξ, hξ, rfl⟩ | he
    · obtain ⟨hp, hr⟩ := hcf ξ hξ
      exact ⟨⟨(ax.a4.star ξ.1).2.1.le.trans hp.1, (ax.a4.star ξ.1).2.2.1.le.trans hp.2⟩, Or.inl (by simp [hr])⟩
    · exact ⟨(hcf e he).1, Or.inr (hcf e he).2⟩
  have hlenL : L.length ≤ 2 * c.R := by simp [hL]; omega
  have hJ : ∀ p, ‖W.J cf p‖ ≤ ∑ j : Fin L.length, ‖sh (W.dat (L.get j).1) (L.get j).2 p‖ := by
    intro p
    have e : (∑ j : Fin L.length, ‖sh (W.dat (L.get j).1) (L.get j).2 p‖)
        = (L.map fun e => ‖sh (W.dat e.1) e.2 p‖).sum := by
      conv_rhs => rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [e, hL, List.map_append, List.sum_append, List.map_map]
    clear e hpool hlenL hL L hlen hcf
    induction cf with
    | nil => simp [TowerWithFamilies.J]
    | cons ξ l ih =>
      have : W.J (ξ :: l) p = (W.hm ξ p - W.hp ξ p) + W.J l p := by simp [TowerWithFamilies.J, TowerWithFamilies.chg]
      rw [this]
      simp only [List.map_cons, List.sum_cons, Function.comp]
      have h1 := norm_sub_le (W.hm ξ p) (W.hp ξ p)
      have h2 := norm_add_le (W.hm ξ p - W.hp ξ p) (W.J l p)
      unfold TowerWithFamilies.hm TowerWithFamilies.hp at h1 h2 ⊢
      linarith
  have hnm1 : ∀ p : B.P, 1 ≤ nm p := fun p => by linarith [hnm p]
  refine ⟨fun p => ?_, ?_⟩
  · refine (hJ p).trans ((Finset.sum_le_sum fun j _ => part_bound hK (hpool _ (List.get_mem L j)).1.1 _ ?_ p (hnm1 p)).trans ?_)
    · rcases (hpool _ (List.get_mem L j)).2 with h | h <;> linarith [theta_pos c]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (2 * (c.R : ℝ))]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hlenL
  set g : Fin L.length → B.P → ℝ := fun j p => ‖sh (W.dat (L.get j).1) (((L.get j).2.re + 2 * σ : ℝ) : ℂ) p‖ ^ 2 with hg
  have hx : ∀ j : Fin L.length, σ ≤ (L.get j).2.re + 2 * σ := fun j => by
    rcases (hpool _ (List.get_mem L j)).2 with h | h <;> linarith
  have hgs : ∀ j, Summable (g j) := fun j =>
    ax.a4.summ _ (hpool _ (List.get_mem L j)).1.1 _ (by linarith [hx j])
  have hgb : ∀ j, ∑' p, g j p ≤ δ * W.𝓛 i := fun j =>
    (h43 (W.T i) hT1 _ (hlow.trans (hx j))).2 _ (hpool _ (List.get_mem L j)).1.1 (hpool _ (List.get_mem L j)).1.2
  have hpt : ∀ p, ‖sh (W.J cf) ((2 * σ : ℝ) : ℂ) p‖ ^ 2 ≤ (L.length : ℝ) * ∑ j, g j p := by
    intro p
    have h1 : ‖sh (W.J cf) ((2 * σ : ℝ) : ℂ) p‖ ≤
        ∑ j, ‖sh (W.dat (L.get j).1) (((L.get j).2.re + 2 * σ : ℝ) : ℂ) p‖ := by
      rw [norm_sh B.toPlaces _ _ (hnm1 p)]
      refine (mul_le_mul_of_nonneg_right (hJ p) (by positivity)).trans_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sh B.toPlaces _ _ (hnm1 p), norm_sh B.toPlaces _ _ (hnm1 p), mul_assoc,
        ← Real.rpow_add (by exact_mod_cast hnm1 p), ofReal_re, ofReal_re, neg_add]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    simp [hg]
  have hsum : Summable fun p => (L.length : ℝ) * ∑ j, g j p :=
    (summable_sum fun j _ => hgs j).mul_left _
  have hsq := Summable.of_nonneg_of_le (fun p => by positivity) hpt hsum
  refine ⟨hsq, (hsq.tsum_le_tsum hpt hsum).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => hgs j]
  have hl : (L.length : ℝ) ≤ 2 * c.R := by exact_mod_cast hlenL
  have h0 : 0 ≤ δ * W.𝓛 i := mul_nonneg hδ.le (by linarith [one_div_pos.2 hy])
  have hS : ∑ j, ∑' p, g j p ≤ (L.length : ℝ) * (δ * W.𝓛 i) :=
    (Finset.sum_le_sum fun j _ => hgb j).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)).trans ?_
  calc (L.length : ℝ) * (L.length * (δ * W.𝓛 i)) ≤ (2 * c.R) * ((2 * c.R) * (δ * W.𝓛 i)) := by gcongr
    _ = _ := by ring


set_option maxHeartbeats 800000 in
theorem kuznetsov_mean_estimate : ArtinGaloisProofs.TraceWeightEstimate.KuznetsovMeanEstimate := by
  obtain ⟨⟨hMono, -, hPoly, -, hMeanStatement, -, hPoint⟩, -⟩ := ArtinGalois.MeanValueTheory.basicEstimates_holds
  intro c θ hθ
  obtain ⟨C', hM⟩ := ArtinGaloisProofs.A6Mass.mass c
  have hy := y_pos c
  set σ := min (θ / 2) c.y with hσ
  have hσ0 : 0 < σ := lt_min (by linarith) hy
  have hσy : σ ≤ c.y := min_le_right _ _
  have hσθ : σ ≤ θ / 2 := min_le_left _ _
  refine ⟨⌈(|C'| + 1) / σ⌉₊, fun B W hN ax => ?_⟩
  have hN2 : (|C'| + 1) / σ ≤ (W.N : ℝ) := Nat.ceil_le.1 hN
  set δ : ℝ := 1 / (2 * (c.R : ℝ) ^ 2 + 1) with hδd
  obtain ⟨M, T1, hT9, hJ⟩ := J_boundsS ax σ hσ0 hσy (fun p => ((hMono B.toPlaces ax.pl).1 p).2.2.2) (δ := δ)
    (by positivity)
  obtain ⟨Kl, hKl⟩ := ax.a3.l32 M
  obtain ⟨Kk, T2, hKk, hkuz⟩ := ax.a5.kuz
  obtain ⟨Km, T3, hKm, hmass⟩ := hM B W ax
  refine ⟨Kk + Km * |Kl|, max (max T1 T2) (max T3 (Real.exp (1 / σ + 1))), by positivity,
    fun i hi l hl1 hlX f hf => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hi1, hi2⟩, hi3, hiy⟩ := hi
  have hT : 9 ≤ W.T i := hT9.trans hi1
  have hlog : 1 / σ + 1 ≤ W.𝓛 i := (Real.le_log_iff_exp_le (by linarith)).2 hiy
  have hι : W.ι i ≤ σ := by
    unfold TowerWithFamilies.ι
    rw [div_le_iff₀ (by linarith [one_div_pos.2 hσ0])]
    have h1 : σ * (1 / σ + 1) ≤ σ * W.𝓛 i := mul_le_mul_of_nonneg_left hlog hσ0.le
    rw [mul_add, mul_one_div_cancel hσ0.ne', mul_one] at h1
    linarith
  obtain ⟨-, hpoly⟩ := hPoly B c W ax.pl ax.a3
  obtain ⟨-, hChain_first_antitone, -⟩ := hpoly i
  obtain ⟨o₀, hΓ, -, hf₀⟩ := hPoint B c W ax i
  set F : W.Pt i → ℂ := fun z => f z.2 with hFd
  obtain ⟨hn, hlen, hmean, hE₀⟩ := hf₀ F
  have hX := X_one ax i
  have hFl : F ∈ W.Len i l := (hlen l).2 hf
  have hng : W.nrm i 2 F = W.integralLpNorm 2 f := hn 2
  have hn0 : 0 ≤ W.integralLpNorm 2 f :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  set Φ : List (Ptc B) → ℂ := fun cf => W.mean i (fun z => F z * W.Γs i 0 cf z.1) (W.J cf) with hΦd
  have hΦ : ∀ cf, Φ cf = W.placewiseMean i f (W.J cf) := fun cf => by
    simp only [hΦd, hΓ, mul_one]; exact hmean (W.J cf)
  have hΦ0 : Φ [] = ∫ g, f g ∂W.μK := by
    rw [hΦ, show W.J [] = 0 from rfl]
    exact ((hMeanStatement B c W ax.pl ax.a3).2 i l hl1 f hf).2.1
  set Ψ : List (Ptc B) → ℂ := fun cf => if cf = [] ∨ c.R < cf.length then 0 else Φ cf with hΨ
  have hsplit : W.nu c i σ Φ = Φ [] + W.nu c i σ Ψ :=
    nu_split ax i σ Φ Ψ (fun cf h h' => by simp [hΨ, h, h'.not_gt]) (by simp [hΨ])
  set b := |Kl| * W.integralLpNorm 2 f * l ^ (2 * σ) * W.T i with hb
  have hb0 : 0 ≤ b := by positivity
  have hbd : ∀ cf, (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
      ‖Ψ cf‖ ≤ b ∧ (ArtinGalois.A6.rkL cf < 1 → Ψ cf = 0) := by
    intro cf hcf
    simp only [hΨ]
    split_ifs with hd
    · simp [hb0]
    push Not at hd
    constructor
    · obtain ⟨h1, h2, h3⟩ := hJ i hi1 cf hd.2 fun ξ hξ => ⟨(hcf ξ hξ).1, (hcf ξ hξ).2.1⟩
      rw [hΦ]
      refine (((hKl i).2 l hl1 f hf).2 _ h1 (2 * σ) (by linarith) h2).trans ?_
      have he : Real.exp (nsq (sh (W.J cf) ((2 * σ : ℝ) : ℂ)) / 2) ≤ W.T i := by
        rw [← Real.exp_log (show 0 < W.T i by linarith)]
        refine Real.exp_le_exp.2 ?_
        have hδ : 2 * (c.R : ℝ) ^ 2 * δ ≤ 1 := by
          rw [hδd, mul_one_div, div_le_one (by positivity)]
          linarith
        have : 2 * (c.R : ℝ) ^ 2 * δ * W.𝓛 i ≤ 1 * W.𝓛 i :=
          mul_le_mul_of_nonneg_right hδ (by linarith [one_div_pos.2 hσ0])
        unfold TowerWithFamilies.𝓛 at this h3
        linarith
      calc Kl * W.integralLpNorm 2 f * l ^ (2 * σ) * Real.exp (nsq (sh (W.J cf) ((2 * σ : ℝ) : ℂ)) / 2)
          ≤ |Kl| * W.integralLpNorm 2 f * l ^ (2 * σ) * W.T i := by
            refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_abs_self Kl) hn0
        _ = b := rfl
    · intro h
      match cf, hd.1 with
      | ξ :: tl, _ =>
        have := (ax.a4.rank ξ.1).1
        simp [ArtinGalois.A6.rkL] at h
        omega
  have h1 := hmass i hi3 σ hι (by linarith) Ψ b 1 hbd
  have h2 := hkuz i hi2 F (hChain_first_antitone hlX hFl) σ hι hσy
  rw [← hΦd] at h2
  rw [Nat.cast_one, neg_one_mul] at h1
  have hT1 : 1 ≤ W.T i := by linarith
  have hkey : W.T i ^ C' * W.T i * W.X i ^ (-σ) ≤ 1 := by
    rw [TowerWithFamilies.X, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have e : W.T i ^ C' * W.T i = W.T i ^ (C' + 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    rw [e, ← Real.rpow_add (by linarith)]
    refine Real.rpow_le_one_of_one_le_of_nonpos hT1 ?_
    rw [div_le_iff₀ hσ0] at hN2
    have : C' ≤ |C'| := le_abs_self C'
    show C' + 1 + ((2 * W.n + 1 : ℕ) : ℝ) * -σ ≤ 0
    have hWN : (W.N : ℝ) = ((2 * W.n + 1 : ℕ) : ℝ) := rfl
    nlinarith
  have hA : W.X i ^ (-(c.A : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by
    have : (0 : ℝ) ≤ c.A := by positivity
    linarith)
  have hlθ : 1 ≤ l ^ θ := Real.one_le_rpow hl1 hθ.le
  have hl2 : l ^ (2 * σ) ≤ l ^ θ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have hE0' : W.E₀ i F = ∫ g, f g ∂W.μK := hE₀
  calc ‖W.E i (fun z => f z.2) - ∫ g, f g ∂W.μK‖ = ‖(W.E i F - W.nu c i σ Φ) + W.nu c i σ Ψ‖ := by
        rw [hsplit, hΦ0]; congr 1; ring
    _ ≤ Kk * W.X i ^ (-(c.A : ℝ)) * W.nrm i 2 F + Km * W.T i ^ C' * W.X i ^ (-σ) * b :=
        (norm_add_le _ _).trans (add_le_add h2 h1)
    _ = Kk * W.integralLpNorm 2 f * W.X i ^ (-(c.A : ℝ)) +
          Km * |Kl| * W.integralLpNorm 2 f * l ^ (2 * σ) * (W.T i ^ C' * W.T i * W.X i ^ (-σ)) := by
        rw [hb, hng]; ring
    _ ≤ Kk * W.integralLpNorm 2 f * l ^ θ + Km * |Kl| * W.integralLpNorm 2 f * l ^ θ * 1 := by
        gcongr
        · calc W.X i ^ (-(c.A : ℝ)) ≤ 1 := hA
            _ ≤ l ^ θ := hlθ
    _ = (Kk + Km * |Kl|) * l ^ θ * W.integralLpNorm 2 f := by ring

end ArtinGaloisProofs.TraceWeightEstimate
