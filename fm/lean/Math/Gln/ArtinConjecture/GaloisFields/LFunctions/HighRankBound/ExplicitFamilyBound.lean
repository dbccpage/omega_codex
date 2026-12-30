import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.ConstantArithmetic
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}


theorem fam_final (hAx : W.Ax c) (hyp309 : MeanValueTheory.BasicEstimatesConjunction) (nB : ℕ) {e₁ e₂ : ℝ} (he₂ : 0 ≤ e₂)
    (hdiff : ∀ (κ κ₁ : Kind B), DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
      {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧
        |a.2.re| + |b.2.re| < v.1.re})
    {KA KL ε : ℝ} (hε : 0 < ε)
    (hεn : ε * (((2 * c.A + 1) * c.R) ^ 2 + (2 * c.A + 1) * c.R + 2 * c.A + (nB + 2 * c.A) : ℕ) ≤ 1)
    (hFA : ∀ (γ : ℂ) ξ ξ₁ (x x₁ : ℝ), ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
      pfG W γ ξ ξ₁ = D (sh (chG W ξ) γ) (chG W ξ₁) ∧ ‖pfG W γ ξ ξ₁‖ ≤ KA * W.T i ^ ε)
    (hFL : ∀ a, Tame W c i nB a → (∀ p, W.X i ^ c.A < nm p → a p = 0) → ∀ (α : ℂ) ξ (x : ℝ),
      ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ → x ≤ α.re + 2 * W.ι i → ‖pr a (sh (chG W ξ) α)‖ ≤ KL * W.T i ^ ε ∧
        ‖src W a α ξ‖ ≤ KL * W.T i ^ ε)
    {K₀ K₄ Km : ℝ} (hK₄ : 0 ≤ K₄) (hK₀ : ∀ a, Tame W c i nB a → ∀ p, ‖a p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ))
    (hb41 : ∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ K₄ * (nm p : ℝ) ^ (-c.ϑ))
    (hmB : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ (max K₀ 0 + 2 * K₄ * ((2 * c.A + 1) * c.R : ℕ)) *
      (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a‖ ≤ Km)
    {KM0 C' : ℝ} (hKM0 : 0 ≤ KM0)
    (hMassI : ∀ σ, W.ι i ≤ σ → σ ≤ 2 * c.y → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) →
        ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) → ‖W.nu c i σ Φ‖ ≤ KM0 * W.T i ^ C' * W.X i ^ (-(r : ℝ) * σ) * b)
    {KV : ℝ} (hKV : 0 ≤ KV)
    (hMoveI : ∀ σ σ', W.ι i ≤ σ → σ ≤ σ' → σ' ≤ 2 * c.y → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ σ ≤ ξ.2.re ∧ ξ.2.re ≤ σ') → ‖Φ cf‖ ≤ b) →
      (∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) →
        ContinuousOn (fun s : Fin k → ℂ => Φ (List.ofFn fun a => (π a, s a))) {s | ∀ a, σ ≤ (s a).re ∧ (s a).re ≤ σ'} ∧
        ∀ t : Fin k → ℝ, DifferentiableOn ℂ (fun w : ℂ => Φ (List.ofFn fun a => (π a, w + t a * I)))
          {w | σ < w.re ∧ w.re < σ'}) →
      ‖W.nu c i σ Φ - W.nu c i σ' Φ‖ ≤ KV * W.X i ^ (-(c.A : ℝ)) * b)
    {Kk : ℝ} (hKk : 0 ≤ Kk) (hkk : ∀ α : ℂ, 0 < α.re → α.re ≤ 1 → ‖kk α‖ ≤ Kk / α.re * (1 + α.im ^ 2)⁻¹)
    (hkkd : DifferentiableOn ℂ kk {α | 0 < α.re})
    (he : ArtinGaloisProofs.IdlePieceBound.Env W c i) (he₁ : W.T i ^ e₁ ≤ W.X i ^ c.A)
    (hN1 : 2 + (max C' 0 + 3 * e₂ * c.y) * (2 * c.A + 1) ≤ W.N)
    (hN2 : 2 + (max C' 0 + 3 * e₂ * c.y) * (2 * c.A + 2) ≤ W.N * ((c.A + 3) * c.y))
    {a₀ : B.P → ℂ} {med : List (B.P → ℂ)} {r : ℕ} {lg : Fin r → B.P → ℂ} (hL : Legs W c i nB e₁ a₀ med lg)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hgb : ∀ u : ℂ, 0 ≤ u.re → ‖g u‖ ≤ W.T i) :
    ‖∫ t : ℝ, let u : ℂ := (3 * W.ι i : ℝ) + t * I
      ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ u * kk u * g u *
        main W c i e₂ (c.R < ·) (sh a₀ u) (med.map (sh · u)) fun k => sh (lg k) u‖ ≤
      Kf W.N c.A c.R (((2 * c.A + 1) * c.R) ^ 2 + (2 * c.A + 1) * c.R + 2 * c.A + (nB + 2 * c.A))
        ((2 * c.A + 1) * c.R) Kk c.y KM0 KV Km (max 1 (max KA KL)) := by
  have hApi := hyp309.1
  have hcut := hyp309.2.2.1
  have hy := ArtinGaloisProofs.IdlePieceBound.y_pos (c := c)
  have hyθ := ArtinGaloisProofs.IdlePieceBound.y_eq (c := c)
  have hθ1 := ArtinGaloisProofs.IdlePieceBound.theta_le (c := c)
  have hι := he.hi
  have hιy := he.hy
  have hT1 : 1 ≤ W.T i := by linarith [he.hT]
  have hT0 : 0 < W.T i := by linarith
  have hX1 : 1 ≤ W.X i := one_le_pow₀ hT1
  have hX0 : 0 < W.X i := by linarith
  have hr2 := hL.1
  have hKν1 : 1 ≤ KM0 * W.T i ^ C' + 1 := by have : 0 ≤ KM0 * W.T i ^ C' := by positivity
                                             linarith
  have hmass0 : ∀ σ, W.ι i ≤ σ → σ ≤ 2 * c.y → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf : List (Ptc B), (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) → ‖Φ cf‖ ≤ b) →
        ‖W.nu c i σ Φ‖ ≤ (KM0 * W.T i ^ C' + 1) * b := by
    intro σ h1 h2 Φ b hb
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb [] (by simp))
    have := hMassI σ h1 h2 Φ b 0 (fun cf hcf => ⟨hb cf hcf, fun h => absurd h (Nat.not_lt_zero _)⟩)
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hb0)
  have X₀ := mkNu hAx hApi.2.2.2.2.2.1 hι (by linarith) (by linarith) (hmass0 (W.ι i) le_rfl (by linarith))
  have X₁ := mkNu hAx hApi.2.2.2.2.2.1 (σ := W.ι i + c.y) (by linarith) (by linarith) (by linarith)
    (hmass0 (W.ι i + c.y) (by linarith) (by linarith))
  have hϑ : ∀ x : ℝ, x ≤ W.ι i + c.y → x ≤ c.ϑ / 2 := fun x hx => by linarith
  have H₀ := fun s => integrand_hypotheses_at_family hAx hApi nB hdiff hFA hFL hK₄ hK₀ hb41 hmB he hε.le hL he₁ s
    (x := W.ι i) hι.le (hϑ _ (by linarith))
  have H₁ := fun s => integrand_hypotheses_at_family hAx hApi nB hdiff hFA hFL hK₄ hK₀ hb41 hmB he hε.le hL he₁ s
    (x := W.ι i + c.y) (by linarith) (hϑ _ le_rfl)
  have hY1 : 1 ≤ W.T i ^ e₂ := Real.one_le_rpow hT1 he₂
  have hY0 : 0 < W.T i ^ e₂ := by linarith
  have h4 : 0 < 4 * W.ι i := by linarith
  have h3 : 0 < 3 * c.y := by linarith
  have hkc4 := (continuous_kY_and_norm_le hcut hY0 h4 (by linarith)).1
  have hkc3 := (continuous_kY_and_norm_le hcut hY0 h3 (by linarith)).1
  have hfb := fam_bound (e₂ := e₂) H₀ H₁ X₀ X₁ hKν1 (by positivity)
    (hMoveI (W.ι i) (W.ι i + c.y) le_rfl (by linarith) (by linarith)) hX1 (by positivity)
    (hMassI (W.ι i + c.y) (by linarith) (by linarith)) hcut hY1 hkc4 (by positivity)
    (norm_kY_le hkk hY0 h4 (by linarith)) hkc3 (by positivity) (norm_kY_le hkk hY0 h3 (by linarith))
    hι hιy (by linarith) (by nlinarith) hg hgb hKk hkk hkkd
  refine hfb.trans ?_
  exact final_arith (e₂ := e₂) (C' := C') (KM0 := KM0) (KV := KV) (Km := Km) (Kk := Kk) (KA := KA) (KL := KL)
    (ε := ε) (r := r) (nB := nB) hAx he he₂ hKM0 hKV (H₀ ∅).hKm hKk hε hεn hr2 hN1 hN2

end ArtinGaloisProofs.A6High
