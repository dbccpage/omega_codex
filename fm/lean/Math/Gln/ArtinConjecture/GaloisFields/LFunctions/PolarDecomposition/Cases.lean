import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.SimplePole
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound

variable {Fm : Type} (DD : Fm → Fm → ℂ → ℂ)

structure Hyp (Ω St Zr : Set ℂ) (Fs : Set Fm) (β ρ : ℝ) (l m : List (Fm × ℂ)) : Prop where
  β1 : 1 ≤ β
  ρ0 : 0 ≤ ρ
  stO : IsOpen St
  fl : ∀ a ∈ l, a.1 ∈ Fs
  fm : ∀ b ∈ m, b.1 ∈ Fs
  hol : ∀ a ∈ l, ∀ b ∈ m, ∀ p ∈ Fs, ∀ q ∈ Fs, AnalyticOnNhd ℂ (fun w => DD p q (w + a.2 + b.2)) Ω
  pole : ∀ a ∈ l, ∀ b ∈ m, -(a.2 + b.2) ∈ Ω
  st : ∀ a ∈ l, ∀ a' ∈ l, ∀ b ∈ m, ∀ b' ∈ m, (a'.2 - a.2) + (b'.2 - b.2) ∈ St
  zr : ∀ b ∈ m, ∀ b' ∈ m, b'.2 - b.2 ∈ Zr
  L0 : ∀ p ∈ Fs, ∀ q ∈ Fs, ∀ v ∈ St, ‖DD p q v‖ ≤ β
  L : ∀ p ∈ Fs, ∀ q ∈ Fs, ∀ ζ ∈ Zr, DD p q ζ = 0 → ∀ v ∈ St, ‖DD p q v‖ ≤ β * min 1 ‖v - ζ‖
  cj : ∀ p ∈ Fs, ∀ q ∈ Fs, ∀ ζ ∈ Zr, DD p q ζ = 0 → DD q p (conj ζ) = 0 ∧ conj ζ ∈ Zr
  auxiliaryItem₄ : (∃ a, l = [a]) ∨ ∃ a a', l = [a, a'] ∧ a.1 ≠ a'.1
  shm : (∃ b, m = [b] ∧ ‖DD b.1 b.1 0‖ ≤ ρ) ∨ ∃ b b', m = [b, b'] ∧ b.1 ≠ b'.1 ∧
    (DD b.1 b'.1 (b'.2 - b.2) = 0 ∨ DD b'.1 b.1 (b.2 - b'.2) = 0) ∧ |(b'.2 - b.2).re| ≤ ρ

def Concl (Ω : Set ℂ) (l m : List (Fm × ℂ)) (β ρ : ℝ) : Prop :=
  ∃ z₀ r, Dec Ω (PP DD l m) z₀ r ∧ ‖r‖ ≤ 4 * β ^ 4 * ρ ∧
    (z₀ = 0 ∨ ∃ a ∈ l, ∃ b ∈ m, z₀ = -(a.2 + b.2)) ∧ (r ≠ 0 → ∃ a ∈ l, ∃ b ∈ m, a.1 = b.1)

variable {DD} {Ω St Zr : Set ℂ} {Fs : Set Fm} {β ρ : ℝ} {l m : List (Fm × ℂ)}

theorem small_bd (H : Hyp DD Ω St Zr Fs β ρ l m) {p q : Fm} (hp : p ∈ Fs) (hq : q ∈ Fs)
    {x : ℂ} (hx : x ∈ St) (hz : DD p q x = 0 ∨ (DD q p (-x) = 0 ∧ -x ∈ Zr)) (hre : |x.re| ≤ ρ) :
    ‖DD p q x‖ ≤ 2 * β * ρ := by
  have hβ := H.β1
  have hρ := H.ρ0
  rcases hz with h | ⟨h, hzr⟩
  · calc ‖DD p q x‖ = 0 := by rw [h, norm_zero]
      _ ≤ 2 * β * ρ := by positivity
  · obtain ⟨h1, h2⟩ := H.cj q hq p hp (-x) hzr h
    have := H.L p hp q hq _ h2 h1 x hx
    have e : x - conj (-x) = ((2 * x.re : ℝ) : ℂ) := by
      rw [map_neg, sub_neg_eq_add, Complex.add_conj]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two] at this
    calc ‖DD p q x‖ ≤ β * min 1 (2 * |x.re|) := this
      _ ≤ β * (2 * |x.re|) := by gcongr; exact min_le_right _ _
      _ ≤ 2 * β * ρ := by nlinarith [abs_nonneg x.re]

theorem polarDecomposition_of_analyticOnNhd {N : ℂ → ℂ} (hN : AnalyticOnNhd ℂ N Ω) (hf : ∀ w, PP DD l m w = N w)
    (hK : 0 ≤ 4 * β ^ 4 * ρ) : Concl DD Ω l m β ρ :=
  ⟨0, 0, decomposition_zero_of_analyticOnNhd ∅ hN (fun z _ _ => hf z) 0, by simpa using hK, Or.inl rfl, fun h => absurd rfl h⟩

theorem polarDecomposition_of_one_factor (H : Hyp DD Ω St Zr Fs β ρ l m)
    {a b : Fm × ℂ} (ha : a ∈ l) (hb : b ∈ m) (hab : a.1 = b.1) {R : ℂ → ℂ} (hR : AnalyticOnNhd ℂ R Ω)
    (hf : ∀ w, PP DD l m w = DLx DD a.1 b.1 (w + a.2 + b.2) * R w)
    (hbd : ‖DD a.1 a.1 0 * R (-(a.2 + b.2))‖ ≤ 4 * β ^ 4 * ρ) : Concl DD Ω l m β ρ := by
  have hD : AnalyticOnNhd ℂ (fun w => DD a.1 a.1 (w + (a.2 + b.2))) Ω := by
    have := H.hol a ha b hb a.1 (H.fl a ha) a.1 (H.fl a ha)
    simpa only [add_assoc] using this
  refine ⟨_, _, dec_one DD (f := PP DD l m) ∅ hD hR (H.pole a ha b hb) (fun z _ _ => ?_), hbd,
    Or.inr ⟨a, ha, b, hb, rfl⟩, fun _ => ⟨a, ha, b, hb, hab⟩⟩
  rw [hf z, ← hab, add_assoc]

theorem bd4 (hβ : 1 ≤ β) (hρ : 0 ≤ ρ) {d x y z : ℂ} (hd : ‖d‖ ≤ β) (hx : ‖x‖ ≤ 2 * β * ρ) (hy : ‖y‖ ≤ β)
    (hz : ‖z‖ ≤ β) : ‖d * (x * y * z)‖ ≤ 4 * β ^ 4 * ρ := by
  simp only [norm_mul]
  have h4 : 0 ≤ β ^ 4 * ρ := by positivity
  calc ‖d‖ * (‖x‖ * ‖y‖ * ‖z‖) ≤ β * (2 * β * ρ * β * β) := by gcongr
    _ ≤ 4 * β ^ 4 * ρ := by nlinarith

theorem bd2 (hβ : 1 ≤ β) (hρ : 0 ≤ ρ) {d x : ℂ} (hd : ‖d‖ ≤ β) (hx : ‖x‖ ≤ 2 * β * ρ) :
    ‖d * x‖ ≤ 4 * β ^ 4 * ρ := by
  have := bd4 (y := 1) (z := 1) hβ hρ hd hx (by simpa using hβ) (by simpa using hβ)
  simpa using this

theorem bd1 (hβ : 1 ≤ β) (hρ : 0 ≤ ρ) {d x : ℂ} (hd : ‖d‖ ≤ ρ) (hx : ‖x‖ ≤ β) :
    ‖d * x‖ ≤ 4 * β ^ 4 * ρ := by
  rw [norm_mul]
  have h1 : β ≤ β ^ 4 := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ 4 := pow_le_pow_right₀ hβ (by norm_num)
  calc ‖d‖ * ‖x‖ ≤ ρ * β := by gcongr
    _ ≤ 4 * β ^ 4 * ρ := by nlinarith

theorem polarDecomposition_of_vanishing_factor (H : Hyp DD Ω St Zr Fs β ρ l m)
    {a a' b b' : Fm × ℂ} (ha : a ∈ l) (ha' : a' ∈ l) (hb : b ∈ m) (hb' : b' ∈ m) (e1 : a.1 = b.1) (e2 : a'.1 = b'.1)
    (hf : ∀ w, PP DD l m w = DLx DD a.1 b.1 (w + a.2 + b.2) * DLx DD a'.1 b'.1 (w + a'.2 + b'.2) *
      DD a.1 b'.1 (w + a.2 + b'.2) * DD a'.1 b.1 (w + a'.2 + b.2))
    (hz : DD b'.1 b.1 (b.2 - b'.2) = 0)
    (hsm : ‖DD a.1 b'.1 (-(a.2 + b.2) + a.2 + b'.2)‖ ≤ 2 * β * ρ) : Concl DD Ω l m β ρ := by
  have hβ := H.β1
  have hρ := H.ρ0
  have hD : AnalyticOnNhd ℂ (fun w => DD a.1 a.1 (w + (a.2 + b.2))) Ω := by
    simpa only [add_assoc] using H.hol a ha b hb a.1 (H.fl a ha) a.1 (H.fl a ha)
  have hD' : AnalyticOnNhd ℂ (fun w => DD a'.1 a'.1 (w + (a'.2 + b'.2))) Ω := by
    simpa only [add_assoc] using H.hol a' ha' b' hb' a'.1 (H.fl a' ha') a'.1 (H.fl a' ha')
  have hX := H.hol a ha b' hb' a.1 (H.fl a ha) b'.1 (H.fm b' hb')
  have hY := H.hol a' ha' b hb a'.1 (H.fl a' ha') b.1 (H.fm b hb)
  have hζ : b.2 - b'.2 ∈ Zr := H.zr b' hb' b hb
  have hY0 : (fun w => DD a'.1 b.1 (w + a'.2 + b.2)) (-(a'.2 + b'.2)) = 0 := by
    show DD a'.1 b.1 (-(a'.2 + b'.2) + a'.2 + b.2) = 0
    rw [e2, show -(a'.2 + b'.2) + a'.2 + b.2 = b.2 - b'.2 by ring]; exact hz
  have hdec := dec_two DD (f := PP DD l m) (X := fun w => DD a.1 b'.1 (w + a.2 + b'.2))
    (Y := fun w => DD a'.1 b.1 (w + a'.2 + b.2)) ∅ hD hD' hX hY (H.pole a ha b hb) (H.pole a' ha' b' hb') hY0
    (fun z _ _ => by rw [hf z, e1, e2]; simp only [add_assoc])
  refine ⟨_, _, hdec, ?_, Or.inr ⟨a, ha, b, hb, rfl⟩, fun _ => ⟨a, ha, b, hb, e1⟩⟩
  have hL := H.L b'.1 (H.fm b' hb') b.1 (H.fm b hb) _ hζ hz
  have hmem : (fun w : ℂ => w + a'.2 + b.2) (-(a'.2 + b'.2)) ∈ St := by
    show -(a'.2 + b'.2) + a'.2 + b.2 ∈ St
    rw [show -(a'.2 + b'.2) + a'.2 + b.2 = (a'.2 - a'.2) + (b.2 - b'.2) by ring]
    exact H.st a' ha' a' ha' b' hb' b hb
  have hcont : ContinuousAt (fun w : ℂ => w + a'.2 + b.2) (-(a'.2 + b'.2)) :=
    ((continuous_id.add continuous_const).add continuous_const).continuousAt
  have hloc : ∀ᶠ w in 𝓝 (-(a'.2 + b'.2)),
      ‖(fun w => DD a'.1 b.1 (w + a'.2 + b.2)) w‖ ≤ β * ‖w - -(a'.2 + b'.2)‖ := by
    filter_upwards [hcont.eventually_mem (H.stO.mem_nhds hmem)] with w hw
    have := hL _ hw
    rw [show w + a'.2 + b.2 - (b.2 - b'.2) = w - -(a'.2 + b'.2) by ring] at this
    show ‖DD a'.1 b.1 (w + a'.2 + b.2)‖ ≤ _
    rw [e2]
    calc _ ≤ β * min 1 ‖w - -(a'.2 + b'.2)‖ := this
      _ ≤ _ := by gcongr; exact min_le_right _ _
  have h1 : ‖(fun w => DD a'.1 b.1 (w + a'.2 + b.2)) (-(a.2 + b.2))‖ ≤
      β * min 1 ‖-(a.2 + b.2) - -(a'.2 + b'.2)‖ := by
    show ‖DD a'.1 b.1 (-(a.2 + b.2) + a'.2 + b.2)‖ ≤ _
    have hv : -(a.2 + b.2) + a'.2 + b.2 ∈ St := by
      rw [show -(a.2 + b.2) + a'.2 + b.2 = (a'.2 - a.2) + (b.2 - b.2) by ring]
      exact H.st a ha a' ha' b hb b hb
    have := hL _ hv
    rw [show -(a.2 + b.2) + a'.2 + b.2 - (b.2 - b'.2) = -(a.2 + b.2) - -(a'.2 + b'.2) by ring] at this
    rw [e2]; exact this
  have hds := norm_mul_dslope_le_two_mul (Y := fun w => DD a'.1 b.1 (w + a'.2 + b.2)) (p₁ := -(a.2 + b.2)) (p₂ := -(a'.2 + b'.2))
    (β := β) (by linarith) hY0 hloc h1
  have hd0 : ‖DD a.1 a.1 0‖ ≤ β := by
    have := H.st a ha a ha b hb b hb
    simp only [sub_self, add_zero] at this
    exact H.L0 _ (H.fl a ha) _ (H.fl a ha) _ this
  have hd1 : ‖DD a'.1 a'.1 (-(a.2 + b.2) + (a'.2 + b'.2))‖ ≤ β := by
    rw [show -(a.2 + b.2) + (a'.2 + b'.2) = (a'.2 - a.2) + (b'.2 - b.2) by ring]
    exact H.L0 _ (H.fl a' ha') _ (H.fl a' ha') _ (H.st a ha a' ha' b hb b' hb')
  have hsm' : ‖(fun w => DD a.1 b'.1 (w + a.2 + b'.2)) (-(a.2 + b.2))‖ ≤ 2 * β * ρ := hsm
  rw [show -(a.2 + b.2) + (a'.2 + b'.2) + 1 = -(a.2 + b.2) - -(a'.2 + b'.2) + 1 by ring]
  set s := (-(a.2 + b.2) - -(a'.2 + b'.2) + 1) * dslope (fun w => DD a'.1 b.1 (w + a'.2 + b.2))
    (-(a'.2 + b'.2)) (-(a.2 + b.2)) with hs_def
  rw [show DD a'.1 a'.1 (-(a.2 + b.2) + (a'.2 + b'.2)) * (-(a.2 + b.2) - -(a'.2 + b'.2) + 1) *
      dslope (fun w => DD a'.1 b.1 (w + a'.2 + b.2)) (-(a'.2 + b'.2)) (-(a.2 + b.2)) *
      (fun w => DD a.1 b'.1 (w + a.2 + b'.2)) (-(a.2 + b.2)) =
      DD a'.1 a'.1 (-(a.2 + b.2) + (a'.2 + b'.2)) * s * (fun w => DD a.1 b'.1 (w + a.2 + b'.2)) (-(a.2 + b.2)) by
    rw [hs_def]; ring]
  simp only [norm_mul]
  have hs : ‖s‖ ≤ 2 * β := hds
  have h4 : 0 ≤ β ^ 4 * ρ := by positivity
  calc ‖DD a.1 a.1 0‖ * (‖DD a'.1 a'.1 (-(a.2 + b.2) + (a'.2 + b'.2))‖ * ‖s‖ *
        ‖(fun w => DD a.1 b'.1 (w + a.2 + b'.2)) (-(a.2 + b.2))‖) ≤ β * (β * (2 * β) * (2 * β * ρ)) := by
        gcongr
    _ = 4 * β ^ 4 * ρ := by ring

end ArtinGaloisProofs.ContourPairFactorBound
