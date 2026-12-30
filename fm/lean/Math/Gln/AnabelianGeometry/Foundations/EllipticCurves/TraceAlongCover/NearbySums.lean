import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace LegendreBallCoordinates
variable {l : ℕ} [Fact l.Prime]
def EbC (a : ℂ_[l]) : Prop := ∀ δ < (1 : ℝ), ∀ (p p' : Pt a) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
  (p - p' ∈ NearOriginSubgroup a δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ)
theorem legendre_ball_coord_of (h0 : G0) (hL0 : L0) (hL2 : L2) (h1 : G1) (a : ℂ_[l]) (ha : ‖a‖ = 1) (ha1 : ‖a - 1‖ = 1)
    (h2 : ‖(2 : ℂ_[l])‖ = 1) : EbC a := by
  obtain ⟨D, hD⟩ := h0 ℂ_[l] a inferInstance (by simp) ha.le
  obtain ⟨K, iK, ⟨L⟩⟩ := hL0 0 ℂ_[l] ⟨inferInstance, inferInstance, by simp⟩
  obtain ⟨C, -, hC⟩ := hL2 0 ℂ_[l] ℂ_[l] K D L (RingHom.id _) (fun c => le_rfl)
  have e : C.ι a = a := by rw [hC]; rfl
  have := (h1 ℂ_[l] ℂ_[l] K D C a hD inferInstance h2 (by rw [e]; exact ha) (by rw [e]; exact ha1)).2
  rw [e] at this
  exact this
theorem nonsingular_two_torsion_of_cubic_root {a e : ℂ_[l]} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (he : e * (e - 1) * (e - a) = 0) : (LegendreAffineCurve a).Nonsingular e 0 :=
  APCl.nonsing two_ne_zero ha0 ha1 (by linear_combination -he)
theorem tor_add {a e f : ℂ_[l]} (hef : e ≠ f) (h₁ : (LegendreAffineCurve a).Nonsingular e 0) (h₂ : (LegendreAffineCurve a).Nonsingular f 0)
    (h₃ : (LegendreAffineCurve a).Nonsingular (1 + a - e - f) 0) :
    WeierstrassCurve.Affine.Point.some e 0 h₁ + WeierstrassCurve.Affine.Point.some f 0 h₂ =
      WeierstrassCurve.Affine.Point.some (1 + a - e - f) 0 h₃ := by
  obtain ⟨hs, hnd⟩ := APCl.slope_chord (a := a) (y₁ := (0 : ℂ_[l])) (y₂ := 0) hef
  rw [WeierstrassCurve.Affine.Point.add_some hnd]
  have hs0 : (LegendreAffineCurve a).slope e f 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hef]; simp
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · rw [APCl.addX_eq, hs0]; ring
  · rw [APCl.addY_eq, hs0]; ring
theorem tor_not {a : ℂ_[l]} (hE : EbC a) (ha0 : a ≠ 0) (ha1 : a ≠ 1) {δ : ℝ}
    (hδ : δ < 1) (hδ0 : 0 ≤ δ) {e f g : ℂ_[l]} (he : e * (e - 1) * (e - a) = 0) (hf : f * (f - 1) * (f - a) = 0)
    (hg : g = 1 + a - e - f) (hfg : ‖f - g‖ = 1) (hef : e ≠ f) (hf1 : ‖f‖ ≤ 1) :
    WeierstrassCurve.Affine.Point.some e 0 (nonsingular_two_torsion_of_cubic_root ha0 ha1 he) ∉ NearOriginSubgroup a δ := by
  intro hm
  have hgr : g * (g - 1) * (g - a) = 0 := by
    have key : ∀ x : ℂ_[l], x * (x - 1) * (x - a) = x ^ 3 - (1 + a) * x ^ 2 + a * x := fun x => by ring
    rcases mul_eq_zero.1 he with he' | he'
    · rcases mul_eq_zero.1 he' with he'' | he''
      · subst hg
        rcases mul_eq_zero.1 hf with hf' | hf'
        · rcases mul_eq_zero.1 hf' with hf'' | hf''
          · exact absurd (he''.trans hf''.symm) hef
          · have : f = 1 := by linear_combination hf''
            rw [he'', this]; ring
        · have : f = a := by linear_combination hf'
          rw [he'', this]; ring
      · have he1 : e = 1 := by linear_combination he''
        subst hg
        rcases mul_eq_zero.1 hf with hf' | hf'
        · rcases mul_eq_zero.1 hf' with hf'' | hf''
          · rw [he1, hf'']; ring
          · exact absurd (he1.trans (by linear_combination -hf'')) hef
        · have : f = a := by linear_combination hf'
          rw [he1, this]; ring
    · have hea : e = a := by linear_combination he'
      subst hg
      rcases mul_eq_zero.1 hf with hf' | hf'
      · rcases mul_eq_zero.1 hf' with hf'' | hf''
        · rw [hea, hf'']; ring
        · have : f = 1 := by linear_combination hf''
          rw [hea, this]; ring
      · exact absurd (hea.trans (by linear_combination -hf')) hef
  have hfg' : f ≠ g := by intro h; rw [h, sub_self, norm_zero] at hfg; exact zero_ne_one hfg
  have ns₂ := nonsingular_two_torsion_of_cubic_root ha0 ha1 hf
  have ns₃ := nonsingular_two_torsion_of_cubic_root ha0 ha1 hgr
  have hsum : WeierstrassCurve.Affine.Point.some f 0 ns₂ + WeierstrassCurve.Affine.Point.some g 0 ns₃ =
      WeierstrassCurve.Affine.Point.some e 0 (nonsingular_two_torsion_of_cubic_root ha0 ha1 he) := by
    have h3 : 1 + a - f - g = e := by rw [hg]; ring
    have := tor_add hfg' ns₂ ns₃ (h3 ▸ nonsingular_two_torsion_of_cubic_root ha0 ha1 he)
    rw [this]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, h3, and_self]
  have hneg : -WeierstrassCurve.Affine.Point.some g 0 ns₃ = WeierstrassCurve.Affine.Point.some g 0 ns₃ := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, APCl.negY_eq, neg_zero, and_self]
  have hmem : WeierstrassCurve.Affine.Point.some f 0 ns₂ - WeierstrassCurve.Affine.Point.some g 0 ns₃ ∈ NearOriginSubgroup a δ := by
    rw [sub_eq_add_neg, hneg, hsum]; exact hm
  have := ((hE δ hδ _ _ f 0 g 0 ⟨ns₂, rfl⟩ ⟨ns₃, rfl⟩ hf1 hδ0).1 hmem).1
  rw [hfg] at this; linarith
theorem int_not {a : ℂ_[l]} (hE : EbC a) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hn0 : ‖a‖ = 1) (hn1 : ‖a - 1‖ = 1)
    (h2n : ‖(2 : ℂ_[l])‖ = 1) {δ : ℝ} (hδ : δ < 1) (hδ0 : 0 ≤ δ) {P : Pt a} {x y : ℂ_[l]} (hc : HasAffineCoordinates₂ P x y) (hx : ‖x‖ ≤ 1) :
    P ∉ NearOriginSubgroup a δ := by
  intro hm
  have h2 : P - (-P) ∈ NearOriginSubgroup a δ := by rw [sub_neg_eq_add]; exact add_mem hm hm
  have hy2 := ((hE δ hδ P (-P) x y x (-y) hc (APCl.co_neg hc) hx hδ0).1 h2).2
  have hy : ‖y‖ ≤ δ := by
    rwa [show y - -y = 2 * y by ring, norm_mul, h2n, one_mul] at hy2
  obtain ⟨hns, hP⟩ := hc
  have E := (APCl.eq_iff a x y).1 hns.1
  have hprod : ‖x‖ * ‖x - 1‖ * ‖x - a‖ = ‖y‖ ^ 2 := by
    rw [← norm_mul, ← norm_mul, ← norm_pow, E]; congr 1; ring
  have hy2' : ‖y‖ ^ 2 ≤ δ := by
    calc ‖y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      _ ≤ δ := by nlinarith
  have hx1 : ‖x - 1‖ ≤ 1 := APCl.ns hx APCl.n1
  have hxa : ‖x - a‖ ≤ 1 := APCl.ns hx hn0.le
  have key : ∀ (e : ℂ_[l]) (he : e * (e - 1) * (e - a) = 0), ‖x - e‖ ≤ δ →
      WeierstrassCurve.Affine.Point.some e 0 (nonsingular_two_torsion_of_cubic_root ha0 ha1 he) ∈ NearOriginSubgroup a δ := by
    intro e he hxe
    have hm2 := (hE δ hδ P _ x y e 0 ⟨hns, hP⟩ ⟨nonsingular_two_torsion_of_cubic_root ha0 ha1 he, rfl⟩ hx hδ0).2 ⟨hxe, by rwa [sub_zero]⟩
    have := sub_mem hm hm2
    rwa [sub_sub_cancel] at this
  by_cases h0 : ‖x‖ < 1
  · have e1 : ‖x - 1‖ = 1 := by
      rw [show x - 1 = -1 + x by ring]; exact APCl.unit_add (by simp) h0
    have e2 : ‖x - a‖ = 1 := by
      rw [show x - a = -a + x by ring]; exact APCl.unit_add (by rw [norm_neg]; exact hn0) h0
    rw [e1, e2, mul_one, mul_one] at hprod
    exact tor_not hE ha0 ha1 hδ hδ0 (e := 0) (f := 1) (g := a) (by ring) (by ring) (by ring)
      (by rw [show (1 : ℂ_[l]) - a = -(a - 1) by ring, norm_neg]; exact hn1) zero_ne_one (by simp)
      (key 0 (by ring) (by rw [sub_zero, hprod]; exact hy2'))
  by_cases h1 : ‖x - 1‖ < 1
  · have e1 : ‖x‖ = 1 := by
      rw [show x = 1 + (x - 1) by ring]; exact APCl.unit_add (by simp) h1
    have e2 : ‖x - a‖ = 1 := by
      rw [show x - a = (1 - a) + (x - 1) by ring]
      exact APCl.unit_add (by rw [show (1 : ℂ_[l]) - a = -(a - 1) by ring, norm_neg]; exact hn1) h1
    rw [e1, e2, one_mul, mul_one] at hprod
    exact tor_not hE ha0 ha1 hδ hδ0 (e := 1) (f := 0) (g := a) (by ring) (by ring) (by ring)
      (by rw [zero_sub, norm_neg]; exact hn0) one_ne_zero (by simp)
      (key 1 (by ring) (by rw [hprod]; exact hy2'))
  · have e1 : ‖x‖ = 1 := le_antisymm hx (not_lt.1 h0)
    have e2 : ‖x - 1‖ = 1 := le_antisymm hx1 (not_lt.1 h1)
    rw [e1, e2, one_mul, one_mul] at hprod
    exact tor_not hE ha0 ha1 hδ hδ0 (e := a) (f := 0) (g := 1) (by ring) (by ring) (by ring)
      (by simp) ha0 (by simp)
      (key a (by ring) (by rw [hprod]; exact hy2'))
theorem near_sub {a : ℂ_[l]} (hE : EbC a) {δ : ℝ} (hδ : δ < 1) (hδ0 : 0 ≤ δ) {P P' : Pt a} {x y x' y' X Y : ℂ_[l]}
    (hX : ‖X‖ ≤ 1) (hc : HasAffineCoordinates₂ P x y) (hc' : HasAffineCoordinates₂ P' x' y') (h1 : ‖x - X‖ ≤ δ) (h2 : ‖y - Y‖ ≤ δ) (h1' : ‖x' - X‖ ≤ δ)
    (h2' : ‖y' - Y‖ ≤ δ) : P - P' ∈ NearOriginSubgroup a δ := by
  have hx : ‖x‖ ≤ 1 := by
    rw [show x = X + (x - X) by ring]; exact APCl.na hX (h1.trans hδ.le)
  refine (hE δ hδ P P' x y x' y' hc hc' hx hδ0).2 ⟨?_, ?_⟩
  · rw [show x - x' = (x - X) - (x' - X) by ring]; exact APCl.ns h1 h1'
  · rw [show y - y' = (y - Y) - (y' - Y) by ring]; exact APCl.ns h2 h2'
theorem repl {a : ℂ_[l]} (hE : EbC a) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hn0 : ‖a‖ = 1) (hn1 : ‖a - 1‖ = 1)
    (h2n : ‖(2 : ℂ_[l])‖ = 1) {δ : ℝ} (hδ : δ < 1) (hδ0 : 0 ≤ δ) {ι : Type} (S : Finset ι) (p p' : ι → Pt a)
    {X Y x y : ℂ_[l]} (hX : ‖X‖ ≤ 1) (hc : HasAffineCoordinates₂ (∑ s ∈ S, p s) x y) (hx : ‖x - X‖ ≤ δ) (hy : ‖y - Y‖ ≤ δ)
    (hpp : ∀ s ∈ S, p s - p' s ∈ NearOriginSubgroup a δ) : ∃ x' y', HasAffineCoordinates₂ (∑ s ∈ S, p' s) x' y' ∧ ‖x' - X‖ ≤ δ ∧ ‖y' - Y‖ ≤ δ := by
  have hd : ∑ s ∈ S, p s - ∑ s ∈ S, p' s ∈ NearOriginSubgroup a δ := by
    rw [← Finset.sum_sub_distrib]; exact AddSubgroup.sum_mem _ hpp
  have hx1 : ‖x‖ ≤ 1 := by
    rw [show x = X + (x - X) by ring]; exact APCl.na hX (hx.trans hδ.le)
  by_cases h0 : ∑ s ∈ S, p' s = 0
  · rw [h0, sub_zero] at hd
    exact absurd hd (int_not hE ha0 ha1 hn0 hn1 h2n hδ hδ0 hc hx1)
  obtain ⟨x', y', h', hq⟩ : ∃ x' y' h', ∑ s ∈ S, p' s = WeierstrassCurve.Affine.Point.some x' y' h' := by
    rcases hq : ∑ s ∈ S, p' s with _ | ⟨x', y', h'⟩
    · exact absurd hq h0
    · exact ⟨x', y', h', rfl⟩
  have hcl := (hE δ hδ _ _ x y x' y' hc ⟨h', hq⟩ hx1 hδ0).1 hd
  refine ⟨x', y', ⟨h', hq⟩, ?_, ?_⟩
  · rw [show x' - X = (x - X) - (x - x') by ring]; exact APCl.ns hx hcl.1
  · rw [show y' - Y = (y - Y) - (y - y') by ring]; exact APCl.ns hy hcl.2
end LegendreBallCoordinates
end PadicSections.G.LocalCurveModels
