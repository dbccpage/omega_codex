import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.UnramifiedPeriods
namespace ArtinSoluble.C
open PadicHodge P P.DeRhamPeriods₂.HolExp
variable {p : ℕ} [Fact p.Prime] (z : Roots p) {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} {s : Γ p} {j : ℕ} {σ : Type} [Fintype σ]
  {π : Γ p → σ → ℤ_[p]} (hp : p ≠ 2) (hH : IsOpen (H : Set (Γ p))) (hχ : P.IsChar H χ) (hπ : P.IsHom H π) (unr : ∀ g ∈ H, PadicHodge.Deg g 0 0 → π g = 0)
include hp hH hχ hπ unr

omit hp in
theorem wt_mul_unr (ξ : Chars p σ) : P.wt (χ * along π ξ) s = P.wt χ s := by
  classical
  rw [wt_mul hH hχ (char_along hπ ξ), wt_along hH hπ, add_eq_left]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (P.IsHom.hasWt_unram (l := fun g => algebraMap ℚ_[p] _ (π g i))
    ⟨fun a x b y => by simp [hπ.1 a x b y], ((continuous_algebraMap ℚ_[p] (Qp p)).comp
      (continuous_apply (A := fun _ : σ => ℤ_[p]) i).subtype_val).comp_continuousOn hπ.2⟩ hH fun g m d => by simp [unr g m d]).wtHom_eq

theorem bd_exp (w : P.wt χ s = j + 1) : ∃ f : Γ p → Chars p σ → ℂ_[p], (∀ g, f g ∈ bd p σ) ∧
    ∀ ξ, ∃ c Ω, IsExpAt z H (χ * along π ξ) s c Ω ∧ ∀ g ∈ H, toPadicComplex₂ (c g) / Ω = f g ξ := by
  obtain ⟨f, m, e⟩ := UnramifiedPeriods₂.exists_poles hH hχ hπ unr w
  refine ⟨_, fun g => bd_mul (m g) (bd_const (DeRhamPeriods₂.omC z ^ (j + 1))⁻¹), fun ξ => ?_⟩
  obtain ⟨b, c, Ω, Q, v⟩ := e ξ
  exact ⟨c, Ω * DeRhamPeriods₂.omC z ^ (j + 1), (DeRhamPeriods₂.isExpAt_iff z).2 ⟨j + 1, b, by rw [wt_mul_unr hH hχ hπ unr, w, Nat.cast_succ],
    by rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (DeRhamPeriods₂.omC_ne_zero z))]⟩, fun g m => by rw [← div_div, v g m, div_eq_mul_inv]⟩

theorem bd_expStar (w : P.wt χ s = -j) {c : Chars p σ → Γ p → Qp p} (hc : IsFamily H π (P.ofChar χ) c) :
    (fun ξ => expStar z (χ * along π ξ) s (c ξ)) ∈ bd p σ := by
  obtain ⟨E⟩ := DeRhamPeriods₂.nonempty_chart hH
  obtain ⟨u, pair⟩ := E.pair_exp z hp s
  obtain ⟨n, γ, a, iw, e⟩ := TatePairingIwasawaCycle.exists_cycle E hχ hπ hc u
  obtain ⟨f, m, v⟩ := bd_exp (s := s) (j := j) z hp hH (DeRhamPeriods₂.char_div PadicPeriodWeights.isChar_eps hχ) (TatePairingIwasawaCycle.hom_neg hπ) (fun g m d => by simp [unr g m d])
    (by rw [DeRhamPeriods₂.wt_epsL_div hH hχ, w]; ring)
  convert bd_sum (s := .univ) fun i => bd_mul (bd_of_iwasawa (iw i)) (m (γ i)) using 2 with ξ
  have ch := DeRhamPeriods₂.char_mul hχ (TatePairingIwasawaCycle.char_along hπ ξ)
  obtain ⟨k, Ω, x, v⟩ := v ξ
  rw [TatePairingIwasawaCycle.cyclotomic_div_mul_along_neg] at x
  rw [pair _ k Ω ch x _ (TatePairingIwasawaCycle.family_mem hc ξ), ← e ξ k (x.mem z hp hH (DeRhamPeriods₂.char_div PadicPeriodWeights.isChar_eps ch))]
  simp only [map_sum, map_mul, Finset.sum_div, mul_div_assoc, v _ (γ _).2]

end ArtinSoluble.C
