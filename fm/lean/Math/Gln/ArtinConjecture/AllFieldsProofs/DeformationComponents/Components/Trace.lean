import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Roots
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5b_trace : ST.frobeniusTraceSizeNearPoint (p := p) := by
  intro C 𝒦 _ w E X ρ P k hP x₀ γ i₀ c hγ hc hsum
  obtain ⟨-, hdeg, hroots⟩ := hP
  have hcoef : ∀ (x : X.Pt) (α : Fin (2 * C.b + 1) → PadicAlgCl p),
      P.map x.f = ∏ i, (Polynomial.X - Polynomial.C ((p : PadicAlgCl p) ^ k * α i)) →
      x.f (P.coeff (C.N - 1)) = -((p : PadicAlgCl p) ^ k * ∑ i, α i) := by
    intro x α h
    rw [← Polynomial.coeff_map, h, Finset.mul_sum]
    have := Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (2 * C.b + 1)))
      (fun i => (p : PadicAlgCl p) ^ k * α i) (by simp)
    simpa using this
  have hmono : ∀ a b : PadicAlgCl p, ‖a‖ ≤ ‖b‖ → rsize C 𝒦 w a ≤ rsize C 𝒦 w b := by
    intro a b h
    exact div_le_div_of_nonneg_right h (zpow_nonneg (Nat.cast_nonneg p) _)
  rcases eq_or_ne (γ i₀) 0 with h0 | h0
  · refine ⟨1, one_pos, fun y _ => ?_⟩
    obtain ⟨α, hα, -⟩ := hroots y
    exact ⟨α, hα, i₀, hc.trans_le (hmono _ _ (by simp [h0]))⟩
  obtain ⟨β, hβ, hPβ⟩ := hroots x₀
  obtain ⟨σ, hσ⟩ := l5_roots 𝒦 (pt ρ x₀) γ β hγ hβ
  have hβsum : ∑ i, β i = ∑ i, γ i := by
    simp_rw [hσ]
    exact Equiv.sum_comp σ γ
  have hpk : ((p : PadicAlgCl p) ^ k) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hx₀ : ‖x₀.f (P.coeff (C.N - 1))‖ = ‖(p : PadicAlgCl p) ^ k‖ * ‖γ i₀‖ := by
    rw [hcoef x₀ β hPβ, norm_neg, norm_mul, hβsum, hsum]
  refine ⟨_, mul_pos (norm_pos_iff.2 hpk) (norm_pos_iff.2 h0), fun y hy => ?_⟩
  obtain ⟨α, hα, hPα⟩ := hroots y
  have hd := hy (P.coeff (C.N - 1))
  rw [← hx₀] at hd
  have heq : ‖y.f (P.coeff (C.N - 1))‖ = ‖x₀.f (P.coeff (C.N - 1))‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd.ne
    rw [sub_add_cancel, max_eq_right hd.le] at this
    exact this
  rw [hcoef y α hPα, hx₀, norm_neg, norm_mul] at heq
  have hS : ‖∑ i, α i‖ = ‖γ i₀‖ := mul_left_cancel₀ (norm_ne_zero_iff.2 hpk) heq
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := (Finset.univ : Finset (Fin (2 * C.b + 1)))) Finset.univ_nonempty α
  exact ⟨α, hα, i, hc.trans_le (hmono _ _ (hS ▸ hi))⟩

end ArtinAllFieldsProofs.CrystallinePath
