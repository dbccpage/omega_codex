import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedHilbert90.Conjugation
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.IntegralLangHilbertNinety

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k}
  (Q : ArtinGalois.EllipticWhittakerLocal.QL G)

theorem norm_add_le_one_of_le_one {x y : Q.x.K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_one_of_le_one {x y : Q.x.K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact norm_add_le_one_of_le_one Q hx (by rwa [norm_neg])

theorem nmul_le {x y : Q.x.K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem two_le : ‖(2 : Q.x.K)‖ ≤ 1 := by
  rw [show (2 : Q.x.K) = 1 + 1 by norm_num]; exact norm_add_le_one_of_le_one Q (by simp) (by simp)

theorem key_ex (H : ∀ θ : Q.x.K, ‖θ‖ ≤ 1 → ‖θ - Q.σ θ‖ < 1) (r : Q.x.K) (hr : ‖r‖ ≤ 1) :
    ∃ b : Q.y.K, ‖b‖ ≤ 1 ∧ ‖(if ‖(2 : Q.x.K)‖ < 1 then r ^ 2 else r) - Q.e.f b‖ < 1 := by
  have hs := sig_le Q hr
  have hd := H r hr
  by_cases h2 : ‖(2 : Q.x.K)‖ < 1
  · rw [if_pos h2]
    obtain ⟨b, hb⟩ := exists_embedding_eq_of_conjugation_fixed Q (z := r * Q.σ r) (by rw [map_mul, sig_sig, mul_comm])
    have hy : ‖r * Q.σ r‖ ≤ 1 := nmul_le Q hr hs
    refine ⟨b, norm_le_one_of_norm_embedding_le_one Q (by rw [hb]; exact hy), ?_⟩
    rw [hb, show r ^ 2 - r * Q.σ r = r * (r - Q.σ r) by ring, norm_mul]
    calc ‖r‖ * ‖r - Q.σ r‖ ≤ 1 * ‖r - Q.σ r‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hd
  · rw [if_neg h2]
    have h21 : ‖(2 : Q.x.K)‖ = 1 := le_antisymm (two_le Q) (not_lt.1 h2)
    have h20 : (2 : Q.x.K) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h21; exact zero_ne_one h21
    have hσ2 : Q.σ 2 = 2 := map_ofNat _ 2
    obtain ⟨b, hb⟩ := exists_embedding_eq_of_conjugation_fixed Q (z := (r + Q.σ r) / 2) (by rw [map_div₀, map_add, sig_sig, hσ2, add_comm])
    have hy : ‖(r + Q.σ r) / 2‖ ≤ 1 := by rw [norm_div, h21, div_one]; exact norm_add_le_one_of_le_one Q hr hs
    refine ⟨b, norm_le_one_of_norm_embedding_le_one Q (by rw [hb]; exact hy), ?_⟩
    rw [hb, show r - (r + Q.σ r) / 2 = (r - Q.σ r) / 2 by field_simp; ring, norm_div, h21, div_one]
    exact hd

theorem key_inj (r₁ r₂ : Q.x.K) (h₁ : ‖r₁‖ ≤ 1) (h₂ : ‖r₂‖ ≤ 1)
    (h : ‖(if ‖(2 : Q.x.K)‖ < 1 then r₁ ^ 2 else r₁) - (if ‖(2 : Q.x.K)‖ < 1 then r₂ ^ 2 else r₂)‖ < 1) :
    ‖r₁ - r₂‖ < 1 := by
  by_cases h2 : ‖(2 : Q.x.K)‖ < 1
  · rw [if_pos h2, if_pos h2] at h
    have e : (r₁ - r₂) ^ 2 = (r₁ ^ 2 - r₂ ^ 2) + (-(2 * r₂ * (r₁ - r₂))) := by ring
    have hb : ‖-(2 * r₂ * (r₁ - r₂))‖ < 1 := by
      rw [norm_neg, norm_mul, norm_mul]
      have := norm_sub_le_one_of_le_one Q h₁ h₂
      calc ‖(2 : Q.x.K)‖ * ‖r₂‖ * ‖r₁ - r₂‖ ≤ ‖(2 : Q.x.K)‖ * 1 * 1 := by gcongr
        _ < 1 := by rw [mul_one, mul_one]; exact h2
    have hsq : ‖(r₁ - r₂) ^ 2‖ < 1 := by
      rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h hb)
    rw [norm_pow] at hsq
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
  · rw [if_neg h2, if_neg h2] at h; exact h

theorem exists_theta : ∃ θ : Q.x.K, ‖θ‖ ≤ 1 ∧ ‖θ - Q.σ θ‖ = 1 := by
  classical
  by_contra hno
  push Not at hno
  have H : ∀ θ : Q.x.K, ‖θ‖ ≤ 1 → ‖θ - Q.σ θ‖ < 1 := fun θ hθ =>
    lt_of_le_of_ne (norm_sub_le_one_of_le_one Q hθ (sig_le Q hθ)) (hno θ hθ)
  obtain ⟨Rw, hcw, hw1, hw2, -⟩ := SymplecticTransfer.exists_reps (F := k) Q.w
  obtain ⟨Rv, hcv, -, hv2, hv3⟩ := SymplecticTransfer.exists_reps (F := F) Q.v
  let key : Q.x.K → Q.x.K := fun r => if ‖(2 : Q.x.K)‖ < 1 then r ^ 2 else r
  have hk : ∀ r ∈ Rw, ∃ ρ ∈ Rv, ∃ b : Q.y.K, ‖b - ρ‖ < 1 ∧ ‖key r - Q.e.f b‖ < 1 := by
    intro r hr
    obtain ⟨b, hb1, hb2⟩ := key_ex Q H r (hw1 r hr)
    obtain ⟨ρ, hρ, hρ2⟩ := hv3 b hb1
    exact ⟨ρ, hρ, b, hρ2, hb2⟩
  let g : Q.x.K → Q.y.K := fun r => if h : r ∈ Rw then (hk r h).choose else 0
  have hg : ∀ r (h : r ∈ Rw), g r = (hk r h).choose := fun r h => dif_pos h
  have hle : Rw.card ≤ Rv.card := by
    refine Finset.card_le_card_of_injOn g (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ he => ?_)
    · rw [hg r hr]; exact (hk r hr).choose_spec.1
    · have s1 := (hk r₁ hr₁).choose_spec.2
      have s2 := (hk r₂ hr₂).choose_spec.2
      rw [← hg r₁ hr₁] at s1
      rw [← hg r₂ hr₂, ← he] at s2
      obtain ⟨b₁, hb₁, hk₁⟩ := s1
      obtain ⟨b₂, hb₂, hk₂⟩ := s2
      have hbb : ‖b₁ - b₂‖ < 1 := by
        have : b₁ - b₂ = (b₁ - g r₁) + (-(b₂ - g r₁)) := by ring
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hb₁ (by rwa [norm_neg]))
      have hff : ‖Q.e.f b₁ - Q.e.f b₂‖ < 1 := by rw [← map_sub]; exact norm_embedding_lt_one Q hbb
      have hkk : ‖key r₁ - key r₂‖ < 1 := by
        have : key r₁ - key r₂ = (key r₁ - Q.e.f b₁) + ((Q.e.f b₁ - Q.e.f b₂) + (-(key r₂ - Q.e.f b₂))) := by ring
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hk₁ ?_)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hff (by rwa [norm_neg]))
      exact hw2 r₁ hr₁ r₂ hr₂ (key_inj Q r₁ r₂ (hw1 r₁ hr₁) (hw1 r₂ hr₂) hkk)
  have hq : (Ideal.absNorm Q.w.asIdeal : ℝ) = (Ideal.absNorm Q.v.asIdeal : ℝ) ^ 2 := by
    have := Q.inert
    exact_mod_cast this
  have h2 := SymplecticTransfer.two_le_residueCard₃ (F := F) Q.v
  have hcw' : (Rw.card : ℝ) = (Ideal.absNorm Q.v.asIdeal : ℝ) ^ 2 := by rw [hcw, ← hq]; rfl
  have hcv' : (Rv.card : ℝ) = (Ideal.absNorm Q.v.asIdeal : ℝ) := by rw [hcv]; rfl
  have hle' : (Rw.card : ℝ) ≤ Rv.card := by exact_mod_cast hle
  rw [hcw', hcv'] at hle'
  have h2' : (2 : ℝ) ≤ (Ideal.absNorm Q.v.asIdeal : ℝ) := h2
  nlinarith

end ArtinGaloisProofs.IntegralLangHilbertNinety
