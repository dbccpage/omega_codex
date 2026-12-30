import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.FiniteFieldRoots
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_ringHom_norm_pow_approximating (hLR0 : TiltOfIsometryIsRingHom) {l : ℕ} [Fact l.Prime] {Ω κ B : Type} [Field Ω] [Field κ] [NormedField B]
    [Algebra κ B] (b : ConstantFieldWithResidueMap l Ω κ) {ρ : ℝ} (sh : B → ℂ_[l]) (fl : ℂ_[l] → B) (htt : NormedTilt b ρ B sh fl) [CharP B l]
    (hρl : (l : ℝ)⁻¹ ≤ ρ) (hρ1 : ρ < 1) (σ : Au l) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (m : ℕ) :
    ∃ T : B →+* B, (∀ x, ‖T x‖ = ‖x‖ ^ l ^ m) ∧ ∀ x, ‖x‖ ≤ 1 → ‖T x - fl (σ (sh x) ^ l ^ m)‖ ≤ ρ := by
  obtain ⟨T0, hT0n, hT0a⟩ := hLR0 l Ω κ B b ρ sh fl htt inferInstance hρl hρ1 σ hσ
  obtain ⟨⟨hUl, -, hNsh, hNfl, -⟩, hiv1, hiv2⟩ := htt
  have _u : IsUltrametricDist B := hUl.1
  have hl : l.Prime := Fact.out
  have hρ0 : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast hl.pos)) hρl
  have hq0 : l ^ m ≠ 0 := (pow_pos hl.pos m).ne'
  refine ⟨(iterateFrobenius B l m).comp T0, fun x => ?_, fun x hx => ?_⟩
  · simp only [RingHom.comp_apply, iterateFrobenius_def, norm_pow, hT0n]
  · simp only [RingHom.comp_apply, iterateFrobenius_def]
    have hsx : ‖σ (sh x)‖ ≤ 1 := by rw [hσ, (hiv1 x).1]; exact hx
    have e : T0 x ^ l ^ m - fl (σ (sh x) ^ l ^ m) = (T0 x - fl (σ (sh x))) ^ l ^ m +
        (fl (σ (sh x)) ^ l ^ m - fl (σ (sh x) ^ l ^ m)) := by rw [sub_pow_char_pow]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) ((hT0a x hx).trans hρ1.le) hq0).trans (hT0a x hx)
    · rw [← norm_neg, neg_sub]
      exact approximateHom_norm_map_pow_sub_le hNfl hρ1.le hsx (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hsx) _

theorem map_algebraMap_eq_of_pow_sq_eq_self (hM0 : M0) {l : ℕ} [Fact l.Prime] {Ω κ B : Type} [Field Ω] [Field κ] [NormedField B]
    [Algebra κ B] (b : ConstantFieldWithResidueMap l Ω κ) {ρ : ℝ} (sh : B → ℂ_[l]) (fl : ℂ_[l] → B) (htt : NormedTilt b ρ B sh fl)
    (hρ1 : ρ < 1) (θ : ℂ_[l] → ℂ_[l]) (hfix : ∀ c : ℂ_[l], c ^ l ^ 2 = c → θ c = c) (T : B →+* B)
    (hTa : ∀ x, ‖x‖ ≤ 1 → ‖T x - fl (θ (sh x))‖ ≤ ρ) :
    ∀ c : κ, c ^ l ^ 2 = c → T (algebraMap κ B c) = algebraMap κ B c := by
  intro c hc
  obtain ⟨hch, hκac, hFb⟩ := residue_field_alg_closure_of hM0 l Ω κ b
  obtain ⟨⟨hUl, -, -, -, hred⟩, hiv1, -⟩ := htt
  have _u : IsUltrametricDist B := hUl.1
  have hl : l.Prime := Fact.out
  have hl2 : 2 ≤ l := hl.two_le
  have h4 : 4 ≤ l ^ 2 := by nlinarith
  obtain ⟨c', hc'j, hc'r⟩ := exists_teichmuller_lift b c hc
  have hc'q : c' ^ (l ^ 2 - 2 + 2) = c' := by
    rw [show l ^ 2 - 2 + 2 = l ^ 2 by omega]
    apply Subtype.ext
    apply b.j.injective
    push_cast; rw [map_pow]; exact hc'j
  have hnd : ¬ l ∣ l ^ 2 - 2 + 1 := by
    intro h
    have h1 : l ∣ l ^ 2 := dvd_pow_self l two_ne_zero
    have h2 : l ^ 2 - 2 + 1 = l ^ 2 - 1 := by omega
    rw [h2] at h
    have := (Nat.dvd_sub h1 h)
    rw [show l ^ 2 - (l ^ 2 - 1) = 1 by omega] at this
    exact hl.one_lt.ne' (Nat.dvd_one.1 this)
  have hsh : sh (algebraMap κ B c) = b.j c' := by
    rw [← hc'r]; exact (hred c').2 _ hc'q hnd
  have hcn : ‖algebraMap κ B c‖ ≤ 1 := by
    by_contra h
    push Not at h
    have e : ‖algebraMap κ B c‖ ^ l ^ 2 = ‖algebraMap κ B c‖ := by rw [← norm_pow, ← map_pow, hc]
    have := pow_le_pow_right₀ h.le (show 2 ≤ l ^ 2 by nlinarith)
    nlinarith
  have h1 := hTa _ hcn
  rw [hsh, hfix _ hc'j, ← hsh] at h1
  have h2 := (hiv1 (algebraMap κ B c)).2 hcn
  have h3 : ‖T (algebraMap κ B c) - algebraMap κ B c‖ < 1 := by
    have e : T (algebraMap κ B c) - algebraMap κ B c = (T (algebraMap κ B c) - fl (sh (algebraMap κ B c))) +
        (fl (sh (algebraMap κ B c)) - algebraMap κ B c) := by ring
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt h1 hρ1)
      (lt_of_le_of_lt h2 hρ1))
  obtain ⟨d, hd⟩ := exists_eq_algebraMap_of_pow_sq_eq_self (κ := κ) (l := l) (u := T (algebraMap κ B c)) (by rw [← map_pow, ← map_pow, hc])
  rw [hd]
  by_contra hne
  have hne' : d - c ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
  obtain ⟨N, hN, hdN⟩ := exists_pow_eq_self_of_isIntegral (d - c) (hFb (d - c))
  have := norm_eq_one_of_pow_eq_self (algebraMap κ B (d - c)) (fun h => hne' ((map_eq_zero_iff _ (algebraMap κ B).injective).1 h))
    N hN (by rw [← map_pow, hdN])
  rw [map_sub, ← hd] at this
  exact absurd h3 (by rw [this]; exact lt_irrefl 1)

end PadicSections.G.LocalCurveModels
