import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Gluing.ContinuationStep

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators
noncomputable section

theorem glCl_all {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
    {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (h : Setup ρ x D) (hU : Uniq_Cut) (hC : Conv_Cut)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, d.re = d'.re → d = d') :
    ∀ n : ℕ, ∀ b : ℝ, (D.filter fun e => e.re < b).card ≤ n → glCl ρ x D b := by
  intro n
  induction n with
  | zero =>
    intro b hb
    exact glCl_base h hC b (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hb)))
  | succ n ih =>
    intro b hb
    by_cases hex : ∃ e ∈ D, e.re < b
    · obtain ⟨e0, he0, he0b⟩ := hex
      obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image (D.filter fun e => e.re < b) (fun e => e.re)
        ⟨e0, Finset.mem_filter.2 ⟨he0, he0b⟩⟩
      have hd' := Finset.mem_filter.1 hd
      refine glCl_step h hU hC hinj b d hd'.1 hd'.2
        (fun e he heb => hmax e (Finset.mem_filter.2 ⟨he, heb⟩)) (ih d.re ?_)
      have hsub : (D.filter fun e => e.re < d.re) ⊆ (D.filter fun e => e.re < b) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.trans hd'.2⟩
      have hlt : (D.filter fun e => e.re < d.re).card < (D.filter fun e => e.re < b).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hsub]
        exact ⟨d, hd, fun c => lt_irrefl _ (Finset.mem_filter.1 c).2⟩
      omega
    · exact glCl_base h hC b (fun e he her => hex ⟨e, he, her⟩)

theorem gl_glue : Uniq_Cut → Conv_Cut → Glue_Cut := by
  intro hU hC R _ _ G _ _ ρ x D h hinj
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ e ∈ D, e.re < b := by
    refine ⟨∑ e ∈ D, |e.re| + 1, fun e he => ?_⟩
    have h1 := Finset.single_le_sum (f := fun e : ℂ => |e.re|) (fun i _ => abs_nonneg _) he
    have h2 := le_abs_self e.re
    linarith
  obtain ⟨g, s, σ, hL, hH, -, -⟩ := glCl_all h hU hC hinj _ b le_rfl
  refine ⟨g, s, fun e he => hL e he (hb e he), ?_⟩
  have e1 : (D : Set ℂ)ᶜ ∩ glW D b = (D : Set ℂ)ᶜ :=
    Set.inter_eq_left.2 (fun u _ e he h' => absurd h' (not_le.2 (hb e he)))
  have e2 : {e | e ∈ D ∧ e.re < b} = (D : Set ℂ) :=
    Set.ext fun e => ⟨fun h' => h'.1, fun h' => ⟨h', hb e h'⟩⟩
  rw [e1, e2] at hH
  exact hH

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
