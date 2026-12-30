import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.AnalyticContinuation.Comparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PlaneCovering.ConvexSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PlaneCovering.SectionUniqueness

namespace AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
noncomputable section

theorem gl_all (D : Finset ℂ) (Q : ℝ → Prop) (h0 : ∀ b : ℝ, (∀ e ∈ D, ¬ e.re < b) → Q b)
    (h1 : ∀ (b : ℝ) (d : ℂ), d ∈ D → d.re < b → (∀ e ∈ D, e.re < b → e.re ≤ d.re) → Q d.re → Q b) :
    ∀ n : ℕ, ∀ b : ℝ, (D.filter fun e => e.re < b).card ≤ n → Q b := by
  intro n
  induction n with
  | zero =>
    intro b hb
    exact h0 b (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hb)))
  | succ n ih =>
    intro b hb
    by_cases hex : ∃ e ∈ D, e.re < b
    · obtain ⟨e0, he0, he0b⟩ := hex
      obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image (D.filter fun e => e.re < b) (fun e => e.re)
        ⟨e0, Finset.mem_filter.2 ⟨he0, he0b⟩⟩
      have hd' := Finset.mem_filter.1 hd
      refine h1 b d hd'.1 hd'.2 (fun e he heb => hmax e (Finset.mem_filter.2 ⟨he, heb⟩)) (ih d.re ?_)
      have hsub : (D.filter fun e => e.re < d.re) ⊆ (D.filter fun e => e.re < b) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.trans hd'.2⟩
      have hlt : (D.filter fun e => e.re < d.re).card < (D.filter fun e => e.re < b).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hsub]
        exact ⟨d, hd, fun c => lt_irrefl _ (Finset.mem_filter.1 c).2⟩
      omega
    · exact h0 b (fun e he her => hex ⟨e, he, her⟩)

theorem gl_big (D : Finset ℂ) : ∃ T : ℝ, 0 < T ∧ ∀ e ∈ D, (e.re < T ∧ -T < e.re) ∧ (e.im < T ∧ -T < e.im) := by
  refine ⟨∑ e ∈ D, ‖e‖ + 1, by positivity, fun e he => ?_⟩
  have h1 := Finset.single_le_sum (f := fun e : ℂ => ‖e‖) (fun i _ => norm_nonneg _) he
  have h2 := abs_le.1 (Complex.abs_re_le_norm e)
  have h3 := abs_le.1 (Complex.abs_im_le_norm e)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem gl_glue : AbsoluteGrothendieck.PuncturedLineGroup.Glue_Cut := by
  intro R _ _ G _ _ ρ x D h hinj
  have hU := Cv.section_unique_on_preconnected
  have hC := Cv.exists_section_over_convex_open
  obtain ⟨T, hT0, hT⟩ := gl_big D
  have hUD : ∀ u : ℂ, T < u.im → u ∉ D := fun u hu c => lt_asymm hu (hT u c).2.1
  have hBD : ∀ u : ℂ, u.im < -T → u ∉ D := fun u hu c => lt_asymm hu (hT u c).2.2
  have hL : ∀ u : ℂ, u.re < -T → u ∈ glL D (-T) := fun u hu e he =>
    ⟨fun c => absurd c (lt_asymm (hT e he).1.2), fun _ => hu.trans (hT e he).1.2⟩
  have j1 : T < T + 1 := by linarith
  have j2 : -T - 1 < -T := by linarith
  obtain ⟨P, hP⟩ := h.ex ⟨-T - 1, 0⟩ (glL_avoid D _ _ (hL _ j2))
  obtain ⟨σ, hσ, -⟩ := hC _ _ ρ x D h (glL D (-T)) P (leftHalfPlane_isOpen_and_convex D _).1 (leftHalfPlane_isOpen_and_convex D _).2 (glL_avoid D _)
    (by rw [hP]; exact hL _ j2)
  have p1 : σ ⟨-T - 1, T + 1⟩ x = ⟨-T - 1, T + 1⟩ := hσ.1 _ (hL _ j2)
  have p2 : σ ⟨-T - 1, -T - 1⟩ x = ⟨-T - 1, -T - 1⟩ := hσ.1 _ (hL _ j2)
  obtain ⟨sT, hsT, q1⟩ := hC _ _ ρ x D h {u : ℂ | T < u.im} (σ ⟨-T - 1, T + 1⟩)
    (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt T) hUD (by rw [p1]; exact j1)
  obtain ⟨sB, hsB, q2⟩ := hC _ _ ρ x D h {u : ℂ | u.im < -T} (σ ⟨-T - 1, -T - 1⟩)
    (isOpen_lt Complex.continuous_im continuous_const) (convex_halfSpace_im_lt (-T)) hBD (by rw [p2]; exact j2)
  rw [p1] at q1
  rw [p2] at q2
  have F1 := hU _ _ ρ x D h (glL D (-T) ∩ {u : ℂ | T < u.im}) σ sT ⟨-T - 1, T + 1⟩
    ((leftHalfPlane_isOpen_and_convex D _).2.inter (convex_halfSpace_im_gt T)).isPreconnected (fun u hu => hUD u hu.2)
    (sec_mono hσ Set.inter_subset_left) (sec_mono hsT Set.inter_subset_right) ⟨hL _ j2, j1⟩ q1.symm
  have F2 := hU _ _ ρ x D h (glL D (-T) ∩ {u : ℂ | u.im < -T}) σ sB ⟨-T - 1, -T - 1⟩
    ((leftHalfPlane_isOpen_and_convex D _).2.inter (convex_halfSpace_im_lt (-T))).isPreconnected (fun u hu => hBD u hu.2)
    (sec_mono hσ Set.inter_subset_left) (sec_mono hsB Set.inter_subset_right) ⟨hL _ j2, j2⟩ q2.symm
  have base : ∀ b : ℝ, (∀ e ∈ D, ¬ e.re < b) → glCm ρ x D T sT sB b := by
    intro b hno
    have hWL : ∀ u ∈ glW D b, u ∈ glL D (-T) := fun u hu e he =>
      ⟨fun c => absurd c (lt_asymm (hT e he).1.2), fun _ => hu e he (not_lt.1 (hno e he))⟩
    have hLL : glL D b ⊆ glL D (-T) := fun u hu => hWL u fun e he => (hu e he).2
    refine ⟨fun _ => 1, σ, σ, [], ⟨fun e he c => absurd c (hno e he),
      ⟨fun u hu => hσ.1 u (hWL u hu.2), fun u0 hu0 => ?_⟩, sec_mono hσ hLL, fun u _ => rfl⟩, List.nodup_nil,
      fun e => ⟨fun c => absurd c List.not_mem_nil, fun c => absurd c.2 (hno e c.1)⟩,
      fun u hu hi => F1 u ⟨hLL hu, hi⟩, fun u hu hi => rel_one ρ (F2 u ⟨hLL hu, hi⟩)⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (leftHalfPlane_isOpen_and_convex D (-T)).1 u0 (hWL u0 hu0.2)
    exact ⟨ε, σ, hε, sec_mono hσ hb, fun u _ _ => ⟨1, one_mem _, rel_one ρ rfl⟩⟩
  obtain ⟨g, s, τ, l, ⟨hLp, hH, hτ, -⟩, hn, hl, hup, hdn⟩ := gl_all D (glCm ρ x D T sT sB) base
    (gl_cm_step h hU hC hinj T sT sB (fun e he => (hT e he).2) hsT hsB) _ T le_rfl
  have hb : ∀ e ∈ D, e.re < T := fun e he => (hT e he).1.1
  have e1 : (D : Set ℂ)ᶜ ∩ glW D T = (D : Set ℂ)ᶜ :=
    Set.inter_eq_left.2 (fun u _ e he h' => absurd h' (not_le.2 (hb e he)))
  have e2 : {e | e ∈ D ∧ e.re < T} = (D : Set ℂ) :=
    Set.ext fun e => ⟨fun h' => h'.1, fun h' => ⟨h', hb e h'⟩⟩
  rw [e1, e2] at hH
  have hR : ∀ u : ℂ, T < u.re → u ∈ glL D T := fun u hu e he =>
    ⟨fun c => c.trans hu, fun c => absurd (hb e he) (not_lt.2 c)⟩
  exact ⟨l, g, s, hn, fun d => (hl d).trans ⟨fun c => c.1, fun c => ⟨c, hb d c⟩⟩, fun e he => hLp e he (hb e he), hH,
    T, σ, sT, τ, sB, hT0, sec_mono hσ hL, hsT, sec_mono hτ hR, hsB, fun u => ⟨fun a c => F1 u ⟨hL u a, c⟩,
      fun a c => (hup u (hR u a) c).symm, fun a c => F2 u ⟨hL u a, c⟩, fun a c => hdn u (hR u a) c⟩⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
