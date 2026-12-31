import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Gluing.Continuation

namespace AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
noncomputable section

def glInv {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R)
    (D : Finset ℂ) (b : ℝ) (g : ℂ → G) (s σ : ℂ → (R →ₐ[ℂ] ℂ)) : Prop :=
  (∀ e ∈ D, e.re < b → Loop ρ x e (g e)) ∧
    IsHolomorphicSectionModSubgroup ρ x (Subgroup.closure (g '' {e | e ∈ D ∧ e.re < b})) ((D : Set ℂ)ᶜ ∩ glW D b) s ∧
    Sec x (glL D b) σ ∧ ∀ u ∈ glL D b, s u = σ u

theorem gl_inv_step {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
    {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (h : Setup ρ x D) (hU : Uniq_Cut) (hC : Conv_Cut)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, d.re = d'.re → d = d') (b : ℝ) (d : ℂ) (hdD : d ∈ D) (hdb : d.re < b)
    (hmax : ∀ e ∈ D, e.re < b → e.re ≤ d.re) (g : ℂ → G) (s σL : ℂ → (R →ₐ[ℂ] ℂ))
    (hI : glInv ρ x D d.re g s σL) : ∃ (τp τm σR : ℂ → (R →ₐ[ℂ] ℂ)) (gd : G) (s1 : ℂ → (R →ₐ[ℂ] ℂ)),
      (Sec x (glV D d ∩ {u | d.im < u.im}) τp ∧ Sec x (glV D d ∩ {u | u.im < d.im}) τm ∧
      (∀ u ∈ glV D d, u.re < d.re → d.im < u.im → τp u = σL u) ∧
      (∀ u ∈ glV D d, u.re < d.re → u.im < d.im → τm u = σL u) ∧
      (∀ u ∈ glV D d, d.re < u.re → d.im < u.im → σR u = τp u) ∧
      (∀ u ∈ glV D d, d.re < u.re → u.im < d.im → Rel ρ gd (σR u) (τm u))) ∧
      glInv ρ x D b (Function.update g d gd) s1 σR := by
  obtain ⟨hLp, hH, hσ, hsσ⟩ := hI
  have hVoc : IsOpen (glV D d) ∧ Convex ℝ (glV D d) := isOpen_convex_vertical_strip D (fun e => e.re < d.re) (fun e => d.re < e.re)
  have hdV : d ∈ glV D d := fun e _ => ⟨id, id⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hVoc.1 d hdV
  have hVD : ∀ u ∈ glV D d, u ∈ D → u = d := by
    intro u hu huD
    have h1 := hu u huD
    refine hinj u huD d hdD ?_
    rcases lt_trichotomy u.re d.re with c | c | c
    · exact absurd (h1.1 c) (lt_irrefl _)
    · exact c
    · exact absurd (h1.2 c) (lt_irrefl _)
  have hV0 : ∀ u ∈ glV D d, u.re < d.re → u ∈ glL D d.re := by
    intro u hu hr e he
    exact ⟨(hu e he).1, fun h' => lt_of_lt_of_le hr h'⟩
  have hV1 : ∀ u ∈ glV D d, d.re < u.re → u ∈ glL D b := by
    intro u hu hr e he
    exact ⟨fun h' => lt_of_le_of_lt (hmax e he h') hr, fun h' => (hu e he).2 (lt_of_lt_of_le hdb h')⟩
  obtain ⟨τp, τm, σR, gd, hτp, hτm, hσR, hL, A, B, C, E⟩ := step h hU hC d (glV D d) (glL D d.re)
    (glL D b) ε hε hVoc.1 hVoc.2 hb hVD (leftHalfPlane_isOpen_and_convex D d.re).2 (glL_avoid D d.re) (leftHalfPlane_isOpen_and_convex D b).1
    (leftHalfPlane_isOpen_and_convex D b).2 (glL_avoid D b) hV0 hV1 σL hσ
  have hUp : IsOpen (glV D d ∩ {u | d.im < u.im}) :=
    hVoc.1.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUm : IsOpen (glV D d ∩ {u | u.im < d.im}) :=
    hVoc.1.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hHsub : Subgroup.closure (g '' {e | e ∈ D ∧ e.re < d.re}) ≤
      Subgroup.closure (Function.update g d gd '' {e | e ∈ D ∧ e.re < b}) := by
    apply Subgroup.closure_mono
    rintro _ ⟨e, ⟨heD, her⟩, rfl⟩
    have hed : e ≠ d := by
      rintro rfl
      exact lt_irrefl _ her
    exact ⟨e, ⟨heD, her.trans hdb⟩, Function.update_of_ne hed _ _⟩
  have hgd : gd ∈ Subgroup.closure (Function.update g d gd '' {e | e ∈ D ∧ e.re < b}) :=
    Subgroup.subset_closure ⟨d, ⟨hdD, hdb⟩, Function.update_self _ _ _⟩
  have hWl : ∀ u ∈ glW D b, u.re < d.re → u ∈ glW D d.re := by
    intro u _ hr e _ h'
    exact lt_of_lt_of_le hr h'
  have hWr : ∀ u ∈ glW D b, d.re < u.re → u ∈ glL D b := by
    intro u hu hr e he
    exact ⟨fun h' => lt_of_le_of_lt (hmax e he h') hr, hu e he⟩
  have hWm : ∀ u : ℂ, u.re = d.re → u ∈ glV D d := by
    intro u hr e _
    rw [hr]
    exact ⟨id, id⟩
  have him : ∀ u : ℂ, u ∉ D → u.re = d.re → u.im ≠ d.im := by
    intro u hu hr hi
    exact hu (by rw [show u = d from Complex.ext hr hi]; exact hdD)
  refine ⟨τp, τm, σR, gd, glS d s σR τp τm, ⟨hτp, hτm, A, B, C, E⟩, ?_, ⟨?_, ?_⟩, hσR, ?_⟩
  · intro e he heb
    by_cases hed : e = d
    · rw [hed, Function.update_self]
      exact hL
    · have her : e.re < d.re := lt_of_le_of_ne (hmax e he heb) (fun c => hed (hinj e he d hdD c))
      rw [Function.update_of_ne hed]
      exact hLp e he her
  · rintro u ⟨huD, huW⟩
    rcases lt_trichotomy u.re d.re with c | c | c
    · rw [gluedSection_of_re_lt c]
      exact hH.1 u ⟨huD, hWl u huW c⟩
    · rcases lt_or_gt_of_ne (him u huD c) with i | i
      · rw [gluedSection_of_re_eq_of_im_lt c i]
        exact hτm.1 u ⟨hWm u c, i⟩
      · rw [gluedSection_of_re_eq_of_im_gt c i]
        exact hτp.1 u ⟨hWm u c, i⟩
    · rw [gluedSection_of_re_gt c]
      exact hσR.1 u (hWr u huW c)
  · rintro u0 ⟨hu0D, hu0W⟩
    rcases lt_trichotomy u0.re d.re with c | c | c
    · obtain ⟨ε0, t, hε0, ht, hrel⟩ := hH.2 u0 ⟨hu0D, hWl u0 hu0W c⟩
      refine ⟨min ε0 (d.re - u0.re), t, lt_min hε0 (by linarith),
        sec_mono ht (Metric.ball_subset_ball (min_le_left _ _)), ?_⟩
      rintro u ⟨huD, huW⟩ hu
      have hr : u.re < d.re := by
        have h1 := (ball_re hu).2
        have h2 := min_le_right ε0 (d.re - u0.re)
        linarith
      obtain ⟨k, hk, hkr⟩ := hrel u ⟨huD, hWl u huW hr⟩ (Metric.ball_subset_ball (min_le_left _ _) hu)
      refine ⟨k, hHsub hk, ?_⟩
      rw [gluedSection_of_re_lt hr]
      exact hkr
    · rcases lt_or_gt_of_ne (him u0 hu0D c) with i | i
      · obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.1 hUm u0 ⟨hWm u0 c, i⟩
        refine ⟨ε1, τm, hε1, sec_mono hτm hb1, ?_⟩
        intro u _ hu
        have hu' := hb1 hu
        rcases lt_trichotomy u.re d.re with c' | c' | c'
        · exact ⟨1, one_mem _, rel_one ρ (by rw [gluedSection_of_re_lt c', hsσ u (hV0 u hu'.1 c'), B u hu'.1 c' hu'.2])⟩
        · exact ⟨1, one_mem _, rel_one ρ (by rw [gluedSection_of_re_eq_of_im_lt c' hu'.2])⟩
        · refine ⟨gd⁻¹, inv_mem hgd, ?_⟩
          rw [gluedSection_of_re_gt c']
          exact rel_inv (E u hu'.1 c' hu'.2)
      · obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.1 hUp u0 ⟨hWm u0 c, i⟩
        refine ⟨ε1, τp, hε1, sec_mono hτp hb1, ?_⟩
        intro u _ hu
        have hu' := hb1 hu
        rcases lt_trichotomy u.re d.re with c' | c' | c'
        · exact ⟨1, one_mem _, rel_one ρ (by rw [gluedSection_of_re_lt c', hsσ u (hV0 u hu'.1 c'), A u hu'.1 c' hu'.2])⟩
        · exact ⟨1, one_mem _, rel_one ρ (by rw [gluedSection_of_re_eq_of_im_gt c' hu'.2])⟩
        · exact ⟨1, one_mem _, rel_one ρ (by rw [gluedSection_of_re_gt c', C u hu'.1 c' hu'.2])⟩
    · obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.1 (leftHalfPlane_isOpen_and_convex D b).1 u0 (hWr u0 hu0W c)
      refine ⟨min ε1 (u0.re - d.re), σR, lt_min hε1 (by linarith),
        sec_mono hσR (fun v hv => hb1 (Metric.ball_subset_ball (min_le_left _ _) hv)), ?_⟩
      intro u _ hu
      have hr : d.re < u.re := by
        have h1 := (ball_re hu).1
        have h2 := min_le_right ε1 (u0.re - d.re)
        linarith
      exact ⟨1, one_mem _, rel_one ρ (by rw [gluedSection_of_re_gt hr])⟩
  · intro u hu
    exact gluedSection_of_re_gt ((hu d hdD).1 hdb)

end
end AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
