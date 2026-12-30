import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.AnalyticContinuation.InductiveStep

namespace AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
  {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ}

theorem sections_related_of_related_at_point (h : Setup ρ x D) (hU : Uniq_Cut) (g : G) (B : Set ℂ) (s t : ℂ → (R →ₐ[ℂ] ℂ)) (u0 : ℂ)
    (hB : Convex ℝ B) (hD : ∀ u ∈ B, u ∉ D) (hs : Sec x B s) (ht : Sec x B t) (h0 : u0 ∈ B)
    (hr : Rel ρ g (s u0) (t u0)) : ∀ u ∈ B, Rel ρ g (s u) (t u) := by
  have hg : Sec x B (fun u => (s u).comp (ρ g).toAlgHom) := by
    refine ⟨fun u hu => ?_, fun f => hs.2 (ρ g f)⟩
    show s u (ρ g x) = u
    rw [h.fix g, hs.1 u hu]
  have E := hU _ _ ρ x D h B _ t u0 hB.isPreconnected hD hg ht h0 (AlgHom.ext fun f => (hr f).symm)
  intro u hu f
  rw [← E u hu]
  rfl

omit [Fintype G] in
def glCm (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ) (T : ℝ) (sT sB : ℂ → (R →ₐ[ℂ] ℂ)) (b : ℝ) : Prop :=
  ∃ (g : ℂ → G) (s σ : ℂ → (R →ₐ[ℂ] ℂ)) (l : List ℂ), glInv ρ x D b g s σ ∧ l.Nodup ∧
    (∀ e : ℂ, e ∈ l ↔ e ∈ D ∧ e.re < b) ∧ (∀ u ∈ glL D b, T < u.im → σ u = sT u) ∧
    ∀ u ∈ glL D b, u.im < -T → Rel ρ (l.map g).prod (σ u) (sB u)

theorem gl_cm_step (h : Setup ρ x D) (hU : Uniq_Cut) (hC : Conv_Cut)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, d.re = d'.re → d = d') (T : ℝ) (sT sB : ℂ → (R →ₐ[ℂ] ℂ))
    (hT : ∀ e ∈ D, e.im < T ∧ -T < e.im) (hsT : Sec x {u : ℂ | T < u.im} sT) (hsB : Sec x {u : ℂ | u.im < -T} sB)
    (b : ℝ) (d : ℂ) (hdD : d ∈ D) (hdb : d.re < b)
    (hmax : ∀ e ∈ D, e.re < b → e.re ≤ d.re) (hI : glCm ρ x D T sT sB d.re) : glCm ρ x D T sT sB b := by
  classical
  obtain ⟨g, s, σL, l, hI, hn, hl, hup, hdn⟩ := hI
  obtain ⟨τp, τm, σR, gd, s1, ⟨hτp, hτm, A, B, C, E⟩, hJ⟩ := gl_inv_step h hU hC hinj b d hdD hdb hmax g s σL hI
  have hVoc : IsOpen (glV D d) ∧ Convex ℝ (glV D d) := isOpen_convex_vertical_strip D (fun e => e.re < d.re) (fun e => d.re < e.re)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hVoc.1 d (fun e _ => ⟨id, id⟩)
  have hV : ∀ a t : ℝ, |a| < ε → (⟨d.re + a, t⟩ : ℂ) ∈ glV D d := fun a t ha =>
    fun e he => hb (mem_ball_mk d a 0 ε (by simpa using ha)) e he
  have hV0 : ∀ u ∈ glV D d, u.re < d.re → u ∈ glL D d.re := fun u hu hr e he =>
    ⟨(hu e he).1, fun h' => lt_of_lt_of_le hr h'⟩
  have hV1 : ∀ u ∈ glV D d, d.re < u.re → u ∈ glL D b := fun u hu hr e he =>
    ⟨fun h' => lt_of_le_of_lt (hmax e he h') hr, fun h' => (hu e he).2 (lt_of_lt_of_le hdb h')⟩
  have hdl : d ∉ l := fun c => lt_irrefl _ ((hl d).1 c).2
  have a1 : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
  have a2 : |-(ε / 2)| < ε := by rwa [abs_neg]
  have r1 : d.re < d.re + ε / 2 := by linarith
  have r2 : d.re + -(ε / 2) < d.re := by linarith
  obtain ⟨i1, i2⟩ := hT d hdD
  have j1 : T < T + 1 := by linarith
  have j2 : -T - 1 < -T := by linarith
  have hUD : ∀ u : ℂ, T < u.im → u ∉ D := fun u hu c => lt_asymm hu (hT u c).1
  have hBD : ∀ u : ℂ, u.im < -T → u ∉ D := fun u hu c => lt_asymm hu (hT u c).2
  refine ⟨Function.update g d gd, s1, σR, d :: l, hJ, List.nodup_cons.2 ⟨hdl, hn⟩, fun e => ?_, ?_, ?_⟩
  · rw [List.mem_cons, hl]
    constructor
    · rintro (rfl | c)
      · exact ⟨hdD, hdb⟩
      · exact ⟨c.1, c.2.trans hdb⟩
    · rintro ⟨c, c'⟩
      rcases (hmax e c c').lt_or_eq with q | q
      · exact Or.inr ⟨c, q⟩
      · exact Or.inl (hinj e c d hdD q)
  · have F1 := hU _ _ ρ x D h (glV D d ∩ {u : ℂ | T < u.im}) τp sT ⟨d.re + -(ε / 2), T + 1⟩
      (hVoc.2.inter (convex_halfSpace_im_gt T)).isPreconnected (fun u hu => hUD u hu.2)
      (sec_mono hτp fun u hu => ⟨hu.1, i1.trans hu.2⟩) (sec_mono hsT Set.inter_subset_right) ⟨hV _ _ a2, j1⟩
      (by rw [A _ (hV _ _ a2) r2 (i1.trans j1), hup _ (hV0 _ (hV _ _ a2) r2) j1])
    have F2 := hU _ _ ρ x D h (glL D b ∩ {u : ℂ | T < u.im}) σR sT ⟨d.re + ε / 2, T + 1⟩
      ((leftHalfPlane_isOpen_and_convex D b).2.inter (convex_halfSpace_im_gt T)).isPreconnected (fun u hu => hUD u hu.2)
      (sec_mono hJ.2.2.1 Set.inter_subset_left) (sec_mono hsT Set.inter_subset_right)
      ⟨hV1 _ (hV _ _ a1) r1, j1⟩ (by rw [C _ (hV _ _ a1) r1 (i1.trans j1), F1 _ ⟨hV _ _ a1, j1⟩])
    exact fun u hu hi => F2 u ⟨hu, hi⟩
  · have e : ((d :: l).map (Function.update g d gd)).prod = gd * (l.map g).prod := by
      rw [List.map_cons, List.prod_cons, Function.update_self]
      congr 2
      exact List.map_congr_left fun i hi => Function.update_of_ne (fun (c : i = d) => hdl (c ▸ hi)) _ _
    rw [e]
    have F1 := sections_related_of_related_at_point h hU (l.map g).prod (glV D d ∩ {u : ℂ | u.im < -T}) τm sB ⟨d.re + -(ε / 2), -T - 1⟩
      (hVoc.2.inter (convex_halfSpace_im_lt (-T))) (fun u hu => hBD u hu.2)
      (sec_mono hτm fun u hu => ⟨hu.1, lt_trans hu.2 i2⟩) (sec_mono hsB Set.inter_subset_right) ⟨hV _ _ a2, j2⟩
      (by rw [B _ (hV _ _ a2) r2 (j2.trans i2)]; exact hdn _ (hV0 _ (hV _ _ a2) r2) j2)
    have F2 := sections_related_of_related_at_point h hU (gd * (l.map g).prod) (glL D b ∩ {u : ℂ | u.im < -T}) σR sB ⟨d.re + ε / 2, -T - 1⟩
      ((leftHalfPlane_isOpen_and_convex D b).2.inter (convex_halfSpace_im_lt (-T))) (fun u hu => hBD u hu.2)
      (sec_mono hJ.2.2.1 Set.inter_subset_left) (sec_mono hsB Set.inter_subset_right)
      ⟨hV1 _ (hV _ _ a1) r1, j2⟩ (fun f => by
        rw [F1 _ ⟨hV _ _ a1, j2⟩ f, E _ (hV _ _ a1) r1 (j2.trans i2), map_mul, AlgEquiv.mul_apply])
    exact fun u hu hi => F2 u ⟨hu, hi⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
