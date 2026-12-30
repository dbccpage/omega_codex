import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Inertia.RootContinuity

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.In
open Polynomial Filter Topology

theorem in_ev {R : Type} [CommRing R] [Algebra ℂ R] (x f : R) (q : ℂ[X][X]) (P : R →ₐ[ℂ] ℂ) :
    P (ev x f q) = (q.map (evalRingHom (P x))).eval (P f) := by
  unfold ev
  rw [eval_map]
  refine (hom_eval₂ q _ (P : R →+* ℂ) f).trans ?_
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

theorem in_pt {R : Type} [CommRing R] [Algebra ℂ R] (x : R) (hi : ∀ f : R, ∃ q : ℂ[X][X], q.Monic ∧ ev x f q = 0)
    (d : ℂ) (B : Set ℂ) (hB : Convex ℝ B) (hne : (𝓝[B] d).NeBot) (s : ℂ → (R →ₐ[ℂ] ℂ)) (hs : Sec x B s) :
    ∃ P : R →ₐ[ℂ] ℂ, P x = d ∧ ∀ f : R, Tendsto (fun u : ℂ => s u f) (𝓝[B] d) (𝓝 (P f)) := by
  have h : ∀ f : R, ∃ z : ℂ, Tendsto (fun u : ℂ => s u f) (𝓝[B] d) (𝓝 z) := fun f => by
    obtain ⟨q, hq, h0⟩ := hi f
    refine in_lim q hq d B hB _ (hs.2 f).continuousOn fun u hu => ?_
    have := in_ev x f q (s u)
    rw [h0, map_zero, hs.1 u hu] at this
    exact this.symm
  choose p hp using h
  have hc : ∀ c : ℂ, p (algebraMap ℂ R c) = c := fun c =>
    tendsto_nhds_unique (hp _) (by simp)
  refine ⟨{ toFun := p
            map_one' := by simpa using hc 1
            map_zero' := by simpa using hc 0
            map_mul' := fun a b => tendsto_nhds_unique (hp _) (by simpa using (hp a).mul (hp b))
            map_add' := fun a b => tendsto_nhds_unique (hp _) (by simpa using (hp a).add (hp b))
            commutes' := hc }, ?_, hp⟩
  refine tendsto_nhds_unique (hp x) ?_
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (hs.1 u hu).symm

theorem in_ne (d w : ℂ) {ε : ℝ} (hε : 0 < ε) (B : Set ℂ) (h : ∀ r : ℝ, 0 < r → d + r * w ∈ B) :
    (𝓝[Metric.ball d ε ∩ B] d).NeBot := by
  have hc : Tendsto (fun r : ℝ => d + r * w) (𝓝[>] 0) (𝓝 d) := by
    have : Continuous fun r : ℝ => d + r * w := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩ :
    Tendsto (fun r : ℝ => d + r * w) (𝓝[>] 0) (𝓝[Metric.ball d ε ∩ B] d)).neBot
  filter_upwards [hc.eventually (Metric.ball_mem_nhds d hε), self_mem_nhdsWithin] with r h1 h2
  exact ⟨h1, h r h2⟩

theorem in_eq (d w : ℂ) {ε : ℝ} (hε : 0 < ε) (B B' : Set ℂ) (h : ∀ r : ℝ, 0 < r → d + r * w ∈ B ∩ B')
    (φ φ' : ℂ → ℂ) (z z' : ℂ) (h1 : Tendsto φ (𝓝[Metric.ball d ε ∩ B] d) (𝓝 z))
    (h2 : Tendsto φ' (𝓝[Metric.ball d ε ∩ B'] d) (𝓝 z'))
    (he : ∀ u ∈ Metric.ball d ε, u ∈ B → u ∈ B' → φ u = φ' u) : z = z' := by
  have := in_ne d w hε _ h
  refine tendsto_nhds_unique (l := 𝓝[Metric.ball d ε ∩ (B ∩ B')] d) (f := φ)
    (h1.mono_left (nhdsWithin_mono _ fun u hu => ⟨hu.1, hu.2.1⟩)) ?_
  refine (h2.mono_left (nhdsWithin_mono _ fun u hu => ⟨hu.1, hu.2.2⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (he u hu.1 hu.2.1 hu.2.2).symm

theorem monodromy_fixes_point_over : Ine_Cut := by
  intro R _ _ G _ ρ x d g hi ⟨ε, sL, sT, sR, sB, hε, hL, hT, hR, hB, h⟩
  obtain ⟨PL, -, pL⟩ := in_pt x hi d _ ((convex_ball d ε).inter (convex_halfSpace_re_lt d.re))
    (in_ne d (-1) hε _ fun r hr => by simpa using hr) sL hL
  obtain ⟨PT, -, pT⟩ := in_pt x hi d _ ((convex_ball d ε).inter (convex_halfSpace_im_gt d.im))
    (in_ne d Complex.I hε _ fun r hr => by simpa using hr) sT hT
  obtain ⟨PR, hx, pR⟩ := in_pt x hi d _ ((convex_ball d ε).inter (convex_halfSpace_re_gt d.re))
    (in_ne d 1 hε _ fun r hr => by simpa using hr) sR hR
  obtain ⟨PB, -, pB⟩ := in_pt x hi d _ ((convex_ball d ε).inter (convex_halfSpace_im_lt d.im))
    (in_ne d (-Complex.I) hε _ fun r hr => by simpa using hr) sB hB
  refine ⟨PR, hx, fun f => ?_⟩
  have e1 : PL f = PT f := in_eq d (-1 + Complex.I) hε _ _ (fun r hr => by simpa using hr) _ _ _ _ (pL f) (pT f)
    fun u hu a b => by rw [(h u hu).1 a b]
  have e2 : PR f = PT f := in_eq d (1 + Complex.I) hε _ _ (fun r hr => by simpa using hr) _ _ _ _ (pR f) (pT f)
    fun u hu a b => by rw [(h u hu).2.1 a b]
  have e3 : PL f = PB f := in_eq d (-1 - Complex.I) hε _ _ (fun r hr => by simpa using hr) _ _ _ _ (pL f) (pB f)
    fun u hu a b => by rw [(h u hu).2.2.1 a b]
  have e4 : PR (ρ g f) = PB f := in_eq d (1 - Complex.I) hε _ _ (fun r hr => by simpa using hr) _ _ _ _
    (pR (ρ g f)) (pB f) fun u hu a b => ((h u hu).2.2.2 a b f).symm
  rw [e4, ← e3, e1, e2]

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.In
