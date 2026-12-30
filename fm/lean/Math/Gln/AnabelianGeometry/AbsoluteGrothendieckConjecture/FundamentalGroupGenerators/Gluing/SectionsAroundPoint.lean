import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Gluing.HalfPlanes

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators
noncomputable section

theorem step {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
    {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (h : Setup ρ x D) (hU : Uniq_Cut) (hC : Conv_Cut)
    (d : ℂ) (V L0 L1 : Set ℂ) (ε : ℝ) (hε : 0 < ε) (hV : IsOpen V) (hVc : Convex ℝ V)
    (hb : Metric.ball d ε ⊆ V) (hVD : ∀ u ∈ V, u ∈ D → u = d) (h0c : Convex ℝ L0)
    (h0D : ∀ u ∈ L0, u ∉ D) (h1 : IsOpen L1) (h1c : Convex ℝ L1) (h1D : ∀ u ∈ L1, u ∉ D)
    (hV0 : ∀ u ∈ V, u.re < d.re → u ∈ L0) (hV1 : ∀ u ∈ V, d.re < u.re → u ∈ L1)
    (σL : ℂ → (R →ₐ[ℂ] ℂ)) (hσ : Sec x L0 σL) :
    ∃ (τp τm σR : ℂ → (R →ₐ[ℂ] ℂ)) (g : G), Sec x (V ∩ {u | d.im < u.im}) τp ∧
      Sec x (V ∩ {u | u.im < d.im}) τm ∧ Sec x L1 σR ∧ Loop ρ x d g ∧
      (∀ u ∈ V, u.re < d.re → d.im < u.im → τp u = σL u) ∧
      (∀ u ∈ V, u.re < d.re → u.im < d.im → τm u = σL u) ∧
      (∀ u ∈ V, d.re < u.re → d.im < u.im → σR u = τp u) ∧
      (∀ u ∈ V, d.re < u.re → u.im < d.im → Rel ρ g (σR u) (τm u)) := by
  have hUp : IsOpen (V ∩ {u | d.im < u.im}) := hV.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUm : IsOpen (V ∩ {u | u.im < d.im}) := hV.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hUpc : Convex ℝ (V ∩ {u | d.im < u.im}) := hVc.inter (convex_halfSpace_im_gt d.im)
  have hUmc : Convex ℝ (V ∩ {u | u.im < d.im}) := hVc.inter (convex_halfSpace_im_lt d.im)
  have hUpD : ∀ u ∈ V ∩ {u | d.im < u.im}, u ∉ D := fun u hu hD => by
    have e := hVD u hu.1 hD
    subst e
    exact lt_irrefl u.im hu.2
  have hUmD : ∀ u ∈ V ∩ {u | u.im < d.im}, u ∉ D := fun u hu hD => by
    have e := hVD u hu.1 hD
    subst e
    exact lt_irrefl u.im hu.2
  have e4 : |ε / 4| = ε / 4 := abs_of_pos (by positivity)
  have e4' : |-(ε / 4)| = ε / 4 := by rw [abs_neg, e4]
  have q4 : ε / 4 + ε / 4 < ε := by linarith
  have hq4 : 0 < ε / 4 := by positivity
  have hp1 := hb (mem_ball_mk d (-(ε / 4)) (ε / 4) ε (by rw [e4', e4]; exact q4))
  have hp2 := hb (mem_ball_mk d (-(ε / 4)) (-(ε / 4)) ε (by rw [e4']; exact q4))
  have hp3 := hb (mem_ball_mk d (ε / 4) (ε / 4) ε (by rw [e4]; exact q4))
  have hp4 := hb (mem_ball_mk d (ε / 4) (-(ε / 4)) ε (by rw [e4', e4]; exact q4))
  set p1 : ℂ := ⟨d.re + -(ε / 4), d.im + ε / 4⟩
  set p2 : ℂ := ⟨d.re + -(ε / 4), d.im + -(ε / 4)⟩
  set p3 : ℂ := ⟨d.re + ε / 4, d.im + ε / 4⟩
  set p4 : ℂ := ⟨d.re + ε / 4, d.im + -(ε / 4)⟩
  have r1 : p1.re < d.re := by show d.re + -(ε / 4) < d.re; linarith
  have i1 : d.im < p1.im := by show d.im < d.im + ε / 4; linarith
  have r2 : p2.re < d.re := by show d.re + -(ε / 4) < d.re; linarith
  have i2 : p2.im < d.im := by show d.im + -(ε / 4) < d.im; linarith
  have r3 : d.re < p3.re := by show d.re < d.re + ε / 4; linarith
  have i3 : d.im < p3.im := by show d.im < d.im + ε / 4; linarith
  have r4 : d.re < p4.re := by show d.re < d.re + ε / 4; linarith
  have i4 : p4.im < d.im := by show d.im + -(ε / 4) < d.im; linarith
  have m1 : p1 ∈ L0 := hV0 p1 hp1 r1
  have m2 : p2 ∈ L0 := hV0 p2 hp2 r2
  have m3 : p3 ∈ L1 := hV1 p3 hp3 r3
  have m4 : p4 ∈ L1 := hV1 p4 hp4 r4
  obtain ⟨τp, hτp, hτp1⟩ := hC _ _ ρ x D h _ (σL p1) hUp hUpc hUpD (by rw [hσ.1 p1 m1]; exact ⟨hp1, i1⟩)
  obtain ⟨τm, hτm, hτm1⟩ := hC _ _ ρ x D h _ (σL p2) hUm hUmc hUmD (by rw [hσ.1 p2 m2]; exact ⟨hp2, i2⟩)
  rw [hσ.1 p1 m1] at hτp1
  rw [hσ.1 p2 m2] at hτm1
  have A := hU _ _ ρ x D h _ τp σL p1 (hUpc.inter h0c).isPreconnected (fun u hu => hUpD u hu.1)
    (sec_mono hτp Set.inter_subset_left) (sec_mono hσ Set.inter_subset_right) ⟨⟨hp1, i1⟩, m1⟩ hτp1
  have B := hU _ _ ρ x D h _ τm σL p2 (hUmc.inter h0c).isPreconnected (fun u hu => hUmD u hu.1)
    (sec_mono hτm Set.inter_subset_left) (sec_mono hσ Set.inter_subset_right) ⟨⟨hp2, i2⟩, m2⟩ hτm1
  obtain ⟨σR, hσR, hσR1⟩ := hC _ _ ρ x D h L1 (τp p3) h1 h1c h1D (by rw [hτp.1 p3 ⟨hp3, i3⟩]; exact m3)
  rw [hτp.1 p3 ⟨hp3, i3⟩] at hσR1
  have C := hU _ _ ρ x D h _ σR τp p3 (h1c.inter hUpc).isPreconnected (fun u hu => h1D u hu.1)
    (sec_mono hσR Set.inter_subset_left) (sec_mono hτp Set.inter_subset_right) ⟨m3, hp3, i3⟩ hσR1
  obtain ⟨g, hg, -⟩ := h.trans (σR p4) (τm p4) (by rw [hσR.1 p4 m4, hτm.1 p4 ⟨hp4, i4⟩])
    (by rw [hσR.1 p4 m4]; exact h1D p4 m4)
  have hσg : Sec x L1 (fun u => (σR u).comp (ρ g).toAlgHom) := by
    refine ⟨fun u hu => ?_, fun f => ?_⟩
    · show σR u (ρ g x) = u
      rw [h.fix g, hσR.1 u hu]
    · exact hσR.2 (ρ g f)
  have E := hU _ _ ρ x D h _ (fun u => (σR u).comp (ρ g).toAlgHom) τm p4 (h1c.inter hUmc).isPreconnected
    (fun u hu => h1D u hu.1) (sec_mono hσg Set.inter_subset_left) (sec_mono hτm Set.inter_subset_right)
    ⟨m4, hp4, i4⟩ (AlgHom.ext fun f => (hg f).symm)
  have A' : ∀ u ∈ V, u.re < d.re → d.im < u.im → τp u = σL u := fun u hu a b => A u ⟨⟨hu, b⟩, hV0 u hu a⟩
  have B' : ∀ u ∈ V, u.re < d.re → u.im < d.im → τm u = σL u := fun u hu a b => B u ⟨⟨hu, b⟩, hV0 u hu a⟩
  have C' : ∀ u ∈ V, d.re < u.re → d.im < u.im → σR u = τp u := fun u hu a b => C u ⟨hV1 u hu a, hu, b⟩
  have D' : ∀ u ∈ V, d.re < u.re → u.im < d.im → Rel ρ g (σR u) (τm u) := fun u hu a b f => by
    rw [← E u ⟨hV1 u hu a, hu, b⟩]
    rfl
  refine ⟨τp, τm, σR, g, hτp, hτm, hσR, ?_, A', B', C', D'⟩
  refine ⟨ε, σL, τp, σR, τm, hε, sec_mono hσ fun u hu => hV0 u (hb hu.1) hu.2,
    sec_mono hτp fun u hu => ⟨hb hu.1, hu.2⟩, sec_mono hσR fun u hu => hV1 u (hb hu.1) hu.2,
    sec_mono hτm fun u hu => ⟨hb hu.1, hu.2⟩, fun u hu => ⟨fun a b => (A' u (hb hu) a b).symm,
      fun a b => (C' u (hb hu) a b).symm, fun a b => (B' u (hb hu) a b).symm, fun a b => D' u (hb hu) a b⟩⟩

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
