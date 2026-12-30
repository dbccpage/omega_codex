import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PlaneCovering.SectionUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PlaneCovering.Covering

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.Cv
open Polynomial
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G]

theorem cov_on [Finite G] {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (hS : Setup ρ x D) :
    IsCoveringMapOn (fun P : ComplexPoints₂ R => P.toA x) (D : Set ℂ)ᶜ := by
  intro z hz
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hzD : z ∉ D := hz
  obtain ⟨P0, hP0⟩ := hS.ex z hzD
  obtain ⟨ε, s, hε, hsec, -⟩ := hS.loc P0 (by rw [hP0]; exact hzD)
  rw [hP0] at hsec
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 D.finite_toSet.isClosed.isOpen_compl z hz
  have hU : ∀ u ∈ Metric.ball z (min ε r0), u ∉ D := fun u hu =>
    hball (Metric.ball_subset_ball (min_le_right _ _) hu)
  exact (even_of_sec hS Metric.isOpen_ball hU s
    (fun u hu => hsec.1 u (Metric.ball_subset_ball (min_le_left _ _) hu))
    (fun f => ((hsec.2 f).continuousOn).mono (Metric.ball_subset_ball (min_le_left _ _)))
    (Metric.mem_ball_self (lt_min hε hr0))).to_isEvenlyCovered_preimage

theorem exists_section_over_convex_open : Conv_Cut := by
  intro R _ _ G _ _ ρ x D hS B P hBo hBc hBD hPB
  have cov := cov_on hS
  have : ContractibleSpace B := hBc.contractibleSpace ⟨_, hPB⟩
  have : LocallyPathConnectedSpace B := hBc.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, ℂ)) (a₀ := ⟨P x, hPB⟩) (e₀ := ComplexPoints₂.ofA P) rfl
    (fun a => hBD a a.2)
  classical
  let s : ℂ → (R →ₐ[ℂ] ℂ) := fun u => if h : u ∈ B then (F ⟨u, h⟩).toA else P
  have hsB : ∀ u (h : u ∈ B), s u = (F ⟨u, h⟩).toA := fun u h => dif_pos h
  have hsx : ∀ u ∈ B, s u x = u := by
    intro u h; rw [hsB u h]; exact congrFun hFp ⟨u, h⟩
  have hsc : ∀ f : R, ContinuousOn (fun u => s u f) B := by
    intro f
    rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict (fun u => s u f) = fun u : B => (F u).toA f := by
      funext u; show s u f = _; rw [hsB u u.2]
    rw [this]; exact (ComplexPoints₂.cont_ev f).comp F.continuous
  refine ⟨s, ⟨hsx, fun f => ?_⟩, ?_⟩
  · intro u1 hu1
    have hQ : (F ⟨u1, hu1⟩).toA x = u1 := congrFun hFp ⟨u1, hu1⟩
    obtain ⟨ε, t, hε, ht, ht0⟩ := hS.loc (F ⟨u1, hu1⟩).toA (by rw [hQ]; exact hBD u1 hu1)
    rw [hQ] at ht ht0
    obtain ⟨r0, hr0, hr0B⟩ := Metric.isOpen_iff.1 hBo u1 hu1
    have hrB : Metric.ball u1 (min ε r0) ⊆ B := (Metric.ball_subset_ball (min_le_right _ _)).trans hr0B
    have hrε : Metric.ball u1 (min ε r0) ⊆ Metric.ball u1 ε := Metric.ball_subset_ball (min_le_left _ _)
    have heq := uniq_cont hS (convex_ball u1 (min ε r0)).isPreconnected (fun u hu => hBD u (hrB hu))
      (fun u hu => hsx u (hrB hu)) (fun u hu => ht.1 u (hrε hu)) (fun f => (hsc f).mono hrB)
      (fun f => (ht.2 f).continuousOn.mono hrε) (Metric.mem_ball_self (lt_min hε hr0))
      (by rw [hsB u1 hu1, ht0])
    have hd : DifferentiableAt ℂ (fun u => t u f) u1 :=
      (ht.2 f).differentiableAt (Metric.ball_mem_nhds u1 hε)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [Metric.ball_mem_nhds u1 (lt_min hε hr0)] with u hu
    rw [heq u hu]
  · rw [hsB _ hPB]
    show (F ⟨P x, hPB⟩).toA = P
    rw [hF0]; rfl

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.Cv
