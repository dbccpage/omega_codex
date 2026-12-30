import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X PadicSections.GrothendieckTeichmullerTheory.Y

theorem growth_near_infinity : EVo := by
  intro K _ ι d f hd _ _ _ _ D
  refine ⟨fun ε hε => ?_, ?_, ?_⟩
  · have hG : ∀ᶠ t in Bornology.cobounded ℂ, ∀ g ∈ D.Gr, g.degree < d →
        ‖g.eval₂ ι t‖ < ε * ‖t‖ ^ d :=
      (eventually_all_finset D.Gr).2 fun g hg => by
        by_cases hdg : g.degree < d
        · exact (eventually_norm_eval2_lt_mul_pow ι g hd (D.deg.1 g hg) hdg hε).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (hdg h).elim
    have hP : ∀ᶠ t in Bornology.cobounded ℂ, ∀ l ∈ D.Pl, ∀ p : ℂ, ε * ‖t‖ ^ d ≤ ‖p‖ →
        ‖ι l.1 * p + l.2.eval₂ ι t‖ < ‖t * p‖ :=
      (eventually_all_finset D.Pl).2 fun l hl => eventually_norm_mul_add_eval2_lt_norm_mul ι l.1 l.2 hd (D.deg.2 l hl) hε
    filter_upwards [hG, hP] with t h1 h2
    exact ⟨h1, fun p hp l hl => h2 l hl p hp⟩
  · have hR : ∀ᶠ R in atTop, ∀ g ∈ D.Gr, ∀ᶠ t in Bornology.cobounded ℂ,
        ‖g.eval₂ ι t‖ < R * ‖t‖ ^ d :=
      (eventually_all_finset D.Gr).2 fun g hg => eventually_norm_eval_lt_mul_pow ι g hd (D.deg.1 g hg)
    have hE : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g ∈ D.Gr, ∀ᶠ t in Bornology.cobounded ℂ,
        ε * ‖t‖ ^ d < ‖g.eval₂ ι t‖ ∨ g.degree < d :=
      (eventually_all_finset D.Gr).2 fun g hg => eventually_mul_pow_lt_norm_eval_or_degree_lt ι g hd (D.deg.1 g hg)
    obtain ⟨R, hR⟩ := hR.exists
    obtain ⟨ε, hε, hε0⟩ := (hE.and eventually_mem_nhdsWithin).exists
    refine ⟨ε, R, hε0, ?_⟩
    filter_upwards [(eventually_all_finset D.Gr).2 hR, (eventually_all_finset D.Gr).2 hε]
      with t h1 h2 g hg
    exact ⟨h1 g hg, h2 g hg⟩
  · have hT : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ g ∈ D.Gr, ∀ᶠ t in Bornology.cobounded ℂ,
        g ≠ X ^ d → θ < ‖g.eval₂ ι t - t ^ d‖ :=
      (eventually_all_finset D.Gr).2 fun g _ => by
        by_cases hX : g = X ^ d
        · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (h hX).elim
        · filter_upwards [eventually_lt_norm_eval_of_ne_zero ι (g - X ^ d) (sub_ne_zero.2 hX)] with θ hθ
          filter_upwards [hθ] with t ht _
          rwa [eval₂_sub, eval₂_X_pow] at ht
    obtain ⟨θ, hθ, hθ0⟩ := (hT.and eventually_mem_nhdsWithin).exists
    exact ⟨θ, hθ0, (eventually_all_finset D.Gr).2 hθ⟩

end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
