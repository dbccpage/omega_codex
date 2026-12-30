import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V

theorem discExpansionReduction_holds : DiscExpansionReduction := by
  intro E _ O F _ _ Fb _ _ G W t io hH hg f n
  obtain ⟨-, -, -, -, ht, -⟩ := hH
  obtain ⟨-, -, hexp⟩ := hg
  obtain ⟨g, hfg⟩ := hexp f n
  have hfA : (f : F) ∈ G.A := f.2.1
  have hgA : (g : F) ∈ G.A := g.2.1
  have htA : t ∈ G.A := ht.1
  have hcA : ∀ c : O, algebraMap E F (c : E) ∈ G.A := fun c => (G.int_iff _).2 c.2
  have key : (⟨(f : F), hfA⟩ : G.A) = (∑ i ∈ Finset.range n,
      (⟨algebraMap E F ((PowerSeries.coeff i (io f) : O) : E), hcA _⟩ : G.A) * ⟨t, htA⟩ ^ i) +
      ⟨t, htA⟩ ^ n * ⟨(g : F), hgA⟩ := by
    apply Subtype.ext
    push_cast
    exact hfg
  have hres := congrArg G.res key
  simp only [map_add, map_sum, map_mul, map_pow] at hres
  have hc : ∀ i, G.res (⟨algebraMap E F ((PowerSeries.coeff i (io f) : O) : E), hcA _⟩ : G.A) =
      algebraMap (IsLocalRing.ResidueField O) Fb
        (IsLocalRing.residue O (PowerSeries.coeff i (io f))) := fun i =>
    G.res_const _ (PowerSeries.coeff i (io f)).2
  simp only [hc] at hres
  have hgW : G.res ⟨(g : F), hgA⟩ ∈ W.1 := by
    have := g.2.2.1
    rwa [Defs_red_mem G hgA] at this
  rw [Defs_red_mem G hfA, Defs_red_mem G htA, hres, add_sub_cancel_left, map_mul, map_pow]
  exact mul_le_of_le_one_right' ((W.1.valuation_le_one_iff _).2 hgW)

end K
end G
end PadicSections
