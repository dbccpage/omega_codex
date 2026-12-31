import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section

section
variable {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [TopologicalSpace M]

theorem cl_ext_congr {R U : Subgroup G} {β β' : G → M} (h : ∀ r ∈ R, β r = β' r)
    (hE : Ext R U β) : Ext R U β' := by
  obtain ⟨χ, hχ, he⟩ := hE
  exact ⟨χ, hχ, fun r hr => (he r hr).trans (h r hr)⟩

theorem cl_conj_mem {R : Subgroup G} (hR : R.Normal) {r : G} (hr : r ∈ R) (g : G) :
    g⁻¹ * r * g ∈ R := by
  simpa using hR.conj_mem r hr g⁻¹

theorem cl_cor_congr {R A C : Subgroup G} (hR : R.Normal) {β β' : G → M}
    (h : ∀ r ∈ R, β r = β' r) {r : G} (hr : r ∈ R) : cor A C β r = cor A C β' r := by
  unfold cor
  congr 1
  funext q
  exact h _ (cl_conj_mem hR hr _)
end

theorem cl_one_congr (p : ℕ) [Fact p.Prime] {Φ : Type} [Group Φ] [TopologicalSpace Φ]
    {R B : Subgroup Φ} {β β' : Φ → ZMod p} (h : ∀ r ∈ R, β r = β' r) (hO : One p R B β) :
    One p R B β' := by
  obtain ⟨Φ', i1, i2, i3, i4, i5, i6, d, x, θ, r, hP, hFS, hθ, hB, hon, hr, hne, hcl, hlev⟩ := hO
  refine ⟨Φ', i1, i2, i3, i4, i5, i6, d, x, θ, r, hP, hFS, hθ, hB, hon, hr, ?_, hcl, ?_⟩
  · rwa [← h _ hr]
  · intro O hN hO hRO
    obtain ⟨γ, h1, h2, h3, h4⟩ := hlev O hO hRO
    exact ⟨γ, h1, h2, fun r' hr' => (h3 r' hr').trans (h _ hr'), h4⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
