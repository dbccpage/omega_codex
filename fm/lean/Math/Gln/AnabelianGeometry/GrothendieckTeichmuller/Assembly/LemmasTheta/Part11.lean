import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
open PadicSections.GrothendieckTeichmullerTheory.X PadicSections.GrothendieckTeichmullerTheory.Y PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
theorem fg_some_f0_const (z : FormSurface ι D.SurfaceFormSet) : fg .some (a.f0 z) = fg .some (a.f0 a.b) := by
  obtain ⟨c, hc, e⟩ := a.rep.1 z
  obtain ⟨c', hc', e'⟩ := a.rep.1 a.b
  rw [e, e', fg_mk, fg_mk]
  refine mk_eq 1 0 one_ne_zero fun i => ?_
  change c'.1 (some i) = 1 * c.1 (some i) + 0
  rw [hc, hc']; simp [fv, ClosedPlaneData.g0]
theorem fg_optionMap_f2_eq_f0 {J : Type} (k0 : J ↪ D.S) (k2 : J ↪ D.Pl) {g : K[X]} (hg : g ∈ D.Gr)
    (hk : ∀ j, (k2 j).1 = ((k0 j).1, (Polynomial.X - C (k0 j).1) * g)) (z : FormSurface ι D.SurfaceFormSet) :
    fg k2.optionMap (a.f2 z) = fg k0.optionMap (a.f0 z) := by
  obtain ⟨c, hc, e⟩ := a.rep.1 z
  obtain ⟨c1, hc1, -⟩ := a.rep.2.1 z
  obtain ⟨c', hc', e'⟩ := a.rep.2.2 z
  have ne : z.1.2 - g.eval₂ ι z.1.1 ≠ 0 := by
    have := c1.2.ne (show (none : Option D.Gr) ≠ some ⟨g, hg⟩ by simp)
    rw [hc1] at this
    simpa [fv, ClosedPlaneData.g1, sub_eq_zero] using this
  rw [e, e', fg_mk, fg_mk]
  refine (mk_eq _ (z.1.1 * g.eval₂ ι z.1.1) ne ?_).symm
  rintro (_ | j)
  · change c'.1 none = _ * c.1 none + _
    rw [hc, hc']; simp [fv, ClosedPlaneData.g0, ClosedPlaneData.g2]; ring
  · change c'.1 (some (k2 j)) = _ * c.1 (some (k0 j)) + _
    rw [hc, hc']; simp [fv, ClosedPlaneData.g0, ClosedPlaneData.g2, hk j, eval₂_mul, eval₂_sub]; ring
end
theorem hs_of (h : AssemblyPremises) : HS := by
  intro K _ ι d f h1 h2 h3 h4 h5 D y a _
  have xg := h.xg K ι d f h1 h2 h3 h4 h5 D y a
  refine ⟨?_, fun u hu => ?_⟩
  · have : IsCompact (ProfiniteFundamentalGroup a.b : Set (G (FormSurface ι D.SurfaceFormSet))) :=
      (Subgroup.isClosed_topologicalClosure _).isCompact
    exact (this.image a.Φ.continuous).isClosed
  have xu := xg u hu
  obtain ⟨p, hp, rfl⟩ := hu
  simp only [← kr_some_eq_pu_none h.lib]
  refine ⟨⟨pi_map a.f0 hp, ?_⟩, pi_map a.f1 hp, pi_map a.f2 hp,
    fun e => ⟨pi_map a.f1 hp, (xu e).1⟩, fun e e' => ((xu e).2 e').2.2, fun J k0 k2 g hg hk => ?_⟩
  · change profinitePathMap _ (profinitePathMap a.f0 p) = 1
    rw [← profinitePathMap_comp]; exact gmap_eq_one_of_const _ _ (fg_some_f0_const a) p
  · change profinitePathMap _ (profinitePathMap a.f2 p) = profinitePathMap _ (profinitePathMap a.f0 p)
    rw [← profinitePathMap_comp, ← profinitePathMap_comp]; congr 2
    exact ContinuousMap.ext (fg_optionMap_f2_eq_f0 a k0 k2 hg hk)
end PadicSections.GrothendieckTeichmullerTheory.ArcsAndPlanesLemmas
end
