import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.FundamentalGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part02

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem lc_holds : LC := by
  rintro p _ Q E _ _ _ _ _ _ _ _ _ _ _ g n α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0 hN
  obtain ⟨k, E', _, _, _, _, _, _, π, φ, m, fd, c1, c2, c3, ms, mr, mj, H⟩ := onePunctureCurves_LQ_holds p Q E g n α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0
  have : CompactSpace π.ker := ⟨φ.surjective.range_eq ▸ isCompact_range c1⟩
  have hk : ∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹ := fun e q => by rw [mj, mj, (a7 e q).1, map_mul, map_mul, map_inv]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  have ns : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (φ ∘ x) := fun c hc hx ⟨S, hS⟩ => by
    obtain ⟨U, hU⟩ := exists_openSubgroup_mem_cyclic_conj (MulAut.conjNormal.comp m) (fun e => continuous_induced_rng.2 (show Continuous fun y : π.ker => m e * y * (m e)⁻¹ by fun_prop)) c
      (continuous_induced_rng.2 (show Continuous fun a : E => m a * c * (m a)⁻¹ by fun_prop)) hc S fun γ => hS (m γ) _ rfl
    obtain ⟨y, rfl⟩ := φ.surjective c
    obtain ⟨a, ha, hq⟩ := hN y (by simpa using maxCyc_map_mulEquiv φ.symm c2 c1 hc) (fun ⟨i, t, h⟩ => hx ⟨i, φ t, by simpa using map_mem_cyc_map₄ φ c1 h⟩) U
    obtain ⟨q, hq'⟩ := hU a ha
    have := map_mem_cyc_map₄ φ.symm c2 hq'
    rw [show (MulAut.conjNormal.comp m) a (φ y) = φ (κ a y) from Subtype.ext (hk a y).symm] at this
    exact hq (φ.symm q) (by simpa using this)
  refine ⟨k, fd, ?_⟩
  have cy : ∀ y, φ.symm '' Cyc y = Cyc (φ.symm y) := fun y => Set.Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact map_mem_cyc_map₄ _ c2 hz)
    fun z hz => ⟨φ z, by simpa using map_mem_cyc_map₄ _ c1 hz, by simp⟩
  convert puncturedFundamentalGroup_TC_holds p {p} _ Q k _ k _ φ.symm (.refl _) (.refl _) _ _ _ c2 (fun _ => rfl) ?_ (genusZero_CV_holds p k _ E' π.ker.subtype π g n _ _ _ fd hp h4 h2 continuous_subtype_val
    Subtype.val_injective h3 π.ker.range_subtype.symm h5 (CrossedProductExtension.localTheoremOneCusp_holds₂ p hp _ E' π g n _ _ _ h1 h2 h3 h4 h5 h6 h7 ns)) using 1
  · rw [Set.image_insert_eq, Set.image_singleton, map_one]
    congr 1
    ext S
    constructor
    · rintro ⟨c, q, rfl⟩
      exact ⟨_, ⟨c, φ q, rfl⟩, by simp [cy]⟩
    · rintro ⟨_, ⟨c, q, rfl⟩, rfl⟩
      exact ⟨c, φ.symm q, by simp [cy]⟩
  · rintro σ σ' _ h ⟨e, he, rfl⟩
    exact ⟨m e, (funext h).trans (mr e ▸ he), fun q => by simpa using hk e (φ.symm q)⟩
end ProPGrothendieck.MarkedSurfaceGroups
