import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem exists_openSubgroup_mem_cyclic_conj {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace F] [T2Space F]
    (κ : G →* MulAut F) (hκ : ∀ e, Continuous (κ e)) (c : F) (hκ' : Continuous fun e => κ e c) (hc : MaxCyc c) (S : Finset F) (hS : ∀ γ, ∃ z ∈ S, ConjCyc z (κ γ c)) :
    ∃ U : OpenSubgroup G, ∀ e ∈ U, ∃ q, κ e c ∈ Cyc (q * c * q⁻¹) := by
  choose z hz hz' using hS
  have hi : ∀ e, e ∈ conjCycStabilizer κ hκ c ↔ ∃ q, κ e c ∈ Cyc (q * c * q⁻¹) := fun e => ⟨fun ⟨t, ht⟩ => ⟨t, ht ▸ self_mem_cyc₇ _⟩,
    fun ⟨t, ht⟩ => ⟨t, le_antisymm (cyc_le_cyc_of_mem₄ ht) ((maxCyc_map_mulEquiv (κ e) (hκ e) (by simpa using hκ e⁻¹) hc).2 _ (cyc_le_cyc_of_mem₄ ht))⟩⟩
  have hcl : IsClosed (conjCycStabilizer κ hκ c : Set G) := by
    have k : IsCompact ((fun w : F × F => w.1 * w.2 * w.1⁻¹) '' (Set.univ ×ˢ (Cyc c : Set F))) :=
      (isCompact_univ.prod (isClosed_cyc c).isCompact).image (by fun_prop)
    convert k.isClosed.preimage hκ' using 1
    ext e
    rw [SetLike.mem_coe, hi]
    refine ⟨fun ⟨q, hq⟩ => ⟨(q, q⁻¹ * κ e c * q), ⟨trivial, by simpa [mul_assoc] using map_mem_cyc_map₄ (MulAut.conj q⁻¹) (continuous_mulAut_conj₅ _) hq⟩, by simp [mul_assoc]⟩, ?_⟩
    rintro ⟨⟨q, y⟩, ⟨-, hy⟩, he : q * y * q⁻¹ = κ e c⟩
    exact ⟨q, he ▸ map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) hy⟩
  have hf : Finite (G ⧸ conjCycStabilizer κ hκ c) := by
    refine Finite.of_injective (fun w => (⟨z w.out, hz _⟩ : S)) fun a b hab => ?_
    have e : z a.out = z b.out := congrArg Subtype.val hab
    have k := conjCyc_map_mulEquiv (κ a.out⁻¹) (hκ _) (conjCyc_of_conjCyc_of_conjCyc (hz' a.out) (e ▸ hz' b.out))
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, ← MulAut.mul_apply, ← map_mul] at k
    rw [← a.out_eq, ← b.out_eq]
    exact QuotientGroup.eq.2 k
  have := Subgroup.finiteIndex_of_finite_quotient (H := conjCycStabilizer κ hκ c)
  exact ⟨⟨conjCycStabilizer κ hκ c, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl⟩, fun e he => (hi e).1 he⟩
theorem onePunctureCurves_LN_of_LQ_TC_ND_CV : CentralInertiaQuotient → FibreTransport₂ → EdgeSurvivesCapping → LocalCurveComparison → OneLegFibreIsCurve := by
  rintro lq tc nd cv p _ Q E _ _ _ _ _ _ _ _ _ _ _ g n α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0 hg rfl hN
  obtain ⟨k, E', _, _, _, _, _, _, π, φ, m, fd, c1, c2, c3, ms, mr, mj, H⟩ := lq p Q E g 1 α β x j r κ hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a0
  have : CompactSpace π.ker := ⟨φ.surjective.range_eq ▸ isCompact_range c1⟩
  have hk : ∀ e q, (φ (κ e q) : E') = m e * φ q * (m e)⁻¹ := fun e q => by rw [mj, mj, (a7 e q).1, map_mul, map_mul, map_inv]
  obtain ⟨l, G, gd, -, no, -⟩ := MarkedGraphOfGroups.markedTreeAction_holds p hp _ E' π g 1 _ _ _ H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  have ns : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (φ ∘ x) := fun c hc hx hS => by
    obtain ⟨i, -⟩ := (no c hc hx).1 hS
    obtain ⟨e, N, n1, n2⟩ := nd p _ g l _ G hp h4 hg i.pos gd
    obtain ⟨S, hS⟩ := (no _ (gd.2.1.1 e).1 (gd.2.1.1 e).2).2 ⟨e, conjCyc_refl _⟩
    obtain ⟨U, hU⟩ := exists_openSubgroup_mem_cyclic_conj (MulAut.conjNormal.comp m) (fun e => continuous_induced_rng.2 (show Continuous fun y : π.ker => m e * y * (m e)⁻¹ by fun_prop)) (G.c e)
      (continuous_induced_rng.2 (show Continuous fun a : E => m a * G.c e * (m a)⁻¹ by fun_prop)) (gd.2.1.1 e).1 S fun γ => hS (m γ) _ rfl
    obtain ⟨y, hy⟩ := φ.surjective (G.c e)
    obtain ⟨a, ha, hq⟩ := hN 0 y (fun h => n2 (hy ▸ Subgroup.topologicalClosure_minimal (t := N.toSubgroup.comap φ.toMonoidHom) _
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 n1)) (N.isClosed.preimage c1) h)) U
    obtain ⟨q, hq'⟩ := hU a ha
    have := map_mem_cyc_map₄ φ.symm c2 hq'
    rw [← hy, show (MulAut.conjNormal.comp m) a (φ y) = φ (κ a y) from Subtype.ext (hk a y).symm] at this
    exact hq (φ.symm q) (by simpa using this)
  refine ⟨k, fd, le_antisymm (fun s hs => ?_) ?_, ?_⟩
  · obtain ⟨e, he⟩ := h3.comp ms ⟨s, hs⟩
    exact ⟨e, (mr e).symm.trans (congrArg Subtype.val he)⟩
  · rintro _ ⟨e, rfl⟩
    exact mr e ▸ (π (m e)).2
  have cy : ∀ y, φ.symm '' Cyc y = Cyc (φ.symm y) := fun y => Set.Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact map_mem_cyc_map₄ _ c2 hz)
    fun z hz => ⟨φ z, by simpa using map_mem_cyc_map₄ _ c1 hz, by simp⟩
  convert tc p {p} _ Q k _ k _ φ.symm (.refl _) (.refl _) _ _ _ c2 (fun _ => rfl) ?_ (cv p k _ E' π.ker.subtype π g 1 _ _ _ fd hp h4 h2 continuous_subtype_val
    Subtype.val_injective h3 π.ker.range_subtype.symm h5 (CrossedProductExtension.localTheoremOneCusp_holds₂ p hp _ E' π g 1 _ _ _ h1 h2 h3 h4 h5 h6 h7 ns)) using 1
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
end ProPGrothendieck.SurfaceGroupOuterActions.K
