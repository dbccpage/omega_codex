import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Extension
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Lift
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem res_cont {K K' : Type} (j : K' ↪ K) :
    Continuous fun z : X K => ((z.1.1, z.1.2 ∘ j) : ℍ × (K' → V)) := by
  have h1 : Continuous fun z : X K => z.1.1 := continuous_subtype_val.fst
  have h2 : Continuous fun z : X K => z.1.2 := continuous_subtype_val.snd
  exact h1.prodMk (continuous_pi fun a => (continuous_apply (j a)).comp h2)

private def res {K K' : Type} (j : K' ↪ K) : C(X K, X K') :=
  ⟨fun z => ⟨(z.1.1, z.1.2 ∘ j), fun i => z.2.1 (j i),
      fun a b hab => z.2.2 (j a) (j b) fun q => hab (j.injective q)⟩,
    (res_cont j).subtype_mk _⟩

private theorem res_comm (e : El) {K K' : Type} [Finite K] [Finite K'] (j : K' ↪ K) :
    (fg (sb j)).comp (e.Wm K) = (e.Wm K').comp (res j) := by
  ext z
  obtain ⟨a, ha, h1⟩ := e.cov.rep K z
  obtain ⟨b, hb, h2⟩ := e.cov.rep K' (res j z)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h1, h2, fg_mk]
  congr 1
  apply Subtype.ext
  funext k
  change a.1 (sb j k) = b.1 k
  rw [ha, hb]
  cases k <;> rfl

theorem monodromy_forget_subtuple (e : El) (K : Type) [Finite K] (x : X K) (K' : Type) [Finite K'] (j : K' ↪ K) (x' : X K')
    (i : K') (h : Sub j x x') : ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x), e.om x' i (profinitePathMap (fg (sb j)) y) = e.om x (j i) y := by
  have hx : x' = res j x := Subtype.ext (Prod.ext h.1 h.2)
  subst hx
  have hb : fg (sb j) (e.Wm K x) = e.Wm K' (res j x) := DFunLike.congr_fun (res_comm e j) x
  refine eq_on_profiniteFundamentalGroup_of_loops (f := fun y => e.om (res j x) i (profinitePathMap (fg (sb j)) y)) ?_ (e.omega_compatibility K x (j i)).1 ?_
  · refine (e.omega_compatibility K' (res j x) i).1.comp (profinitePathMap (fg (sb j))).continuous.continuousOn ?_
    intro y hy
    have := P.map (fg (sb j)) (mem_Pi.1 hy)
    rw [hb] at this
    exact mem_Pi.2 this
  · intro l
    obtain ⟨y, p, hy, hp⟩ := exists_lift_loop_valueMap e K x l
    obtain ⟨g, s, t, hd⟩ := (e.cov.fib K x y).1 hy.symm
    have hd' : IsDeckRelated (res j x) (res j y) g (s ∘ j) (t ∘ j) := ⟨hd.1, hd.2.1, fun a => hd.2.2 (j a)⟩
    rw [← hp, El.w, ← profinitePathMap_comp, res_comm, profinitePathMap_comp, gmap_cls_eq_cls_map (res j),
      e.auxiliaryActionDatum K' _ _ _ g _ _ i hd', e.auxiliaryActionDatum K x y p g s t (j i) hd]
    rfl

end PadicSections.GrothendieckTeichmullerTheory.R
