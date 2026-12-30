import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Lift
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Deck
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem eq_on_paths_of_eq_on_cls {Y H : Type} [TopologicalSpace Y] [TopologicalSpace H] [T2Space H] {x z : Y}
    {f g : G Y → H} (hf : ContinuousOn f (P x z)) (hg : ContinuousOn g (P x z))
    (h : ∀ p : Path x z, f (cls p) = g (cls p)) : ∀ y ∈ P x z, f y = g y :=
  Set.EqOn.of_subset_closure (s := PathClassesBetween x z) (by rintro _ ⟨p, rfl⟩; exact h p) hf hg subset_closure
    subset_rfl

private theorem eq_of_isDeckRelated {K : Type} {x y z : X K} {g s t} (h : IsDeckRelated x y g s t) (h' : IsDeckRelated x z g s t) :
    y = z :=
  Subtype.ext (Prod.ext (smul_left_cancel g (h.2.1.symm.trans h'.2.1))
    (funext fun i => (h.2.2 i).trans (h'.2.2 i).symm))

private theorem monodromy_conj_discrete_path (e : El) (K : Type) [Finite K] (x x' : X K) (u : K) (p : Path x x')
    (l : Path (e.Wm K x) (e.Wm K x)) :
    e.om x' u (e.w (cls p) * cls l * (e.w (cls p))⁻¹) = e.om x u (cls l) := by
  obtain ⟨z, q, hz, hq⟩ := exists_lift_loop_valueMap e K x l
  obtain ⟨g, s, t, hd⟩ := (e.cov.fib K x z).1 hz.symm
  obtain ⟨h, hh⟩ := exists_deckMap_of_gammaTwo K g s t hd.1
  obtain rfl : z = h x := eq_of_isDeckRelated hd (hh x)
  have h1 := e.auxiliaryActionDatum K x' (h x') (p.symm.trans (q.trans (p.map h.continuous))) g s t u (hh x')
  have h2 := e.auxiliaryActionDatum K x (h x) q g s t u hd
  have h3 : profinitePathMap (e.Wm K) (cls (p.map h.continuous)) = profinitePathMap (e.Wm K) (cls p) := by
    rw [gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun a => ((e.cov.fib K (p a) (h (p a))).2 ⟨g, s, t, hh _⟩).symm
  rw [cls_trans, cls_trans, cls_symm, map_mul, map_mul, map_inv, h3] at h1
  rw [← hq]
  exact h1.trans h2.symm

theorem monodromy_conj_path (e : El) (K : Type) [Finite K] (x x' : X K) (u : K) : ∀ p ∈ P x x', ∀ y ∈ ProfiniteFundamentalGroup (e.Wm K x),
    e.om x' u (e.w p * y * (e.w p)⁻¹) = e.om x u y := by
  have hm : ∀ p ∈ P x x', ∀ y ∈ P (e.Wm K x) (e.Wm K x),
      e.w p * y * (e.w p)⁻¹ ∈ ProfiniteFundamentalGroup (e.Wm K x') := fun p hp y hy =>
    mem_Pi.2 (P.mul (P.mul (P.map (e.Wm K) hp) hy) (P.inv (P.map (e.Wm K) hp)))
  have hw : Continuous (e.w : G (X K) → G (MM K)) := (profinitePathMap (e.Wm K)).continuous
  intro p hp y hy
  refine eq_on_paths_of_eq_on_cls (f := fun y => e.om x' u (e.w p * y * (e.w p)⁻¹)) (g := e.om x u) ?_ ?_ (fun l => ?_)
    y (mem_Pi.1 hy)
  · exact (e.omega_compatibility K x' u).1.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      fun y hy => hm p hp y hy
  · exact (e.omega_compatibility K x u).1.mono fun y hy => mem_Pi.2 hy
  · refine eq_on_paths_of_eq_on_cls (f := fun p => e.om x' u (e.w p * cls l * (e.w p)⁻¹)) (g := fun _ => e.om x u (cls l))
      ?_ continuousOn_const (fun q => monodromy_conj_discrete_path e K x x' u q l) p hp
    exact (e.omega_compatibility K x' u).1.comp ((hw.mul continuous_const).mul hw.inv).continuousOn
      fun p hp => hm p hp _ (cls_mem l)

end PadicSections.GrothendieckTeichmullerTheory.R
