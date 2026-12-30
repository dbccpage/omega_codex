import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part09

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas
section
variable {P Q ι : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
  [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q]

theorem FreeProfiniteUniversal.of (x : ι → P) (i : ι) : fr x (Hat.of (FreeGroup.of i)) = x i := by
  simp [fr, Hat.lift_of]

theorem FreeProfiniteUniversal.ext (h : P1.All) (f g : Hat (FreeGroup ι) →ₜ* P)
    (e : ∀ i, f (Hat.of (FreeGroup.of i)) = g (Hat.of (FreeGroup.of i))) : f = g := by
  refine (h.ext _ P).1 f g fun w => ?_
  have : f.toMonoidHom.comp Hat.of = g.toMonoidHom.comp Hat.of := FreeGroup.ext_hom _ _ e
  exact DFunLike.congr_fun this w

theorem FreeProfiniteUniversal.range (h : P1.All) (x : ι → P) : Set.range (fr x) = cl (Set.range x) := by
  rw [fr, (h.ext _ P).2, ← MonoidHom.coe_range, FreeGroup.range_lift_eq_closure, cl, cl,
    Subgroup.closure_eq]

theorem FreeProfiniteUniversal.comp (h : P1.All) (f : P →ₜ* Q) (x : ι → P) (w : Hat (FreeGroup ι)) :
    fr (f ∘ x) w = f (fr x w) := by
  have : fr (f ∘ x) = f.comp (fr x) := FreeProfiniteUniversal.ext h _ _ fun i => by
    change _ = f (fr x _)
    rw [FreeProfiniteUniversal.of, FreeProfiniteUniversal.of]; rfl
  rw [this]; rfl

theorem FreeProfiniteUniversal.univ (h : P1.All) (x : ι → P) (hx : Free x) (y : ι → Q) :
    ∃ f : cl (Set.range x) →ₜ* Q, ∀ i h, f ⟨x i, h⟩ = y i := by
  have hm : ∀ w, (fr x).toMonoidHom w ∈ cl (Set.range x) := fun w => by
    rw [← SetLike.mem_coe, ← FreeProfiniteUniversal.range h]; exact ⟨w, rfl⟩
  have hb : Function.Bijective ((fr x).toMonoidHom.codRestrict _ hm) := by
    refine ⟨fun a b e => hx (congrArg Subtype.val e), fun p => ?_⟩
    have hp : p.1 ∈ Set.range (fr x) := by rw [FreeProfiniteUniversal.range h]; exact p.2
    obtain ⟨w, hw⟩ := hp
    exact ⟨w, Subtype.ext hw⟩
  let e := MulEquiv.ofBijective _ hb
  have hc : Continuous e.toEquiv := (fr x).continuous.subtype_mk hm
  have hc' : Continuous e.symm := hc.continuous_symm_of_equiv_compact_to_t2
  refine ⟨⟨(fr y).toMonoidHom.comp e.symm.toMonoidHom, (fr y).continuous.comp hc'⟩, fun i hi => ?_⟩
  have : e.symm ⟨x i, hi⟩ = Hat.of (FreeGroup.of i) :=
    e.symm_apply_eq.2 (Subtype.ext (FreeProfiniteUniversal.of x i).symm)
  change fr y (e.symm ⟨x i, hi⟩) = _
  rw [this, FreeProfiniteUniversal.of]

theorem FreeProfiniteUniversal.sub (h : P1.All) (x : ι → P) (hx : Free x) (κ : Type) (j : κ ↪ ι) :
    Free (x ∘ j) := by
  classical
  let r : FreeGroup ι →* FreeGroup κ := FreeGroup.lift (Function.extend j FreeGroup.of 1)
  have hr : ∀ k, r (FreeGroup.map j k) = k := fun k => by
    have : r.comp (FreeGroup.map j) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun a => by
      simp [r, j.injective.extend_apply]
    exact DFunLike.congr_fun this k
  have hi := h.lex _ _ (FreeGroup.map j) (Function.LeftInverse.injective hr)
    (Or.inr (Or.inl ⟨r, hr⟩))
  have : fr (x ∘ j) = (fr x).comp (Hat.map (FreeGroup.map j)) := FreeProfiniteUniversal.ext h _ _ fun i => by
    change _ = fr x (Hat.lift _ _)
    rw [FreeProfiniteUniversal.of, Hat.lift_of, MonoidHom.comp_apply, FreeGroup.map.of, FreeProfiniteUniversal.of]; rfl
  rw [Free, this]
  exact fun a b e => hi (hx e)

theorem FreeProfiniteUniversal.hopf (h : P1.All) [Finite ι] (x : ι → P) (hx : Free x) (y : ι → P)
    (e : cl (Set.range y) = cl (Set.range x)) : Free y := by
  have hy : ∀ i, y i ∈ Set.range (fr x) := fun i => by
    rw [FreeProfiniteUniversal.range h, ← e, ← FreeProfiniteUniversal.range h]; exact ⟨_, FreeProfiniteUniversal.of y i⟩
  choose w hw using hy
  have hc : ∀ a, fr y a = fr x (fr w a) := fun a => by
    rw [← FreeProfiniteUniversal.comp h, show fr x ∘ w = y from funext hw]
  have hs : Function.Surjective (fr w) := fun a => by
    have : fr x a ∈ Set.range (fr y) := by
      rw [FreeProfiniteUniversal.range h, e, ← FreeProfiniteUniversal.range h]; exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hx (by rw [← hc, hb])⟩
  have ht : cl (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [← SetLike.mem_coe, ← FreeProfiniteUniversal.range h]
    exact hs a
  have hi := (h.hopf _ _ (Set.finite_range w) ht).2 _ hs
  intro a b hab
  exact hi (hx (by rw [← hc, ← hc, hab]))
end

theorem free_universal_of_residuallyFinite (h : P1.All) (hr : FreeGroupResiduallyFinite) : FreenessUniversalProperty₂ := by
  intro P Q ι _ _ _ _ _ _ x
  refine ⟨FreeProfiniteUniversal.range h x, FreeProfiniteUniversal.univ h x, fun f => ⟨fun hf => ⟨fun a b e => hf ?_, ?_⟩,
    fun hf a b e => ?_⟩, FreeProfiniteUniversal.sub h x, fun _ => FreeProfiniteUniversal.hopf h x, fun hx a b e => ?_⟩
  · rw [FreeProfiniteUniversal.comp h, FreeProfiniteUniversal.comp h, e]
  · rw [← FreeProfiniteUniversal.range h]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    rw [← FreeProfiniteUniversal.comp h, ← FreeProfiniteUniversal.comp h] at e
    rw [hf e]
  · rw [FreeProfiniteUniversal.comp h, FreeProfiniteUniversal.comp h] at e
    rw [← FreeProfiniteUniversal.range h] at hf
    exact hf.1 (hf.2 ⟨a, rfl⟩ ⟨b, rfl⟩ e)
  · refine hr ι (hx ?_)
    rw [fr, Hat.lift_of, Hat.lift_of, e]
end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
