import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Configuration
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Drinfeld
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.BraidAction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {g n : ℕ} {α β : Aut (ProSurface g n)}

namespace Admissible

theorem keepsCusps_one : KeepsCusps (1 : Aut (ProSurface g n)) :=
  keepsCusps_of_mem_braids (h := le_rfl) (one_mem _)

theorem isClosed_keepsCusps : IsClosed {α : Aut (ProSurface g n) | KeepsCusps α} := by
  convert isClosed_iInter fun i : Fin n => isClosed_mapsCusp (g := g) i i
  ext α
  simp [keepsCusps_iff]

variable (hyp : 2 < 2 * g + n)
include hyp

theorem mem_iff : outer α ∈ admissible g n ↔ ∃ φ, KeepsCusps α ∧ Extends α φ := by
  refine ⟨fun h => ?_, fun ⟨φ, h⟩ => ((admissible_tripodValue_iff hyp α φ).2 h).1⟩
  obtain ⟨hc, β, hβ, rfl⟩ := (admissible_iff hyp α).1 h
  exact (hβ.exists_extends hyp).imp fun _ h => ⟨hc, h⟩

def graph : ClosedSubgroup (Out (ProSurface g n) × Out Tripod) where
  carrier := {p | p.1 ∈ admissible g n ∧ TripodValue p.1 p.2}
  one_mem' := (admissible_tripodValue_iff hyp 1 1).2
    ⟨keepsCusps_one, extends_of_mem_braids (h := le_rfl) (one_mem _)⟩
  mul_mem' := by
    rintro ⟨⟨α⟩, ⟨φ⟩⟩ ⟨⟨β⟩, ⟨ψ⟩⟩ h h'
    obtain ⟨hc, h⟩ := (admissible_tripodValue_iff hyp α φ).1 h
    obtain ⟨hc', h'⟩ := (admissible_tripodValue_iff hyp β ψ).1 h'
    exact (admissible_tripodValue_iff hyp (α * β) (φ * ψ)).2 ⟨fun i => MapsCusp.mul (hc i) (hc' i), h.mul h'⟩
  inv_mem' := by
    rintro ⟨⟨α⟩, ⟨φ⟩⟩ h
    obtain ⟨hc, h⟩ := (admissible_tripodValue_iff hyp α φ).1 h
    exact (admissible_tripodValue_iff hyp α⁻¹ φ⁻¹).2 ⟨fun i => MapsCusp.inv (hc i), h.inv⟩
  isClosed' := by
    have hc := (continuous_outer (P := ProSurface g n)).prodMap (continuous_outer (P := Tripod))
    refine (hc.isClosedMap.isQuotientMap hc (outer_surjective.prodMap outer_surjective)).isClosed_preimage.1 ?_
    convert (isClosed_keepsCusps.preimage continuous_fst).inter (isClosed_extends (g := g) (n := n))
    exact Set.ext fun p => admissible_tripodValue_iff hyp p.1 p.2

theorem existsUnique_value {s} (hs : s ∈ admissible g n) : ∃! t, TripodValue s t := by
  obtain ⟨α, rfl⟩ := outer_surjective s
  obtain ⟨φ, h⟩ := (mem_iff hyp).1 hs
  exact ⟨_, ((admissible_tripodValue_iff hyp α φ).2 h).2, outer_surjective.forall.2 fun ψ h' =>
    ((admissible_tripodValue_iff hyp α ψ).1 ⟨hs, h'⟩).2.unique hyp h.2⟩

theorem eq_image : admissible g n = Prod.fst '' (graph hyp).carrier :=
  Set.ext fun s => ⟨fun hs => (existsUnique_value hyp hs).elim fun t ht _ => ⟨(s, t), ⟨hs, ht⟩, rfl⟩,
    fun ⟨_, h, e⟩ => e ▸ h.1⟩

theorem isClosed : IsClosed (admissible g n) :=
  eq_image hyp ▸ continuous_fst.isClosedMap _ (graph hyp).isClosed'

theorem value_mem {φ} (h : Extends α φ) : outer φ ∈ grothendieckTeichmuller :=
  (h.value hyp).2.mem_grothendieckTeichmuller (h.value hyp).1

theorem birman (β t) : outer β ∈ admissible g (n + 1) ∧ TripodValue (outer β) t ↔
    ∃ α, IsLift (n.le_add_right 1) α β ∧ outer α ∈ admissible g n ∧ TripodValue (outer α) t := by
  obtain ⟨φ, rfl⟩ := outer_surjective t
  simp only [admissible_tripodValue_iff hyp, admissible_tripodValue_iff (show 2 < 2 * g + (n + 1) by omega)]
  constructor
  · rintro ⟨hc, h⟩
    obtain ⟨α, hα⟩ := h.exists_isStep hyp (hc _)
    exact ⟨α, ⟨(extension_iff hyp _ β).2 hα.normalises, hc, hα.fill_apply⟩,
      (hα.keepsCusps_iff hyp).1 hc, h.fill hyp _ hα.fill_apply⟩
  · rintro ⟨α, ⟨he, hc, hf⟩, -, h⟩
    exact ⟨hc, h.step hyp ⟨hf, ⟨1, hc⟩, hc _, (extension_iff hyp _ β).1 he⟩⟩

theorem closure_mappingClasses_subset : closure (mappingClasses g n) ⊆ dualGroup g n := by
  refine closure_minimal ?_ ((graph hyp).isClosed'.preimage (f := (·, 1)) (by fun_prop))
  rintro _ ⟨α, ⟨f, hf, h⟩, rfl⟩
  have e : ∀ x, hat fillLast (hatAut f x) = α (hat fillLast x) := Completion.ext (by simp [h])
  exact (admissible_tripodValue_iff hyp α 1).2
    ⟨fun i => (mapsCusp_hatAut (hf _)).of_fill _ e, (extends_hatAut f 1 hf).fill hyp _ e⟩

omit hyp

theorem tripod_eq : admissible 0 3 = grothendieckTeichmuller := by
  refine subset_antisymm (outer_surjective.forall.2 fun α hα => ?_) ?_
  · obtain ⟨φ, hc, h⟩ := (mem_iff (by omega)).1 hα
    exact h.outer_eq hc ▸ value_mem (by omega) h
  · rintro _ ⟨φ, ⟨m, f, h⟩, rfl⟩
    exact (mem_iff (by omega)).2 ⟨φ, h.extends⟩

theorem tripodValue_self : ∀ s ∈ admissible 0 3, TripodValue s s := by
  rw [tripod_eq]
  rintro _ ⟨φ, ⟨m, f, h⟩, rfl⟩
  exact ((admissible_tripodValue_iff (by omega) φ φ).2 h.extends).2

variable (g n) in
def limits : Subgroup (Aut (ProSurface g n)) := ((PureAut g n).map hatAut).topologicalClosure

theorem braids_le_limits {m : ℕ} (h : m ≤ n) : braids g h ≤ limits g n :=
  Subgroup.topologicalClosure_mono (Subgroup.map_mono fun _ hf => hf.1)

theorem exists_lift_pureAut {f} (hf : f ∈ PureAut g (n + 1)) :
    ∃ f' ∈ PureAut g (n + 2), ∀ x, fillLast (f' x) = f (fillLast x) := by
  obtain ⟨f', h, hl, hc⟩ := exists_lift_mappingClass f 1 hf
  exact ⟨f', Fin.lastCases (by rw [hl]) hc, h⟩

theorem outer_mem_of_mem_limits {α} (h : α ∈ limits g (n + 1)) : outer α ∈ closure (mappingClasses g (n + 1)) := by
  refine map_mem_closure continuous_outer h ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', e⟩ := exists_lift_pureAut hf
  exact ⟨_, ⟨f', hf', fun x => by rw [hatAut_η, e]⟩, rfl⟩

theorem exists_lift_limits {α} (h : α ∈ limits g (n + 1)) :
    ∃ β ∈ limits g (n + 2), ∀ x, hat fillLast (β x) = α (hat fillLast x) := by
  have hS : IsClosed (Prod.snd ⁻¹' (limits g (n + 2) : Set _) ∩ ⋂ x,
      {p : Aut (ProSurface g (n + 1)) × Aut _ | hat fillLast (p.2 x) = p.1 (hat fillLast x)}) :=
    (isClosed_closure.preimage continuous_snd).inter (isClosed_iInter fun x =>
      isClosed_eq ((map_continuous (hat fillLast)).comp (Aut.continuous_apply x).snd') (Aut.continuous_apply _).fst')
  obtain ⟨p, hp, rfl⟩ := closure_minimal (by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨f', hf', e⟩ := exists_lift_pureAut hf
    have : ∀ x, hat fillLast (hatAut f' x) = hatAut f (hat fillLast x) := Completion.ext (by simp [e])
    exact ⟨(_, hatAut f'), ⟨subset_closure ⟨f', hf', rfl⟩, Set.mem_iInter.2 this⟩, rfl⟩)
    (continuous_fst.isClosedMap _ hS) h
  exact ⟨p.2, hp.1, Set.mem_iInter.1 hp.2⟩

theorem mem_limits (hn : 2 ≤ n) {β : Aut (ProSurface 0 (n + 1))} (hc : KeepsCusps β) (h : Extends β 1) :
    β ∈ limits 0 (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨γ, rfl⟩ := outer_eq_outer.1 (h.outer_eq hc)
    exact braids_le_limits le_rfl (innerAut_mem_braids _ γ)
  | succ n hn ih =>
    have hyp : 2 < 2 * 0 + (n + 1) := by omega
    obtain ⟨α, hα⟩ := h.exists_isStep hyp (hc _)
    obtain ⟨β', hβ', e⟩ := exists_lift_limits (ih ((hα.keepsCusps_iff hyp).1 hc) (h.fill hyp _ hα.fill_apply))
    obtain ⟨hc', h'⟩ := (admissible_tripodValue_iff (by omega) β' 1).1
      (closure_mappingClasses_subset (by omega) (outer_mem_of_mem_limits hβ'))
    obtain ⟨_, hα'⟩ := h'.exists_isStep hyp (hc' _)
    have : IsStep (inn 1) (β * β'⁻¹) := by
      simpa using hα.mul (IsStep.inv ⟨e, hα'.permutes, hα'.last, hα'.normalises⟩)
    simpa using mul_mem (braids_le_limits _ (this.mem_pushes hyp)) hβ'

theorem genusZero (hyp : 2 < 2 * 0 + n) : closure (mappingClasses 0 n) = dualGroup 0 n := by
  refine (closure_mappingClasses_subset hyp).antisymm (outer_surjective.forall.2 fun α hα => ?_)
  obtain ⟨hc, h⟩ := (admissible_tripodValue_iff hyp α 1).1 hα
  obtain ⟨n, rfl⟩ := n.exists_eq_add_one_of_ne_zero (by omega)
  exact outer_mem_of_mem_limits (mem_limits (by omega) hc h)

end Admissible
open Admissible

def admissibleGroup (hyp : 2 < 2 * g + n) : Subgroup (Out (ProSurface g n)) :=
  ((Admissible.graph hyp).toSubgroup.map (.fst _ _)).copy _ (eq_image hyp)

def grothendieckTeichmullerGroup : Subgroup (Out Tripod) :=
  (admissibleGroup (by omega)).copy grothendieckTeichmuller tripod_eq.symm

theorem exists_tripodMap (hyp : 2 < 2 * g + n) : ∃ T : admissibleGroup hyp →ₜ* grothendieckTeichmullerGroup,
    ∀ (s : admissibleGroup hyp) t, TripodValue s.1 t ↔ T s = t := by
  choose T hT hu using fun s : admissibleGroup hyp => existsUnique_value hyp s.2
  have graph_iff (s t) : T s = t ↔ (s.1, t) ∈ Admissible.graph hyp :=
    ⟨fun h => ⟨s.2, h ▸ hT s⟩, fun h => (hu s t h.2).symm⟩
  have mem (s) : T s ∈ grothendieckTeichmuller := by
    obtain ⟨α, _, φ, hα, hφ, -⟩ := hT s
    exact hφ ▸ value_mem hyp ((admissible_tripodValue_iff hyp α φ).1 (hα ▸ hφ ▸ ⟨s.2, hT s⟩)).2
  refine ⟨⟨.mk' (fun s => ⟨T s, mem s⟩) fun s s' => Subtype.ext ?_,
    Continuous.subtype_mk (continuous_of_isClosed_graph ?_) _⟩,
    fun s t => ((graph_iff s t).trans (and_iff_right s.2)).symm⟩
  · exact (graph_iff _ _).2 (mul_mem ((graph_iff s _).1 rfl) ((graph_iff s' _).1 rfl))
  · simp only [Function.graph, graph_iff]
    exact (Admissible.graph hyp).isClosed'.preimage (continuous_subtype_val.prodMap continuous_id)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
