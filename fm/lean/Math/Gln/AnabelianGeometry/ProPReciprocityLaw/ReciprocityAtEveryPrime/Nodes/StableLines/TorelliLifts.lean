import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.LevelCompletion
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.TorelliCommutatorsAtCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
open Filter Topology Module Density.Torelli

attribute [local instance] Descent.Levels.compactSpace_openSubgroup

variable {p n : ℕ} [Fact p.Prime] {D J Q : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {z : J → D}
  {C : PuncturedCurve p z} {U : OpenNormalSubgroup D}

theorem conj_mem_powerCommutators (γ : D) (α) (h : α ∈ powerCommutators n (C.torelli U)) :
    MulAut.conjNormal γ * α * (MulAut.conjNormal γ)⁻¹ ∈ powerCommutators n (C.torelli U) := by
  have hβ := conjNormal_mem_monodromy (C := C) (U := U) γ
  generalize (MulAut.conjNormal γ : MulAut U.toSubgroup) = β at hβ ⊢
  refine powerCommutators_le_comap (MulAut.conj β).toMonoidHom (fun a ha => ?_) dvd_rfl h
  refine ⟨mul_mem (mul_mem hβ ha.1) ((C.monodromy U).inv_mem hβ), fun y => ?_⟩
  have : β _ ∈ (commutator U.toSubgroup).topologicalClosure :=
    map_mem_closure (C.continuous_of_mem_monodromy hβ) (ha.2 (β⁻¹ y))
      (Subgroup.characteristic_iff_le_comap.1 (inferInstance : (commutator U.toSubgroup).Characteristic) β)
  simpa using this

variable [CompactSpace D] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q]
  {Y : Curve p (PadicAlgCl p) Q} {q : U.toSubgroup →* Q} {θ : Character p Q} (h : IsCompletionOfLevel C U Y q)
include h

theorem IsCompletionOfLevel.comap_commutator_le : (commutator Q).topologicalClosure.comap q ≤
    (commutator U.toSubgroup ⊔ Subgroup.closure {x : U.toSubgroup | x.1 ∈ cuspidal z}).topologicalClosure := by
  refine (Subgroup.comap_mono (Subgroup.topologicalClosure_minimal _ ?_ ?_)).trans
    (Subgroup.comap_map_eq_self (h.ker.trans_le (Subgroup.topologicalClosure_mono le_sup_right))).le
  · refine le_trans ?_ (Subgroup.map_mono (le_sup_left.trans (Subgroup.le_topologicalClosure _)))
    rw [map_commutator_eq, MonoidHom.range_eq_top.2 h.isQuotientMap.surjective, commutator_def]
  · exact h.isQuotientMap.continuous.isClosedMap _ isClosed_closure

theorem IsCompletionOfLevel.exists_hasNoInvariants [TotallyDisconnectedSpace D] (hθ : IsOpen (θ.ker : Set Q)) (large : IsLargeAt Y θ)
    (hn : 0 < n) : ∃ M, HasNoInvariants θ M ∧ ∀ β ∈ M, FixesCharacter θ β ∧
      ∃ α ∈ (powerCommutators n (C.torelli U) : Set (MulAut U.toSubgroup)), Continuous α ∧ ∀ x, q (α x) = β (q x) := by
  let Γ : Subgroup (MulAut U.toSubgroup × MulAut Q) := (C.monodromy U).prod (part Y) ⊓
    { carrier := {a | ∀ x, q (a.1 x) = a.2 (q x)}
      one_mem' _ := rfl
      mul_mem' {a _} ha hb x := (ha _).trans (congrArg a.2 (hb x))
      inv_mem' {a} ha x := a.2.injective ((ha _).symm.trans (by simp)) }
  refine ⟨_, large Γ ((MonoidHom.snd ..).comp Γ.subtype) (·.2.1.2)
    (h.lifts.mono fun σ ⟨α, hα, e⟩ hσ => ⟨⟨(α, Y.aut σ), ⟨hα, hσ⟩, e⟩, rfl⟩)
    (n * U.toSubgroup.index.factorial) (by positivity) 3, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨fixesCharacter hθ ⟨_, a.2.1.2⟩, a.1.1, ?_, C.continuous_of_mem_monodromy a.2.1.1, a.2.2⟩
  refine powerCommutators_le_comap ((MonoidHom.fst ..).comp Γ.subtype) ?_ (dvd_mul_right ..) ha
  refine (powerCommutators_le_comap _ (powerCommutators_le_comap _ ?_ (dvd_mul_left ..)) (one_dvd _)).trans
    (Subgroup.comap_mono (powerCommutators_le_torelli C U))
  refine fun b _ => ⟨b.2.1.1, fun y => h.comap_commutator_le ?_⟩
  rw [Subgroup.mem_comap, map_mul, map_inv]
  exact b.2.2 y ▸ b.2.1.2.2 (q y)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
