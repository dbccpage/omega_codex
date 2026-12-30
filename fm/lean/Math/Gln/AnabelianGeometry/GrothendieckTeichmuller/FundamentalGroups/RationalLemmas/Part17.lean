import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part03

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem exists_isOpen_subgroup_of_relIndex_ne_zero (L : BaseFacts) {Y : Type} [TopologicalSpace Y] (y : Y) (A : Subgroup (PathGroupoidUniversalGroup Y))
    (h : A.relIndex (T.DiscreteFundamentalGroup y) ≠ 0) : ∃ O : Subgroup (G Y), IsOpen (O : Set (G Y)) ∧
      ∀ u ∈ T.DiscreteFundamentalGroup y, Hat.of u ∈ O → u ∈ A := by
  obtain ⟨r, t, ht, hr⟩ := (L.ta.hUBas Y).2.2 y
  have : (A.subgroupOf (T.DiscreteFundamentalGroup y)).FiniteIndex := ⟨h⟩
  let Q := T.DiscreteFundamentalGroup y ⧸ (A.subgroupOf (T.DiscreteFundamentalGroup y)).normalCore
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  let φ : G Y →ₜ* Q := Hat.lift ((QuotientGroup.mk' _).comp r)
  refine ⟨φ.toMonoidHom.ker, (isOpen_discrete {1}).preimage φ.continuous, fun u hu e => ?_⟩
  have e1 : r u ∈ (A.subgroupOf (T.DiscreteFundamentalGroup y)).normalCore :=
    (QuotientGroup.eq_one_iff _).1 ((Hat.lift_of _ u).symm.trans e)
  have e2 := ((hr y y u ((Set.ext_iff.1 ((L.ta.hUBas Y).1 y) u).1 hu)).1 (Joined.refl y)).2
  rw [ht, inv_one, one_mul, mul_one] at e2
  rw [← e2]; exact (A.subgroupOf (T.DiscreteFundamentalGroup y)).normalCore_le e1

theorem finiteIndexRelationClosure_of_lib (L : BaseFacts) : FiniteIndexRelationClosure := by
  intro P Y _ _ _ _ y Γ h1 h2 a ha
  refine ((L.p1.cl P P).2.2.2.1 _ a).2 fun N => ?_
  have : Finite (P ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  have ch : ∀ u : Γ.map (MonoidHom.snd _ _), ∃ b, (b, u.1) ∈ Γ := by
    rintro ⟨_, q, hq, rfl⟩; exact ⟨q.1, hq⟩
  choose f hf using ch
  obtain ⟨O, o1, o2⟩ := exists_isOpen_subgroup_of_relIndex_ne_zero L y ((Γ ⊓ N.toSubgroup.prod ⊤).map (MonoidHom.snd _ _))
    (Subgroup.relIndex_ne_zero_trans (idx_of _ (fun u => (f u : P ⧸ N.toSubgroup)) fun u v E =>
      ⟨_, ⟨Γ.mul_mem (Γ.inv_mem (hf u)) (hf v), QuotientGroup.eq.1 E, trivial⟩, rfl⟩) h2)
  obtain ⟨_, ⟨m1, m2⟩, ⟨b, u⟩, hb, rfl⟩ := mem_closure_iff.1 ha _
    ((N.isOpen'.preimage (f := fun b => b⁻¹ * a) (by fun_prop)).prod o1)
    ⟨by simp, one_mem O⟩
  obtain ⟨⟨b', _⟩, ⟨k1, k2, -⟩, rfl⟩ := o2 u (h1 ⟨_, hb, rfl⟩) m2
  refine ⟨b * b'⁻¹, by simpa using Γ.mul_mem hb (Γ.inv_mem k1), ?_⟩
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc]
  exact mul_mem k2 m1

theorem fi_of_lib (L : BaseFacts) : DeckGroupFact1 := by
  intro Y κ _ _ ⟨k0⟩ y A h
  refine Set.Subset.antisymm (fun g hg => mem_closure_iff.2 fun U hU gU => ?_)
    (Set.subset_iInter fun k => closure_mono (Set.image_mono (Set.iInter_subset _ k)))
  obtain ⟨O, o1, o2⟩ := exists_isOpen_subgroup_of_relIndex_ne_zero L y (⨅ k, A k) (Subgroup.relIndex_iInf_ne_zero fun k => (h k).2)
  have ch : ∀ k, ∃ u ∈ A k, Hat.of u ∈ U ∧ (Hat.of u)⁻¹ * g ∈ O := fun k => by
    obtain ⟨_, m, u, hu, rfl⟩ := mem_closure_iff.1 (Set.mem_iInter.1 hg k) _
      (hU.inter (o1.preimage (f := fun b => b⁻¹ * g) (by fun_prop))) ⟨gU, by simp⟩
    exact ⟨u, hu, m⟩
  choose u h1 h2 h3 using ch
  refine ⟨_, h2 k0, u k0, Set.mem_iInter.2 fun k => ?_, rfl⟩
  have := o2 _ (mul_mem (inv_mem ((h k).1 (h1 k))) ((h k0).1 (h1 k0)))
    (by simpa [mul_assoc] using mul_mem (h3 k) (inv_mem (h3 k0)))
  simpa using mul_mem (h1 k) (Subgroup.mem_iInf.1 this k)

end PadicSections.GrothendieckTeichmullerTheory.R
