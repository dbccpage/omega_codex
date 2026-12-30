import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem subset_of_puncturedLine_inclusion {S S' : Set ℂ} (i : C(Lf S', Lf S))
    (hi : ∀ z, (i z).1 = z.1) : S ⊆ S' := by
  intro s hs
  by_contra h
  have := (i ⟨s, h⟩).2
  rw [hi] at this
  exact this hs

theorem finiteFillingImplication_holds : finiteFillingImplication := by
  intro hFi S S' i x N hS' hi hN _ hnorm hcirc g hg hgi
  have hsub := subset_of_puncturedLine_inclusion i hi
  have : Finite S' := hS'.to_subtype
  let a : PlaneConfiguration S' := ⟨Subtype.val, Subtype.val_injective⟩
  let j : {s : S' // s.1 ∈ S} ↪ S' := ⟨Subtype.val, Subtype.val_injective⟩
  have p1 : ∀ z : Lf S', z.1 ∉ Set.range a.1 := by
    rintro z ⟨k, hk⟩; exact z.2 (hk ▸ k.2)
  have p2 : ∀ z : PuncturedLine a, z.1 ∉ S' := fun z h => z.2 ⟨⟨z.1, h⟩, rfl⟩
  have p3 : ∀ z : Lf S, z.1 ∉ Set.range (forgetConfiguration j a).1 := by
    rintro z ⟨k, hk⟩; exact z.2 (hk ▸ k.2)
  let e : C(Lf S', PuncturedLine a) := ⟨fun z => ⟨z.1, p1 z⟩, continuous_subtype_val.subtype_mk p1⟩
  let e' : C(PuncturedLine a, Lf S') := ⟨fun z => ⟨z.1, p2 z⟩, continuous_subtype_val.subtype_mk p2⟩
  let f' : C(Lf S, PuncturedLine (forgetConfiguration j a)) := ⟨fun z => ⟨z.1, p3 z⟩, continuous_subtype_val.subtype_mk p3⟩
  have hee : e'.comp e = ContinuousMap.id _ := by ext z; rfl
  have hfe : f'.comp (i.comp e') = fill j a := by
    ext z; simp [f', e', fill, hi]
  set g0 := profinitePathMap e g with hg0
  have hg0P : g0 ∈ P (e x) (e x) := P.map e hg
  have hfill : profinitePathMap (fill j a) g0 = 1 := by
    rw [← hfe, profinitePathMap_comp, profinitePathMap_comp, hg0, ← profinitePathMap_comp e' e, hee, gmap_id_apply, hgi, map_one]
  have hmem := ((hFi S' _ j a (e x) (e x)).2 g0 (mem_Pi.2 hg0P)).1 hfill
  have hback : profinitePathMap e' g0 = g := by rw [hg0, ← profinitePathMap_comp, hee, gmap_id_apply]
  rw [← hback]
  let N' : Subgroup (G (PuncturedLine a)) := N.comap (profinitePathMap e').toMonoidHom
  have hN' : IsClosed (N' : Set (G (PuncturedLine a))) := hN.preimage (profinitePathMap e').continuous
  suffices hle : (Subgroup.closure {c | ∃ k, k ∉ Set.range j ∧ IsCuspLoop a k (e x) c}).topologicalClosure ≤ N' from
    hle hmem
  refine Subgroup.topologicalClosure_minimal _ ?_ hN'
  rw [Subgroup.closure_le]
  rintro c ⟨k, hk, b, γ, hsep, hγ, t, ht, rfl⟩
  show profinitePathMap e' (t * cls γ * t⁻¹) ∈ N
  rw [map_mul, map_mul, map_inv, gmap_cls_eq_cls_map]
  set γ' := γ.map e'.continuous
  have hkS : k.1 ∉ S := fun h => hk ⟨⟨k, h⟩, rfl⟩
  have hC : Circ k.1 γ' := by
    refine ⟨k.2, ?_, ?_⟩
    · intro s hs hne
      exact hsep ⟨s, hs⟩ (fun h => hne (congrArg Subtype.val h))
    · intro u
      show (γ u).1 = _
      rw [hγ u]; rfl
  obtain ⟨ε, hε, hεN⟩ := hcirc k.1 k.2 hkS (e' b) γ' hC
  have ht' : profinitePathMap e' t ∈ P (e' b) x := P.map e' ht
  have hc : profinitePathMap e' t * ε⁻¹ ∈ ProfiniteFundamentalGroup x := mem_Pi.2 (P.mul ht' (P.inv hε))
  have := hnorm _ hc _ hεN
  convert this using 1
  group
