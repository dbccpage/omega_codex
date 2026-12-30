import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.PerfectGroupsFactor

open Function Subgroup Topology
open GaussianFoundations.Lie (IsLie IsSimple)
open scoped commutatorElement

noncomputable section
namespace GeneralLinearForms.Unique
namespace FactorP
variable {G : Cpt} {H m : Subgroup G} [H.Normal] [(m.subgroupOf H).Normal]

def out (H m : Subgroup G) [H.Normal] [(m.subgroupOf H).Normal] : normalizer (m : Set G) →* MulAut (H ⧸ m.subgroupOf H) where
  toFun g := QuotientGroup.congr _ _ (MulAut.conjNormal g.1) (by
    ext x
    refine mem_map_equiv.trans ?_
    simpa [mem_subgroupOf] using (mem_normalizer_iff.1 (inv_mem g.2) x.1).symm)
  map_one' := MulEquiv.ext (QuotientGroup.forall_mk.2 fun x => by simp)
  map_mul' a b := MulEquiv.ext (QuotientGroup.forall_mk.2 fun x => by simp)

theorem out_mk (g : normalizer (m : Set G)) (x : H) : out H m g x = (MulAut.conjNormal g.1 x : H) := rfl

theorem continuous_conj (g : G) : Continuous (MulAut.conjNormal g : H → H) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem Inn_le (l : m ≤ H) : InnerActingSubgroup (QuotientGroup.mk' (m.subgroupOf H)) ≤ normalizer (m : Set G) := by
  have a : ∀ g ∈ InnerActingSubgroup (QuotientGroup.mk' (m.subgroupOf H)), ∀ x ∈ m, g * x * g⁻¹ ∈ m := by
    rintro g ⟨k, e⟩ x t
    have := e ⟨x, l t⟩
    rw [QuotientGroup.mk'_apply _ (⟨x, l t⟩ : H), (QuotientGroup.eq_one_iff (N := m.subgroupOf H) ⟨x, l t⟩).2 t, mul_one, mul_inv_cancel] at this
    exact (QuotientGroup.eq_one_iff (N := m.subgroupOf H) _).1 this
  refine fun g h => mem_normalizer_iff.2 fun x => ⟨a g h x, fun t => ?_⟩
  simpa [mul_assoc] using a _ (inv_mem h) _ t

theorem Inn_eq : (InnerActingSubgroup (QuotientGroup.mk' (m.subgroupOf H))).subgroupOf (normalizer (m : Set G)) = (MulAut.conj.range).comap (out H m) := by
  ext g
  constructor
  · rintro ⟨k, e⟩
    exact ⟨k, MulEquiv.ext (QuotientGroup.forall_mk.2 fun x => (e x).symm)⟩
  · rintro ⟨⟨k⟩, e⟩
    exact ⟨k, fun x => (DFunLike.congr_fun e (x : H ⧸ m.subgroupOf H)).symm⟩

instance instNormalMulAutRangeConj {L : Type} [Group L] : (MulAut.conj : L →* MulAut L).range.Normal := ⟨by
  rintro _ ⟨k, rfl⟩ a
  exact ⟨a k, MulEquiv.ext fun x => by simp⟩⟩

end FactorP
open FactorP

theorem s_factor (h45 : St_centre) (h55 : St_six) : St_factor := by
  intro G m hm
  have t := top_of_mem hm
  have l : m ≤ Der G := hm.1.2.1.le
  have := conn (G := G) h45
  have p := pf (G := G) h45
  have := t.normal
  have := (h45.2 G).2.1
  refine ⟨fun s hs z hz => ?_, InnerActingSubgroup (QuotientGroup.mk' (m.subgroupOf (Der G))), normalizer (m : Set G), fun g => ?_, ?_, Inn_le l, fun g hg x => ?_, ?_, ?_⟩
  · obtain ⟨z₁, a, b, c⟩ := Top.split (K := DerivedCompactGroup G) h45 p t (fun n : Subgroup G => n.subgroupOf (Der G)) s (fun n u => ⟨top_of_mem (hs n u).1, fun e => (hs n u).2 (by
      rw [← map_subgroupOf_eq_of_le l, ← e, map_subgroupOf_eq_of_le (hs n u).1.1.2.1.le])⟩) ((mem_center h45 ⟨z, hz.2⟩).2 hz.1)
    exact ⟨z₁, ⟨(mem_center h45 _).1 a, z₁.2⟩, (mem_Nn l _).1 b, fun n u => (mem_Nn (hs n u).1.1.2.1.le _).1 (c n u)⟩
  · exact mem_normalizer_iff.trans (forall_congr' fun _ => Iff.comm)
  · obtain ⟨d, ρ, i⟩ := simple_faithful (L := (DerivedCompactGroup G).quot _ t.closed) (Top.simple (K := DerivedCompactGroup G) p t)
    exact isOpen_Inn h45 _ (ρ.comp (proj _)) fun x e => i (e.trans (map_one ρ).symm)
  · have n : ((InnerActingSubgroup (QuotientGroup.mk' (m.subgroupOf (Der G)))).subgroupOf (normalizer (m : Set G))).Normal := Inn_eq (H := Der G) (m := m) ▸ inferInstance
    have a : ∀ g ∈ normalizer (m : Set G), ∀ x ∈ InnerActingSubgroup (QuotientGroup.mk' (m.subgroupOf (Der G))), g * x * g⁻¹ ∈ InnerActingSubgroup (QuotientGroup.mk' (m.subgroupOf (Der G))) :=
      fun g hg x hx => n.conj_mem ⟨x, Inn_le l hx⟩ hx ⟨g, hg⟩
    refine ⟨fun u => ?_, a g hg x⟩
    simpa [mul_assoc] using a _ (inv_mem hg) _ u
  · have s := Top.simple (K := DerivedCompactGroup G) p t
    obtain ⟨d, ρ, i⟩ := simple_faithful (L := (DerivedCompactGroup G).quot _ t.closed) s
    have : IsLie ((DerivedCompactGroup G).quot _ t.closed) := IsLie.of_injective ρ.toMonoidHom ρ.continuous i
    rw [relIndex, Inn_eq, index_comap]
    refine h55 ((DerivedCompactGroup G).quot _ t.closed) _ s ?_
    rintro _ ⟨g, rfl⟩
    exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp (continuous_conj g.1))
  · refine commutator_le.2 ?_
    rintro g ⟨k, e⟩ z hz
    have c : IsClosed (ClosedCommutatorWith (m.subgroupOf (Der G)) : Set (Der G)) := isClosed_topologicalClosure _
    have := p.eq ((QuotientGroup.mk' (ClosedCommutatorWith (m.subgroupOf (Der G)))).comp (MulAut.conjNormal g).toMonoidHom)
      ((QuotientGroup.mk' (ClosedCommutatorWith (m.subgroupOf (Der G)))).comp (MulAut.conj k).toMonoidHom) (QuotientGroup.continuous_mk.comp (continuous_conj g))
      (QuotientGroup.continuous_mk.comp (IsTopologicalGroup.continuous_conj k))
      (fun x => central (K := DerivedCompactGroup G) (x := MulAut.conjNormal g x * (k * x * k⁻¹)⁻¹) ((QuotientGroup.eq_one_iff _).1 (mul_inv_eq_one.2 (e x)))) ⟨z, hz.2⟩
    have u : MulAut.conjNormal g (⟨z, hz.2⟩ : Der G) * (k * ⟨z, hz.2⟩ * k⁻¹)⁻¹ ∈ ClosedCommutatorWith (m.subgroupOf (Der G)) := (QuotientGroup.eq_one_iff _).1 (mul_inv_eq_one.2 this)
    rw [mem_center_iff.1 ((mem_center h45 ⟨z, hz.2⟩).2 hz.1) k, mul_inv_cancel_right] at u
    exact (mem_Nn l _).1 u

end GeneralLinearForms.Unique
