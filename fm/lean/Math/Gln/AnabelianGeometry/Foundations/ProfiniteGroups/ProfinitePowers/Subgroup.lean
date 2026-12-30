import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace AmbientProfinitePower

theorem isProfinitePow_coe_of_subgroup {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) {x y : H} {a : ProfiniteInteger}
    (h : IsProfinitePow x a y) : IsProfinitePow (x : G) a (y : G) := by
  intro N hN hi
  have := hN.2
  have hd : (N.subgroupOf H).index ∣ N.index := Subgroup.relIndex_dvd_index_of_normal N H
  have hi' : 0 < (N.subgroupOf H).index := Nat.pos_of_dvd_of_pos hd hi
  have hN' : IsOpenNormalSubgroup (N.subgroupOf H) := by
    refine ⟨?_, inferInstance⟩
    rw [Subgroup.coe_subgroupOf]
    exact continuous_subtype_val.isOpen_preimage _ hN.1
  refine ⟨(a.1 ⟨N.index, hi⟩).val, ?_, ?_⟩
  · have : NeZero N.index := ⟨hi.ne'⟩
    exact ZMod.natCast_zmod_val (n := N.index) _
  have hk : (((a.1 ⟨N.index, hi⟩).val : ℕ) : ZMod (N.subgroupOf H).index) =
      a.1 ⟨(N.subgroupOf H).index, hi'⟩ := by
    have : NeZero N.index := ⟨hi.ne'⟩
    have e := HE.natCast_zmod_val_eq_castHom N.index _ hd (a.1 (⟨N.index, hi⟩ : ℕ+))
    exact e.trans (a.2 ⟨_, hi'⟩ ⟨N.index, hi⟩ hd)
  · have := HE.inv_mul_pow_mem_of_index_congr h _ hN' hi' _ hk
    rw [Subgroup.mem_subgroupOf] at this
    simpa using this

end AmbientProfinitePower
end G
end PadicSections

end
