import Aleph.«0.2.4.0.12.PrimitiveWitness»
import Aleph.«0.0.2.1.3.PositiveApartness»

/-!
# Aleph.«0.2.4.0.13.PrimitiveWitnessCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/PrimitiveWitnessCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

set_option autoImplicit false
namespace OmegaCodexEschaton.PrimitiveWitnessCompat

open OmegaCodexEschaton.PrimitiveWitness

theorem frozen_inequality : type_of% @PrimDiff.irrefl_witness_ne :=
  by
    intro X r hi a b h
    exact irrefl_witness_ne hi h

theorem frozen_loop : type_of% @PrimDiff.selfdiff_consistent := selfdiff_consistent

theorem frozen_absence : type_of% @PrimDiff.meta_diff_without_assertion := meta_diff_without_assertion

theorem frozen_collapse {Y : Type} (c : Bool → Y) :
    PrimDiff.CollapseCollision PrimDiff.D2 c ↔ PrimDiff.CollapseCollision PrimDiff.S2 c := by
  have equiv : ∀ x y, OmegaCodex.PrimitiveDifference.S2 x y ↔ PrimDiff.S2 x y :=
    OmegaCodex.PrimitiveDifference.S2_legacy_reading
  constructor
  · intro h
    obtain ⟨x, y, hxy, hc⟩ := (D2_S2_collapse_equiv c).mp h
    exact ⟨x, y, (equiv x y).mp hxy, hc⟩
  · rintro ⟨x, y, hxy, hc⟩
    exact (D2_S2_collapse_equiv c).mpr ⟨x, y, (equiv x y).mpr hxy, hc⟩

theorem candidate_iff (S : PrimitiveCore.Setting) :
    PrimitiveCore.A S ↔ WitnessedIrrefl S.r S.a S.b := Iff.rfl

theorem candidate_noncollapse : type_of% @PrimitiveCore.imp_a_d := by
  intro S h
  exact (PrimitiveCore.D_iff_ne S).mpr (irrefl_witness_ne h.2 h.1)

theorem frozen_equivalence : type_of% @Apartness.indist_equivalence := by
  intro X r h
  have e := apart_complement_equivalence r h.irrefl h.symm h.cotrans
  exact ⟨e.refl, fun _ _ hxy => e.symm hxy, fun _ _ _ hxy hyz => e.trans hxy hyz⟩

theorem frozen_three : type_of% @Apartness.symm_without_cotrans_breaks_trans :=
  nontransitive_complement

#print axioms frozen_inequality
#print axioms frozen_loop
#print axioms frozen_absence
#print axioms frozen_collapse
#print axioms candidate_iff
#print axioms candidate_noncollapse
#print axioms frozen_equivalence
#print axioms frozen_three

end OmegaCodexEschaton.PrimitiveWitnessCompat
