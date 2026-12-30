import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.Place.Specialization

open IsLocalRing

namespace FunctionField.PlaceOver

variable {k K S L : Type*} [CommRing k] [Field K] [Field S] [Field L] [Algebra k K] [Algebra k S]
  [Algebra S L]

def composite (φ : PlaceOver k K S) (w : ValuationSubring L) : ValuationSubring K where
  carrier := {a | a ∈ φ.ring ∧ algebraMap S L (φ.toSpecialization a) ∈ w}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb :=
    ⟨add_mem ha.1 hb.1, by simpa [φ.toSpecialization.map_add ha.1 hb.1] using add_mem ha.2 hb.2⟩
  mul_mem' ha hb :=
    ⟨mul_mem ha.1 hb.1, by simpa [φ.toSpecialization.map_mul ha.1 hb.1] using mul_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨neg_mem ha.1, by simpa [φ.toSpecialization.map_neg ha.1] using ha.2⟩
  mem_or_inv_mem' a := by
    wlog ha : a ∈ φ.ring generalizing a
    · simpa only [inv_inv] using (this a⁻¹ ((φ.ring.mem_or_inv_mem a).resolve_left ha)).symm
    obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
    · exact .inl ⟨ha, by simp [zero]⟩
    simpa [ha, φ.inv_mem ne, φ.toSpecialization.map_inv ha (φ.inv_mem ne)] using w.mem_or_inv_mem _

variable {φ : PlaceOver k K S} {w : ValuationSubring L} {a : K}

theorem mem_composite :
    a ∈ φ.composite w ↔ a ∈ φ.ring ∧ algebraMap S L (φ.toSpecialization a) ∈ w := Iff.rfl

theorem valuation_composite_lt_one_iff (ha : a ∈ φ.ring) :
    (φ.composite w).valuation a < 1 ↔ w.valuation (algebraMap S L (φ.toSpecialization a)) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
  ·
    have nonunit : a = 0 ∨ a⁻¹ ∉ φ.ring :=
      φ.ring.mem_nonunits_iff_or.1 ((φ.toSpecialization_eq_zero_iff ha).1 zero)
    exact iff_of_true (nonunit.imp_right (mt And.left)) (by simp [zero])
  ·
    have a_ne : a ≠ 0 := fun zero ↦ by simp [zero] at ne
    simp [mem_composite, a_ne, ne, φ.inv_mem ne, φ.toSpecialization.map_inv ha (φ.inv_mem ne)]

end FunctionField.PlaceOver

noncomputable section

namespace ValuationSubring

open FunctionField

variable {K : Type*} [Field K] (V : ValuationSubring K)

theorem residue_eq_zero_iff_valuation_lt_one (a : V) : residue V a = 0 ↔ V.valuation a < 1 :=
  (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)

def place : PlaceOver ℤ K (ResidueField V) where
  ring := V
  hom := residue V
  hom_eq_zero := V.residue_eq_zero_iff_valuation_lt_one
  algebraMap_mem := by simp
  hom_algebraMap n := (map_intCast (residue V) n).trans (eq_intCast _ n).symm

def reduce (f : K) : ResidueField V := V.place.toSpecialization f

@[simp] theorem reduce_coe (a : V) : V.reduce a = residue V a := dif_pos a.2

theorem reduce_of_notMem {f : K} (hf : f ∉ V) : V.reduce f = 0 := dif_neg hf

variable (U : ValuationSubring (ResidueField V)) {f : K}

def composite : ValuationSubring K := V.place.composite U

theorem mem_composite_iff : f ∈ V.composite U ↔ f ∈ V ∧ V.reduce f ∈ U := Iff.rfl

theorem composite_le : V.composite U ≤ V := fun _ ↦ And.left

theorem coe_mem_composite_iff (a : V) : (a : K) ∈ V.composite U ↔ residue V a ∈ U := by
  simp [mem_composite_iff]

theorem valuation_composite_lt_one_iff :
    (V.composite U).valuation f < 1 ↔ f ∈ V ∧ U.valuation (V.reduce f) < 1 :=
  (and_iff_right_of_imp fun lt ↦ V.composite_le U (mem_of_valuation_le_one _ f lt.le)).symm.trans
    (and_congr_right V.place.valuation_composite_lt_one_iff)

end ValuationSubring
