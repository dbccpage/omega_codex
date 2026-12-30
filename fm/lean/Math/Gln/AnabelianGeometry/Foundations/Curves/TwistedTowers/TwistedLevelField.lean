import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

namespace PadicSections.G.FixedFieldEquivRestriction

open PadicSections.G.Mv

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem mem_fixedField_twistLeft_iff (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (N : Subgroup 𝒯.Pg) (x : 𝒯.T) :
    x ∈ fx k (𝒯.twL p).ρ N ↔ x ∈ fx k 𝒯.ρ N := by
  have h : Set.range (algebraMap k (𝒯.twL p).T) = Set.range (algebraMap k 𝒯.T) := by
    change Set.range ((algebraMap k 𝒯.T).comp (frobenius k p)) = _
    rw [RingHom.coe_comp, Set.range_comp, (surjective_frobenius k p).range_eq, Set.image_univ]
  change x ∈ Subfield.closure (Set.range (algebraMap k (𝒯.twL p).T) ∪ Fxd (𝒯.twL p).ρ N) ↔
    x ∈ Subfield.closure (Set.range (algebraMap k 𝒯.T) ∪ Fxd 𝒯.ρ N)
  rw [h]; rfl

theorem mem_fixedField_twistRight_iff (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (N : Subgroup 𝒯.Pg) (x : 𝒯.T') :
    x ∈ fx k (𝒯.twR p).ρ' N ↔ x ∈ fx k 𝒯.ρ' N := by
  have h : Set.range (algebraMap k (𝒯.twR p).T') = Set.range (algebraMap k 𝒯.T') := by
    change Set.range ((algebraMap k 𝒯.T').comp (frobenius k p)) = _
    rw [RingHom.coe_comp, Set.range_comp, (surjective_frobenius k p).range_eq, Set.image_univ]
  change x ∈ Subfield.closure (Set.range (algebraMap k (𝒯.twR p).T') ∪ Fxd (𝒯.twR p).ρ' N) ↔
    x ∈ Subfield.closure (Set.range (algebraMap k 𝒯.T') ∪ Fxd 𝒯.ρ' N)
  rw [h]; rfl

def eL (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg) :
    fx k (𝒯.twL p).ρ N ≃+* fx k 𝒯.ρ N where
  toFun z := ⟨z.1, (mem_fixedField_twistLeft_iff 𝒯 p N _).1 z.2⟩
  invFun w := ⟨w.1, (mem_fixedField_twistLeft_iff 𝒯 p N _).2 w.2⟩
  left_inv z := Subtype.ext rfl
  right_inv w := Subtype.ext rfl
  map_mul' a b := Subtype.ext ((IntermediateField.coe_mul _ a b).trans
    (IntermediateField.coe_mul (fx k 𝒯.ρ N) ⟨a.1, (mem_fixedField_twistLeft_iff 𝒯 p N _).1 a.2⟩ ⟨b.1, (mem_fixedField_twistLeft_iff 𝒯 p N _).1 b.2⟩).symm)
  map_add' a b := Subtype.ext ((IntermediateField.coe_add _ a b).trans
    (IntermediateField.coe_add (fx k 𝒯.ρ N) ⟨a.1, (mem_fixedField_twistLeft_iff 𝒯 p N _).1 a.2⟩ ⟨b.1, (mem_fixedField_twistLeft_iff 𝒯 p N _).1 b.2⟩).symm)

def eR (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg) :
    fx k (𝒯.twR p).ρ' N ≃+* fx k 𝒯.ρ' N where
  toFun z := ⟨z.1, (mem_fixedField_twistRight_iff 𝒯 p N _).1 z.2⟩
  invFun w := ⟨w.1, (mem_fixedField_twistRight_iff 𝒯 p N _).2 w.2⟩
  left_inv z := Subtype.ext rfl
  right_inv w := Subtype.ext rfl
  map_mul' a b := Subtype.ext ((IntermediateField.coe_mul _ a b).trans
    (IntermediateField.coe_mul (fx k 𝒯.ρ' N) ⟨a.1, (mem_fixedField_twistRight_iff 𝒯 p N _).1 a.2⟩ ⟨b.1, (mem_fixedField_twistRight_iff 𝒯 p N _).1 b.2⟩).symm)
  map_add' a b := Subtype.ext ((IntermediateField.coe_add _ a b).trans
    (IntermediateField.coe_add (fx k 𝒯.ρ' N) ⟨a.1, (mem_fixedField_twistRight_iff 𝒯 p N _).1 a.2⟩ ⟨b.1, (mem_fixedField_twistRight_iff 𝒯 p N _).1 b.2⟩).symm)

theorem twistLeftEquiv_val (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg)
    (z : fx k (𝒯.twL p).ρ N) : ((eL 𝒯 p N z).1 : 𝒯.T) = (z.1 : 𝒯.T) := by
  obtain ⟨x, hx⟩ := z; rfl

theorem twistLeftEquiv_algebraMap (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg)
    (c : k) : eL 𝒯 p N (algebraMap k _ c) = algebraMap k _ (frobeniusEquiv k p c) := by
  apply Subtype.ext
  rw [twistLeftEquiv_val, IntermediateField.coe_algebraMap_apply, IntermediateField.coe_algebraMap_apply,
    frobeniusEquiv_apply]
  rfl

theorem coe_eR_eq (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg)
    (z : fx k (𝒯.twR p).ρ' N) : ((eR 𝒯 p N z).1 : 𝒯.T') = (z.1 : 𝒯.T') := by
  obtain ⟨x, hx⟩ := z; rfl

theorem twistRightEquiv_algebraMap (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg)
    (c : k) : eR 𝒯 p N (algebraMap k _ c) = algebraMap k _ (frobeniusEquiv k p c) := by
  apply Subtype.ext
  rw [coe_eR_eq, IntermediateField.coe_algebraMap_apply, IntermediateField.coe_algebraMap_apply,
    frobeniusEquiv_apply]
  rfl

end PadicSections.G.FixedFieldEquivRestriction
