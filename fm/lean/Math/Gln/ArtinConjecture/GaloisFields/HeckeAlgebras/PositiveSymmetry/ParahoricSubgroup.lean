import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.LocalCount
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.IntegralInverse
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.ComplementaryIdempotents
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

abbrev Mw (D : Datum B) (w : RamanujanSelberg.Pl D.K) : Type := Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)
abbrev LocalGeneralLinear (D : Datum B) (w : RamanujanSelberg.Pl D.K) : Type := GL (Fin D.N) (w.adicCompletion D.K)

def CoordinateProjection (D : Datum B) (w : RamanujanSelberg.Pl D.K) (p : Fin D.N → Prop) : Mw D w := Matrix.diagonal fun i => if p i then 1 else 0
def ComplementProjectionMatrix (D : Datum B) (w : RamanujanSelberg.Pl D.K) (p : Fin D.N → Prop) : Mw D w := Matrix.diagonal fun i => if p i then 0 else 1

variable (p : Fin D.N → Prop)

lemma isComplementaryIdempotents_coordinateProjection : IsComplementaryIdempotents (CoordinateProjection D w p) (ComplementProjectionMatrix D w p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold CoordinateProjection; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  · unfold ComplementProjectionMatrix; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  · unfold CoordinateProjection ComplementProjectionMatrix; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext i; split_ifs <;> simp
  · unfold CoordinateProjection ComplementProjectionMatrix; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext i; split_ifs <;> simp
  · unfold CoordinateProjection ComplementProjectionMatrix; rw [Matrix.diagonal_add, ← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> simp

lemma hasIntegralValuedEntries_coordinateProjection : HasIntegralValuedEntries (CoordinateProjection D w p) := hasIntegralValuedEntries_diagonal _ fun i => by split_ifs <;> simp
lemma hasIntegralValuedEntries_complementProjectionMatrix : HasIntegralValuedEntries (ComplementProjectionMatrix D w p) := hasIntegralValuedEntries_diagonal _ fun i => by split_ifs <;> simp

lemma Pmul_apply (A : Mw D w) (i j : Fin D.N) : (ComplementProjectionMatrix D w p * A) i j = (if p i then 0 else 1) * A i j := by
  unfold ComplementProjectionMatrix; rw [Matrix.diagonal_mul]
lemma mul_coordinateProjection_apply (A : Mw D w) (i j : Fin D.N) : (A * CoordinateProjection D w p) i j = A i j * (if p j then 1 else 0) := by
  unfold CoordinateProjection; rw [Matrix.mul_diagonal]
lemma coordinateProjection_mul_apply (A : Mw D w) (i j : Fin D.N) : (CoordinateProjection D w p * A) i j = (if p i then 1 else 0) * A i j := by
  unfold CoordinateProjection; rw [Matrix.diagonal_mul]
lemma mul_complementProjectionMatrix_apply (A : Mw D w) (i j : Fin D.N) : (A * ComplementProjectionMatrix D w p) i j = A i j * (if p j then 0 else 1) := by
  unfold ComplementProjectionMatrix; rw [Matrix.mul_diagonal]

variable (D w) in
def GOs : Subgroup (LocalGeneralLinear D w) where
  carrier := IntegralGeneralLinear₃ D w
  mul_mem' := fun {a b} ha hb => ⟨by rw [Units.val_mul]; exact hasIntegralValuedEntries_mul ha.1 hb.1,
    by rw [mul_inv_rev, Units.val_mul]; exact hasIntegralValuedEntries_mul hb.2 ha.2⟩
  one_mem' := ⟨by rw [Units.val_one]; exact hasIntegralValuedEntries_one, by rw [inv_one, Units.val_one]; exact hasIntegralValuedEntries_one⟩
  inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

lemma units_comm {g : LocalGeneralLinear D w} {M : Mw D w} (h : g.val * M = M * g.val) : (g⁻¹).val * M = M * (g⁻¹).val := by
  calc (g⁻¹).val * M = (g⁻¹).val * M * (g.val * (g⁻¹).val) := by rw [Units.mul_inv, mul_one]
    _ = (g⁻¹).val * (g.val * M) * (g⁻¹).val := by rw [h]; simp only [mul_assoc]
    _ = M * (g⁻¹).val := by rw [← mul_assoc (g⁻¹).val, Units.inv_mul, one_mul]

def LKs : Subgroup (LocalGeneralLinear D w) where
  carrier := {g | g.val * CoordinateProjection D w p = CoordinateProjection D w p * g.val}
  mul_mem' := fun {a b} ha hb => by
    show (a * b).val * _ = _ * (a * b).val
    rw [Units.val_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  one_mem' := by show (1 : LocalGeneralLinear D w).val * _ = _ * (1 : LocalGeneralLinear D w).val; rw [Units.val_one, one_mul, mul_one]
  inv_mem' := fun {a} ha => units_comm ha

def NKs : Subgroup (LocalGeneralLinear D w) where
  carrier := {g | ComplementProjectionMatrix D w p * g.val = ComplementProjectionMatrix D w p ∧ g.val * CoordinateProjection D w p = CoordinateProjection D w p}
  mul_mem' := fun {a b} ha hb => by
    show ComplementProjectionMatrix D w p * (a * b).val = _ ∧ (a * b).val * _ = _
    rw [Units.val_mul, ← mul_assoc, ha.1, hb.1, mul_assoc, hb.2, ha.2]; exact ⟨rfl, rfl⟩
  one_mem' := by
    show ComplementProjectionMatrix D w p * (1 : LocalGeneralLinear D w).val = _ ∧ (1 : LocalGeneralLinear D w).val * _ = _
    rw [Units.val_one, one_mul, mul_one]; exact ⟨rfl, rfl⟩
  inv_mem' := fun {a} ha => by
    show ComplementProjectionMatrix D w p * (a⁻¹).val = _ ∧ (a⁻¹).val * _ = _
    constructor
    · conv_lhs => rw [← ha.1]
      rw [mul_assoc, Units.mul_inv, mul_one]
    · conv_lhs => rw [← ha.2]
      rw [← mul_assoc, Units.inv_mul, one_mul]

def NKm : Subgroup (LocalGeneralLinear D w) where
  carrier := {g | CoordinateProjection D w p * g.val = CoordinateProjection D w p ∧ g.val * ComplementProjectionMatrix D w p = ComplementProjectionMatrix D w p}
  mul_mem' := fun {a b} ha hb => by
    show CoordinateProjection D w p * (a * b).val = _ ∧ (a * b).val * _ = _
    rw [Units.val_mul, ← mul_assoc, ha.1, hb.1, mul_assoc, hb.2, ha.2]; exact ⟨rfl, rfl⟩
  one_mem' := by
    show CoordinateProjection D w p * (1 : LocalGeneralLinear D w).val = _ ∧ (1 : LocalGeneralLinear D w).val * _ = _
    rw [Units.val_one, one_mul, mul_one]; exact ⟨rfl, rfl⟩
  inv_mem' := fun {a} ha => by
    show CoordinateProjection D w p * (a⁻¹).val = _ ∧ (a⁻¹).val * _ = _
    constructor
    · conv_lhs => rw [← ha.1]
      rw [mul_assoc, Units.mul_inv, mul_one]
    · conv_lhs => rw [← ha.2]
      rw [← mul_assoc, Units.inv_mul, one_mul]

def ParahoricSideSet : Set (LocalGeneralLinear D w) := {g | g ∈ IntegralGeneralLinear₃ D w ∧ ∀ i j, ¬ p i → p j → Valued.v (g.val i j) ≤ WithZero.exp (-1 : ℤ)}

lemma and_not_of_entry_ne_zero_of_mem_NKs {g : LocalGeneralLinear D w} (hg : g ∈ NKs p) {i j : Fin D.N} (hij : i ≠ j) (h0 : g.val i j ≠ 0) : p i ∧ ¬ p j := by
  have h1 := congrFun (congrFun hg.1 i) j
  have h2 := congrFun (congrFun hg.2 i) j
  rw [Pmul_apply] at h1
  rw [mul_coordinateProjection_apply] at h2
  unfold ComplementProjectionMatrix at h1; unfold CoordinateProjection at h2
  rw [Matrix.diagonal_apply_ne _ hij] at h1 h2
  by_contra hc
  rcases not_and_or.1 hc with h | h
  · rw [if_neg h, one_mul] at h1; exact h0 h1
  · rw [not_not] at h; rw [if_pos h, mul_one] at h2; exact h0 h2

lemma offDiagonal_position_of_mem_oppositeUnipotent {g : LocalGeneralLinear D w} (hg : g ∈ NKm p) {i j : Fin D.N} (hij : i ≠ j) (h0 : g.val i j ≠ 0) : ¬ p i ∧ p j := by
  have h1 := congrFun (congrFun hg.1 i) j
  have h2 := congrFun (congrFun hg.2 i) j
  rw [coordinateProjection_mul_apply] at h1
  rw [mul_complementProjectionMatrix_apply] at h2
  unfold CoordinateProjection at h1; unfold ComplementProjectionMatrix at h2
  rw [Matrix.diagonal_apply_ne _ hij] at h1 h2
  by_contra hc
  rcases not_and_or.1 hc with h | h
  · rw [not_not] at h; rw [if_pos h, one_mul] at h1; exact h0 h1
  · rw [if_neg h, mul_one] at h2; exact h0 h2

lemma entry_eq_zero_of_mem_LKs {g : LocalGeneralLinear D w} (hg : g ∈ LKs p) {i j : Fin D.N} (hij : p i ↔ ¬ p j) : g.val i j = 0 := by
  have h := congrFun (congrFun (show g.val * CoordinateProjection D w p = CoordinateProjection D w p * g.val from hg) i) j
  rw [mul_coordinateProjection_apply, coordinateProjection_mul_apply] at h
  by_cases hi : p i
  · rw [if_pos hi, if_neg (hij.1 hi), mul_zero, one_mul] at h; exact h.symm
  · have hj : p j := by by_contra hj; exact hi (hij.2 hj)
    rw [if_neg hi, if_pos hj, mul_one, zero_mul] at h; exact h

end ArtinGaloisProofs.PositiveMonoidSymmetry
