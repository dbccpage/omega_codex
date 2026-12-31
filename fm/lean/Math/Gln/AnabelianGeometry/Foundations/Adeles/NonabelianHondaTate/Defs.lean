import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open Classical

variable (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om]
  [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]

abbrev DivisorUnitIdele : Type := Multiplicative (Pl →₀ ℤ) × ((y : Pl) → (R y)ˣ)

structure IdeleCharacterData where
  ps : AddChar F Om
  ps_ne : ps ≠ 1
  finDeg : ∀ n : ℕ, {y : Pl | Module.finrank F (R y) = n}.Finite
  CC : Subgroup (DivisorUnitIdele Pl R →* Omˣ)
  g : ℕ
  P : Polynomial ℤ
  s : ℕ

variable {F Om Pl R}

noncomputable def residuePlaceDegree (y : Pl) : ℕ := Module.finrank F (R y)

noncomputable def residueDivisorDegree (E : Pl →₀ ℤ) : ℤ := E.sum fun y n => n * (residuePlaceDegree (F := F) (R := R) y : ℤ)

noncomputable def ideleCharLocalComponent (ch : DivisorUnitIdele Pl R →* Omˣ) (y : Pl) : (R y)ˣ →* Omˣ :=
  ch.comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun y => (R y)ˣ) y))

def IsIdeleCharConductor (ch : DivisorUnitIdele Pl R →* Omˣ) (T : Finset Pl) : Prop :=
  (∀ u : (y : Pl) → (R y)ˣ, (∀ y ∈ T, u y = 1) → ch (1, u) = 1) ∧ ∀ y ∈ T, ideleCharLocalComponent ch y ≠ 1

noncomputable def effectiveDivisorCharSum₂ (ch : DivisorUnitIdele Pl R →* Omˣ) (T : Finset Pl) (i : ℤ) : Om :=
  ∑ᶠ (E : Pl →₀ ℤ) (_ : 0 ≤ E ∧ residueDivisorDegree (F := F) (R := R) E = i ∧ ∀ y ∈ T, E y = 0),
    ((ch (Multiplicative.ofAdd E, 1) : Omˣ) : Om)

def IsTrivialInDegreeZero (ch : DivisorUnitIdele Pl R →* Omˣ) : Prop :=
  ∀ x : DivisorUnitIdele Pl R, residueDivisorDegree (F := F) (R := R) (Multiplicative.toAdd x.1) = 0 → ch x = 1

noncomputable def localGaussSumProduct (ps : AddChar F Om) (ch : DivisorUnitIdele Pl R →* Omˣ) (T : Finset Pl) : Om :=
  ∏ y ∈ T, gaussSum (MulChar.ofUnitHom (ideleCharLocalComponent ch y)⁻¹)
    (ps.compAddMonoidHom (Algebra.trace F (R y)).toAddMonoidHom)

noncomputable def diagonalConstantIdele (c : Fˣ) : DivisorUnitIdele Pl R := (1, fun y => Units.map (algebraMap F (R y)).toMonoidHom c)

noncomputable def degreeZeroIdeles : Subgroup (DivisorUnitIdele Pl R) where
  carrier := {x | residueDivisorDegree (F := F) (R := R) (Multiplicative.toAdd x.1) = 0}
  one_mem' := by simp [residueDivisorDegree]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, toAdd_mul, residueDivisorDegree] at *
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring)]
    omega
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, toAdd_inv, residueDivisorDegree] at *
    rw [Finsupp.sum_neg_index (by simp)]
    simp only [neg_mul, Finset.sum_neg_distrib, Finsupp.sum] at *
    omega

noncomputable def constantFieldCard : ℕ := Fintype.card F

structure IsWeaklyAdmissibleCharData (A : IdeleCharacterData F Om Pl R) : Prop where
  finOrd : ∀ ch ∈ A.CC, IsOfFinOrder ch
  cond : ∀ ch ∈ A.CC, ∃ T, IsIdeleCharConductor ch T
  diag : ∀ ch ∈ A.CC, ∀ c : Fˣ, ch (diagonalConstantIdele c) = 1
  powTr0 : ∀ ch ∈ A.CC, ∃ n : ℕ, ¬ ringChar F ∣ n ∧ IsTrivialInDegreeZero (F := F) (ch ^ n)
  r2 : ∀ (T : Finset Pl) (et : (y : Pl) → (R y)ˣ →* Omˣ),
    (∀ c : Fˣ, ∏ y ∈ T, et y (Units.map (algebraMap F (R y)).toMonoidHom c) = 1) →
    ∃ ch ∈ A.CC, (∀ y ∈ T, ideleCharLocalComponent ch y = et y) ∧ ∀ y ∉ T, ideleCharLocalComponent ch y = 1
  natDeg : A.P.natDegree = 2 * A.g
  funEq : ∀ i ≤ 2 * A.g, (A.P.coeff (2 * A.g - i) : ℚ) = (constantFieldCard (F := F) : ℚ) ^ ((A.g : ℤ) - i) * A.P.coeff i
  pOne : A.P.eval 1 ≠ 0
  zeta : (1 - PowerSeries.X) * (1 - (constantFieldCard (F := F) : PowerSeries Om) * PowerSeries.X) *
      PowerSeries.mk (fun i : ℕ => effectiveDivisorCharSum₂ (F := F) (1 : DivisorUnitIdele Pl R →* Omˣ) ∅ i)
      = ((A.P.map (Int.castRingHom Om) : Polynomial Om) : PowerSeries Om)
  classNo : A.P.eval 1 = (ringChar F : ℤ) ^ A.s *
      Nat.card {φ : degreeZeroIdeles (F := F) (R := R) →* Omˣ //
        ∃ ch ∈ A.CC, IsIdeleCharConductor ch ∅ ∧ φ = ch.comp (degreeZeroIdeles (F := F) (R := R)).subtype}
  fe : ∀ ch ∈ A.CC, ¬ IsTrivialInDegreeZero (F := F) ch → ∀ T, IsIdeleCharConductor ch T →
    (∀ i : ℤ, 2 * (A.g : ℤ) - 2 + residueDivisorDegree (F := F) (R := R) (∑ y ∈ T, Finsupp.single y 1) < i →
      effectiveDivisorCharSum₂ (F := F) ch T i = 0) ∧
    ∀ i : ℤ, ((constantFieldCard (F := F) : Om) ^ i) *
        effectiveDivisorCharSum₂ (F := F) ch T (2 * (A.g : ℤ) - 2 + residueDivisorDegree (F := F) (R := R) (∑ y ∈ T, Finsupp.single y 1) - i)
      = effectiveDivisorCharSum₂ (F := F) ch T (2 * (A.g : ℤ) - 2 + residueDivisorDegree (F := F) (R := R) (∑ y ∈ T, Finsupp.single y 1))
        * effectiveDivisorCharSum₂ (F := F) ch⁻¹ T i
  integral : ∀ ch ∈ A.CC, ¬ IsTrivialInDegreeZero (F := F) ch → ∀ T, IsIdeleCharConductor ch T →
    IsIntegral ℤ (effectiveDivisorCharSum₂ (F := F) ch T (2 * (A.g : ℤ) - 2 + residueDivisorDegree (F := F) (R := R) (∑ y ∈ T, Finsupp.single y 1))
      * (constantFieldCard (F := F) : Om) / ((constantFieldCard (F := F) : Om) ^ A.g * localGaussSumProduct A.ps ch T))

noncomputable def IdeleCharacterData.ka (A : IdeleCharacterData F Om Pl R) : ℕ := ringChar F ^ A.s

def IsAdmissibleCharData (A : IdeleCharacterData F Om Pl R) : Prop := IsWeaklyAdmissibleCharData A ∧ A.ka ^ 2 ≤ constantFieldCard (F := F)


noncomputable def commonCharKernel (A : IdeleCharacterData F Om Pl R) : Subgroup (DivisorUnitIdele Pl R) :=
  degreeZeroIdeles (F := F) (R := R) ⊓ ⨅ ch ∈ A.CC, ch.ker

def HasConstantTranslates (A : IdeleCharacterData F Om Pl R) (u : DivisorUnitIdele Pl R) : Prop :=
  u ∈ commonCharKernel A ∧ ∀ c : F,
    {y | ((u.2 y : R y) + algebraMap F (R y) c) ≠ 0}.Finite ∨
    ∃ w ∈ commonCharKernel A, {y | ((u.2 y : R y) + algebraMap F (R y) c) ≠ (w.2 y : R y)}.Finite

def HasRealizingFunctionField (A : IdeleCharacterData F Om Pl R) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (pl : Pl ≃ B.HPlace F K)
    (io : Kˣ →* DivisorUnitIdele Pl R) (rs : ∀ y, (pl y).1 →+* R y),
    B.IsFunField F K ∧ B.IsGenus F K (A.g : ℤ) ∧ Function.Injective io ∧
    io.range ≤ commonCharKernel A ∧ (∀ u ∈ commonCharKernel A, u ^ A.ka ∈ io.range) ∧
    (∀ (u : Kˣ) (y : Pl) (t : K), B.IsUnif (pl y) t →
      (pl y).1.valuation (u : K) = (pl y).1.valuation t ^ (Multiplicative.toAdd (io u).1 y)) ∧
    (∀ y, Function.Surjective (rs y)) ∧
    (∀ y (a : (pl y).1), rs y a = 0 ↔ (pl y).1.valuation (a : K) < 1) ∧
    (∀ y (c : F), rs y ⟨algebraMap F K c, (pl y).2.1 c⟩ = algebraMap F (R y) c) ∧
    (∀ (u : Kˣ) (y : Pl) (h : (u : K) ∈ (pl y).1), Multiplicative.toAdd (io u).1 y = 0 →
      rs y ⟨u, h⟩ = ((io u).2 y : R y)) ∧
    (∀ u, u ∈ io.range ↔ HasConstantTranslates A u) ∧
    (∀ u ∈ commonCharKernel A, {y | u.2 y ≠ 1}.Finite → u = 1)

def FunctionFieldFromCharData : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A → HasRealizingFunctionField A

end G
end PadicSections
