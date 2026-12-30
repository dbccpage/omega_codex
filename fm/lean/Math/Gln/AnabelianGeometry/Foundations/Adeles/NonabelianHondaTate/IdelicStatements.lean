import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.Defs

namespace PadicSections
namespace G

open Classical

variable {F Om Pl : Type} {R : Pl → Type} [Field F] [Fintype F] [Field Om]
  [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]

noncomputable def reducedDivisorOfFinset (T : Finset Pl) : Pl →₀ ℤ := ∑ y ∈ T, Finsupp.single y 1

noncomputable def canonicalDegreeAtLevel (A : IdeleCharacterData F Om Pl R) (T : Finset Pl) : ℤ :=
  2 * (A.g : ℤ) - 2 + residueDivisorDegree (F := F) (R := R) (reducedDivisorOfFinset T)

noncomputable def levelKernel (A : IdeleCharacterData F Om Pl R) (T : Finset Pl) : Subgroup (DivisorUnitIdele Pl R) :=
  degreeZeroIdeles (F := F) (R := R) ⊓ ⨅ ch ∈ {ch | ch ∈ A.CC ∧ ∃ T' ⊆ T, IsIdeleCharConductor ch T'}, ch.ker

noncomputable def ideleClassNumber (A : IdeleCharacterData F Om Pl R) : ℕ :=
  Nat.card {φ : degreeZeroIdeles (F := F) (R := R) →* Omˣ //
    ∃ ch ∈ A.CC, IsIdeleCharConductor ch ∅ ∧ φ = ch.comp (degreeZeroIdeles (F := F) (R := R)).subtype}

noncomputable def charAtDivisor (ch : DivisorUnitIdele Pl R →* Omˣ) (E : Pl →₀ ℤ) : Om :=
  ((ch (Multiplicative.ofAdd E, 1) : Omˣ) : Om)

def CharacterCounting : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A →
    0 < A.P.eval 1 ∧ (∃ E : Pl →₀ ℤ, residueDivisorDegree (F := F) (R := R) E = 1) ∧
    ∀ T : Finset Pl, T.Nonempty →
      Finite (degreeZeroIdeles (F := F) (R := R) ⧸ (levelKernel A T).subgroupOf (degreeZeroIdeles (F := F) (R := R))) ∧
      Nat.card (degreeZeroIdeles (F := F) (R := R) ⧸ (levelKernel A T).subgroupOf (degreeZeroIdeles (F := F) (R := R)))
          * (constantFieldCard (F := F) - 1) = ideleClassNumber A * ∏ y ∈ T, (Fintype.card (R y) - 1)

def CharacterExtension₃ : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A → ∀ T : Finset Pl, T.Nonempty → ∀ x ∈ levelKernel A T,
      ∃! u, u ∈ commonCharKernel A ∧ ∃ w : (y : Pl) → (R y)ˣ, (∀ y ∈ T, w y = 1) ∧ x = u * (1, w)

def TrivialCharacterCase : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A →
    (∀ T : Finset Pl, T.Nonempty →
      effectiveDivisorCharSum₂ (F := F) (1 : DivisorUnitIdele Pl R →* Omˣ) T (canonicalDegreeAtLevel A T)
        = (constantFieldCard (F := F) : Om) ^ (A.g - 1) * ((A.ka : Om) *
          (Nat.card (degreeZeroIdeles (F := F) (R := R) ⧸ (levelKernel A T).subgroupOf (degreeZeroIdeles (F := F) (R := R))) : Om)
          + (-1) ^ T.card)) ∧
    ∀ i : ℤ, ((constantFieldCard (F := F) : Om) - 1) * effectiveDivisorCharSum₂ (F := F) (1 : DivisorUnitIdele Pl R →* Omˣ) ∅ i + ((A.P.eval 1 : ℤ) : Om)
      = (constantFieldCard (F := F) : Om) ^ (i + 1 - A.g) * (((constantFieldCard (F := F) : Om) - 1) *
          effectiveDivisorCharSum₂ (F := F) (1 : DivisorUnitIdele Pl R →* Omˣ) ∅ (2 * A.g - 2 - i) + ((A.P.eval 1 : ℤ) : Om))

def ImprimitiveLeadingCoeff : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A → ∀ ch ∈ A.CC, ¬ IsTrivialInDegreeZero (F := F) ch →
    ∀ T T' : Finset Pl, T' ⊆ T → IsIdeleCharConductor ch T' →
      effectiveDivisorCharSum₂ (F := F) ch T (canonicalDegreeAtLevel A T)
        = (-1) ^ (T \ T').card * charAtDivisor ch (reducedDivisorOfFinset (T \ T')) * effectiveDivisorCharSum₂ (F := F) ch T' (canonicalDegreeAtLevel A T')

def IsCanonicalIdele (A : IdeleCharacterData F Om Pl R) (T : Finset Pl) (om : DivisorUnitIdele Pl R) : Prop :=
  residueDivisorDegree (F := F) (R := R) (Multiplicative.toAdd om.1) = canonicalDegreeAtLevel A T ∧
  ∀ ch ∈ A.CC, ¬ IsTrivialInDegreeZero (F := F) ch → ∀ T' ⊆ T, IsIdeleCharConductor ch T' →
    (constantFieldCard (F := F) : Om) * effectiveDivisorCharSum₂ (F := F) ch T' (canonicalDegreeAtLevel A T') * charAtDivisor ch (reducedDivisorOfFinset (T \ T'))
      = (constantFieldCard (F := F) : Om) ^ A.g * ((ch om : Omˣ) : Om) * localGaussSumProduct A.ps ch T'

def CanonicalIdeleExists : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A → ∀ T : Finset Pl, T.Nonempty → ∃ om, IsCanonicalIdele A T om

noncomputable def ideleValue (x : DivisorUnitIdele Pl R) (y : Pl) : R y :=
  if Multiplicative.toAdd x.1 y = 0 then (x.2 y : R y) else 0

noncomputable def sectionValueCount (A : IdeleCharacterData F Om Pl R) (T : Finset Pl) (b : DivisorUnitIdele Pl R)
    (v : (y : T) → R y) : ℕ :=
  Nat.card {u : DivisorUnitIdele Pl R // u ∈ commonCharKernel A ∧ 0 ≤ Multiplicative.toAdd (u * b).1 ∧
      ∀ y : T, ideleValue (u * b) y = v y} + if v = 0 then A.ka else 0

def PoissonSummation : Prop :=
  ∀ (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om] [IsAlgClosed Om]
    [CharZero Om] [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]
    (A : IdeleCharacterData F Om Pl R), IsAdmissibleCharData A → ∀ T : Finset Pl, T.Nonempty → ∀ om, IsCanonicalIdele A T om →
    ∀ (b : DivisorUnitIdele Pl R) (x : (y : T) → R y),
      (constantFieldCard (F := F) : ℚ) * (∑ v ∈ Finset.univ.filter
          (fun v : (y : T) → R y => ∑ y : T, Algebra.trace F (R y) (v y * x y) = 0),
          (sectionValueCount A T b v : ℚ)) - ∑ v, (sectionValueCount A T b v : ℚ)
        = ((constantFieldCard (F := F) : ℚ) - 1) *
          (constantFieldCard (F := F) : ℚ) ^ (residueDivisorDegree (F := F) (R := R) (Multiplicative.toAdd b.1) + 1 - A.g)
          * (sectionValueCount A T (om * b⁻¹) x : ℚ)

end G
end PadicSections
