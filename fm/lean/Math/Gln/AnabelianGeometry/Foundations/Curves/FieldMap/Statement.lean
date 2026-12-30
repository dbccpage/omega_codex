import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

noncomputable def DivisorPushforward (be : HPlace k L ≃ HPlace k' L') : HDiv k L →+ HDiv k' L' :=
  Finsupp.mapDomain.addMonoidHom be

def IsReducedDivisor (E : HDiv k L) : Prop := ∀ V, E V = -1 ∨ E V = 0 ∨ E V = 1

def IsNonconstantFunction (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (h : L) : Prop := h ∉ Set.range (algebraMap k L)


def FibrePropertyOf (be : HPlace k L ≃ HPlace k' L') (h : L) (h' : L') : Prop :=
  ∀ c : k, ∃ c' : k', ∀ F : HDiv k L, IsDivOf k L (h - algebraMap k L c) F →
    IsDivOf k' L' (h' - algebraMap k' L' c') (DivisorPushforward be F)

def PlaceLiesOver₂ {L₁ : Type} [Field L₁] [Algebra L L₁] [Algebra k L₁] (V₁ : HPlace k L₁) (V : HPlace k L) :
    Prop :=
  ∀ f : L, f ∈ V.1 ↔ algebraMap L L₁ f ∈ V₁.1

def KummerCoversMatch (l : ℕ) (be : HPlace k L ≃ HPlace k' L') (h : L) (h' : L') : Prop :=
  ∃ (L₁ L₁' : Type) (_ : Field L₁) (_ : Field L₁') (_ : Algebra L L₁) (_ : Algebra L' L₁')
    (_ : Algebra k L₁) (_ : Algebra k' L₁') (_ : IsScalarTower k L L₁)
    (_ : IsScalarTower k' L' L₁') (be₁ : HPlace k L₁ ≃ HPlace k' L₁') (y : L₁) (y' : L₁'),
    IsFunField k L₁ ∧ IsFunField k' L₁' ∧ Module.finrank L L₁ = l ∧
    Module.finrank L' L₁' = l ∧ y ^ l = algebraMap L L₁ h ∧ y' ^ l = algebraMap L' L₁' h' ∧
    (∀ D : HDiv k L₁, D ∈ Prin k L₁ ↔ DivisorPushforward be₁ D ∈ Prin k' L₁') ∧
    ∀ (V : HPlace k L) (V₁ : HPlace k L₁), PlaceLiesOver₂ V₁ V ↔ PlaceLiesOver₂ (be₁ V₁) (be V)

structure FieldMapData (l : ℕ) (be : HPlace k L ≃ HPlace k' L') : Prop where
  prime : l.Prime
  char_eq : ringChar k = ringChar k'
  char_ne : (l : k) ≠ 0
  char_ne' : (l : k') ≠ 0
  closed : IsAlgClosed k
  closed' : IsAlgClosed k'
  fun_field : IsFunField k L
  fun_field' : IsFunField k' L'
  memPrincipalIff : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L'
  cov : ∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h → IsDivOf k L h E → IsReducedDivisor E → E ≠ 0 →
    ∀ h' : L', IsDivOf k' L' h' (DivisorPushforward be E) → KummerCoversMatch l be h h'

def FibrePropertyAll (be : HPlace k L ≃ HPlace k' L') : Prop :=
  ∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h → IsDivOf k L h E →
    ∀ h' : L', IsDivOf k' L' h' (DivisorPushforward be E) → ∀ c : k, ∃ c' : k', ∀ F : HDiv k L,
      IsDivOf k L (h - algebraMap k L c) F →
        IsDivOf k' L' (h' - algebraMap k' L' c') (DivisorPushforward be F)

structure IsMultiplicativeDivisorMap (be : HPlace k L ≃ HPlace k' L') (th : L → L') (si : k → k') : Prop where
  bij : Function.Bijective th
  map_zero : th 0 = 0
  map_one : th 1 = 1
  map_mul : ∀ a b, th (a * b) = th a * th b
  div : ∀ (h : L) (E : HDiv k L), h ≠ 0 → IsDivOf k L h E → IsDivOf k' L' (th h) (DivisorPushforward be E)
  val : ∀ (V : HPlace k L) (h : L) (c : k), V.1.valuation (h - algebraMap k L c) < 1 →
    (be V).1.valuation (th h - algebraMap k' L' (si c)) < 1

def RingIsoInducesPlaceMap (be : HPlace k L ≃ HPlace k' L') : Prop :=
  ∃ th : L ≃+* L', (∀ (V : HPlace k L) (f : L), f ∈ V.1 ↔ th f ∈ (be V).1) ∧
    ∀ (h : L) (E : HDiv k L), h ≠ 0 → IsDivOf k L h E → IsDivOf k' L' (th h) (DivisorPushforward be E)

structure FieldMapInputs (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
    [Algebra k' L'] : Prop where
  cover : ∀ be : HPlace k L ≃ HPlace k' L', FieldMapData l be → ∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h →
    IsDivOf k L h E → IsReducedDivisor E → E ≠ 0 → ∀ h' : L', IsDivOf k' L' h' (DivisorPushforward be E) →
      KummerCoversMatch l be h h' → FibrePropertyOf be h h'
  fibAll : ∀ be : HPlace k L ≃ HPlace k' L', FieldMapData l be →
    (∀ (h : L) (E : HDiv k L), IsNonconstantFunction k h → IsDivOf k L h E → IsReducedDivisor E → E ≠ 0 →
      ∀ h' : L', IsDivOf k' L' h' (DivisorPushforward be E) → FibrePropertyOf be h h') → FibrePropertyAll be
  mul : ∀ be : HPlace k L ≃ HPlace k' L', FieldMapData l be → FibrePropertyAll be → ∃ (th : L → L') (si : k → k'), IsMultiplicativeDivisorMap be th si
  add_one : ∀ (be : HPlace k L ≃ HPlace k' L') (th : L → L') (si : k → k'), FieldMapData l be →
    FibrePropertyAll be → IsMultiplicativeDivisorMap be th si →
    ∀ h : L, th (1 + h) = 1 + th h
  place : ∀ (be : HPlace k L ≃ HPlace k' L') (th : L ≃+* L'), FieldMapData l be →
    (∀ (h : L) (E : HDiv k L), h ≠ 0 → IsDivOf k L h E → IsDivOf k' L' (th h) (DivisorPushforward be E)) →
      ∀ (V : HPlace k L) (f : L), f ∈ V.1 ↔ th f ∈ (be V).1

theorem IsMultiplicativeDivisorMap.map_add {be : HPlace k L ≃ HPlace k' L'} {th : L → L'} {si : k → k'}
    (hm : IsMultiplicativeDivisorMap be th si)
    (h1 : ∀ h : L, th (1 + h) = 1 + th h) (a b : L) : th (a + b) = th a + th b := by
  by_cases hb : b = 0
  · subst hb; simp [hm.map_zero]
  · have e : a + b = b * (1 + a / b) := by field_simp; ring
    have e2 : th a = th b * th (a / b) := by
      rw [← hm.map_mul]; congr 1; field_simp
    rw [e, hm.map_mul, h1, e2]; ring

theorem ringIsoInducesPlaceMap_of_fieldMapInputs {l : ℕ} (Lv : FieldMapInputs l k L k' L') (be : HPlace k L ≃ HPlace k' L') (I : FieldMapData l be) :
    RingIsoInducesPlaceMap be := by
  have hf := Lv.fibAll be I fun h E h1 h2 h3 h4 h' h5 => Lv.cover be I h E h1 h2 h3 h4 h' h5 (I.cov h E h1 h2 h3 h4 h' h5)
  obtain ⟨th, si, hm⟩ := Lv.mul be I hf
  have hadd := hm.map_add (Lv.add_one be th si I hf hm)
  let e : L ≃+* L' :=
    { Equiv.ofBijective th hm.bij with
      map_mul' := hm.map_mul
      map_add' := hadd }
  exact ⟨e, Lv.place be e I hm.div, hm.div⟩

end G
end PadicSections
