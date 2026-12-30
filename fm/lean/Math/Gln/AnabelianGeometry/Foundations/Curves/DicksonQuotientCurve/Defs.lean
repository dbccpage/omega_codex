import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GenericCurveStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def DicksonPolyRec {R : Type} [CommRing R] (a : R) : ℕ → Polynomial R
  | 0 => 2
  | 1 => Polynomial.X
  | (n + 2) => Polynomial.X * DicksonPolyRec a (n + 1) - Polynomial.C a * DicksonPolyRec a n

def IsDicksonGenericCurve {F : Type} [Field F] [Fintype F] (c d : F) {C : Type} [Field C]
    [Algebra (RatFuncClosure F) C] (wC yC : C) (σC : HE.GK (RatFunc F) →* RingAut C) : Prop :=
  IsFunField (RatFuncClosure F) C ∧ (∃ g : ℕ, IsGenus (RatFuncClosure F) C g) ∧
  yC ^ 2 + yC = (DicksonPolyRec (algebraMap (RatFuncClosure F) C
    (algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F))) 21).eval wC ∧
  (∀ b : C, b ∈ IntermediateField.adjoin (RatFuncClosure F) ({wC, yC} : Set C)) ∧
  (∀ g c', σC g (algebraMap (RatFuncClosure F) C c') = algebraMap (RatFuncClosure F) C (g c')) ∧
  ∀ g, σC g wC = wC ∧ σC g yC = yC

theorem isDicksonGenericCurve_sig {F : Type} [Field F] [Fintype F] {c d : F} {C : Type} [Field C]
    [Algebra (RatFuncClosure F) C] {wC yC : C} {σC : HE.GK (RatFunc F) →* RingAut C}
    (hC : IsDicksonGenericCurve c d wC yC σC) :
    ∀ g c', σC g (algebraMap (RatFuncClosure F) C c') = algebraMap (RatFuncClosure F) C (g c') :=
  hC.2.2.2.2.1

def DicksonQuotientPushPull : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∀ (Y : Type) [Field Y] [Algebra (RatFuncClosure F) Y] (z y : Y) (σ : HE.GK (RatFunc F) →* RingAut Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[RatFuncClosure F] Y)) (io : Y ≃ₐ[RatFuncClosure F] Y)
    (hG : IsKloostermanGenericCurve c d z y σ κ io), ∀ n : ℕ,
  ∃ (C : Type) (_ : Field C) (_ : Algebra (RatFuncClosure F) C) (wC yC : C)
    (σC : HE.GK (RatFunc F) →* RingAut C) (hC : IsDicksonGenericCurve c d wC yC σC)
    (pu : Pic0Tors (RatFuncClosure F) Y (l ^ n) →+ Pic0Tors (RatFuncClosure F) C (l ^ n))
    (pl : Pic0Tors (RatFuncClosure F) C (l ^ n) →+ Pic0Tors (RatFuncClosure F) Y (l ^ n)),
    (∀ x, pl (pu x) = x + Pic0Tors.push placeDegreeAutInvariant_holds.{0} (ConstAutOfAlgEquiv io) (l ^ n) x) ∧
    ∀ g x, pl (Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σC (isDicksonGenericCurve_sig hC) g) (l ^ n) x) =
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σ (isKloostermanGenericCurve_sig hG) g) (l ^ n) (pl x)

def DicksonCurveUnramified : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ c d : F, d ≠ 0 →
  ∀ (C : Type) [Field C] [Algebra (RatFuncClosure F) C] (wC yC : C) (σC : HE.GK (RatFunc F) →* RingAut C)
    (hC : IsDicksonGenericCurve c d wC yC σC),
  ∀ n : ℕ, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
    ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) → ∀ g, HE.InertAt g w → ∀ x : Pic0Tors (RatFuncClosure F) C (l ^ n),
      Pic0Tors.push placeDegreeAutInvariant_holds.{0} (GenericCurveGaloisAut σC (isDicksonGenericCurve_sig hC) g) (l ^ n) x = x

theorem inertiaFixesTrace_of_quotient_unramified (hQ : DicksonQuotientPushPull) (hU : DicksonCurveUnramified) : KloostermanInertiaFixesTrace := by
  intro l _ hl F _ _ _ hF c d hd Y _ _ z y σ κ io hG n w hw hinf g hg x
  obtain ⟨C, _, _, wC, yC, σC, hC, pu, pl, h1, h2⟩ := hQ l hl F hF c d hd Y z y σ κ io hG n
  rw [← h1, ← h2, hU l hl F hF c d hd C wC yC σC hC n w hw hinf g hg]

end G
end PadicSections
