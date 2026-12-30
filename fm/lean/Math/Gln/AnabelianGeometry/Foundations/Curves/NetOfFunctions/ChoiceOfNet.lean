import Gln.AnabelianGeometry.Foundations.Curves.Nets.TangentMembers

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k F) in
def NetChoiceHypotheses (p : ℕ) (y : F) (Z B0 : HDiv k F) : Prop :=
  IsFunField k F ∧ IsAlgClosed k ∧ CharP k p ∧ p.Prime ∧ p ≠ 2 ∧ IsDivOf k F y (Z - B0) ∧
    0 ≤ Z ∧ (∀ V, Z V = 0 ∨ B0 V = 0) ∧ IsReducedEffectiveDivisor₂ B0 ∧ B0 ≠ 0

def IsGoodNetChoice (y g : F) (B0 W : HDiv k F) : Prop :=
  IsReducedEffectiveDivisor₂ W ∧ W ≠ 0 ∧ (∀ V, B0 V = 0 ∨ W V = 0) ∧
    Int.gcd (HDiv.deg W) (HDiv.deg B0) = 1 ∧
    (∃ Zg : HDiv k F, IsDivOf k F g (Zg - W) ∧ 0 ≤ Zg ∧ ∀ V, Zg V = 0 ∨ W V = 0) ∧
    (∀ w, W w ≠ 0 → ∃ (c : k) (E : HDiv k F), IsDivOf k F (y - algebraMap k F c) E ∧ E w = 1) ∧
    ∀ x : HPlace k F, ∃ s D, IsNetMember y g (B0 + W) s D ∧ D x = 1

variable (k F) in
def GoodNetChoiceExists (p : ℕ) : Prop := ∀ (y : F) (Z B0 : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  ∃ (g : F) (W : HDiv k F), IsGoodNetChoice y g B0 W

variable (k F) in
def DerivationExists (p : ℕ) : Prop := ∀ (y : F) (Z B0 : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  ∃ δ : Derivation k F F, δ y = 1

variable (k F) in
def NetGeneratesField (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  IsGoodNetChoice y g B0 W → IntermediateField.adjoin k ({y, g} : Set F) = ⊤

variable (k F) in
def SecondDerivNeZero (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F),
  NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 → δ (δ g) ≠ 0

variable (k F) in
def DualCoordsGenerateField (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F),
  NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 →
    IntermediateField.adjoin k ({δ g, g - y * δ g} : Set F) = ⊤

variable (k F) in
def DualCurveFormExists (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F),
  NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 →
    ∃ De : MvPolynomial (Fin 3) k, Irreducible De ∧ (∃ d, 2 ≤ d ∧ De.IsHomogeneous d) ∧
      ∀ G : MvPolynomial (Fin 3) k, (∃ d, G.IsHomogeneous d) →
        (MvPolynomial.aeval (![-(g - y * δ g), -(δ g), 1] : Fin 3 → F) G = 0 ↔ De ∣ G)

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def NetLinearIndependent (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  IsGoodNetChoice y g B0 W → LinearIndependent k ![(1 : F), y, g] ∧ InL (B0 + W) y ∧ InL (B0 + W) g

def NetMemberExists (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  IsGoodNetChoice y g B0 W → ∀ s : Fin 3 → k, s ≠ 0 → ∃ D, IsNetMember y g (B0 + W) s D ∧ 0 ≤ D

def NetBasePointFree (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  IsGoodNetChoice y g B0 W → ∀ x : HPlace k F, ∃ s D, s ≠ 0 ∧ IsNetMember y g (B0 + W) s D ∧ D x = 0

def TangentMemberExists (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  IsGoodNetChoice y g B0 W → ∀ x : HPlace k F, ∃ t, IsTangentMember y g (B0 + W) x t

def TangentMemberUnique (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  IsGoodNetChoice y g B0 W → ∀ x s t, IsTangentMember y g (B0 + W) x s → IsTangentMember y g (B0 + W) x t → ∃ c : k, s = c • t

def NonreducedTangentsFinite (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F),
  NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 → δ (δ g) ≠ 0 →
    IntermediateField.adjoin k ({δ g, g - y * δ g} : Set F) = ⊤ →
    {x | ∃ t, IsTangentMember y g (B0 + W) x t ∧ ¬ HasReducedResidualMember y g (B0 + W) x t}.Finite

def DualFormProperty (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F)
  (De : MvPolynomial (Fin 3) k), NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 →
    (∀ G : MvPolynomial (Fin 3) k, (∃ d, G.IsHomogeneous d) →
        (MvPolynomial.aeval (![-(g - y * δ g), -(δ g), 1] : Fin 3 → F) G = 0 ↔ De ∣ G)) →
    (∀ x t, IsTangentMember y g (B0 + W) x t → MvPolynomial.eval t De = 0) ∧
    ∀ G : MvPolynomial (Fin 3) k, (∃ d, G.IsHomogeneous d) →
      {x | ∃ t, IsTangentMember y g (B0 + W) x t ∧ MvPolynomial.eval t G = 0}.Infinite → De ∣ G

def PencilNonreducedFinite (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F), NetChoiceHypotheses k F p y Z B0 →
  IsGoodNetChoice y g B0 W → {c : k | ¬ HasReducedMember y g (B0 + W) ![-c, 1, 0]}.Finite

theorem goodNetChoice_of_dualForm (p : ℕ) (ha : GoodNetChoiceExists k F p) (hder : DerivationExists k F p) (hc : SecondDerivNeZero k F p)
    (hd : DualCoordsGenerateField k F p) (he : DualCurveFormExists k F p) (hli : NetLinearIndependent k F p) (hmem : NetMemberExists k F p)
    (hbpf : NetBasePointFree k F p) (htan : TangentMemberExists k F p) (htu : TangentMemberUnique k F p)
    (hrx : NonreducedTangentsFinite k F p) (hDe : DualFormProperty k F p) (hl : PencilNonreducedFinite k F p) :
    GoodNetChoice k F p := by
  intro hFF hk hch hp hp2 y Z B0 hy hZ hZB hB0 hB0ne
  have H : NetChoiceHypotheses k F p y Z B0 := ⟨hFF, hk, hch, hp, hp2, hy, hZ, hZB, hB0, hB0ne⟩
  obtain ⟨g, W, hG⟩ := ha y Z B0 H
  obtain ⟨δ, hδ⟩ := hder y Z B0 H
  obtain ⟨De, hDi, hDd, hDk⟩ := he y g Z B0 W δ H hG hδ
  obtain ⟨h1, h2, h3⟩ := hli y g Z B0 W H hG
  obtain ⟨hD1, hD2⟩ := hDe y g Z B0 W δ De H hG hδ hDk
  exact ⟨g, W, hG.1, hG.2.2.1, h1, h2, h3,
    { mem := hmem y g Z B0 W H hG
      basePointFree₄ := hbpf y g Z B0 W H hG
      tan := htan y g Z B0 W H hG
      tan_uniq := htu y g Z B0 W H hG
      finiteNonreducedTangent := hrx y g Z B0 W δ H hG hδ (hc y g Z B0 W δ H hG hδ) (hd y g Z B0 W δ H hG hδ)
      De := ⟨De, hDi, hDd, hD1, hD2⟩
      line := hl y g Z B0 W H hG }⟩

end G
end PadicSections
