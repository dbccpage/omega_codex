import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet

namespace PadicSections
namespace G

open PadicSections.B

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def DualCoordsGenerateFieldOfGen (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F),
  NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 →
    IntermediateField.adjoin k ({y, g} : Set F) = ⊤ → δ (δ g) ≠ 0 →
    IntermediateField.adjoin k ({δ g, g - y * δ g} : Set F) = ⊤

def DualCurveFormExistsOfGen (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F),
  NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 →
    IntermediateField.adjoin k ({y, g} : Set F) = ⊤ → δ (δ g) ≠ 0 →
    ∃ De : MvPolynomial (Fin 3) k, Irreducible De ∧ (∃ d, 2 ≤ d ∧ De.IsHomogeneous d) ∧
      ∀ G : MvPolynomial (Fin 3) k, (∃ d, G.IsHomogeneous d) →
        (MvPolynomial.aeval (![-(g - y * δ g), -(δ g), 1] : Fin 3 → F) G = 0 ↔ De ∣ G)

def HomogeneousDualFormProperty (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F)
  (De : MvPolynomial (Fin 3) k), NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 →
    (∃ d, De.IsHomogeneous d) →
    (∀ G : MvPolynomial (Fin 3) k, (∃ d, G.IsHomogeneous d) →
        (MvPolynomial.aeval (![-(g - y * δ g), -(δ g), 1] : Fin 3 → F) G = 0 ↔ De ∣ G)) →
    (∀ x t, IsTangentMember y g (B0 + W) x t → MvPolynomial.eval t De = 0) ∧
    ∀ G : MvPolynomial (Fin 3) k, (∃ d, G.IsHomogeneous d) →
      {x | ∃ t, IsTangentMember y g (B0 + W) x t ∧ MvPolynomial.eval t G = 0}.Infinite → De ∣ G

theorem goodNetChoice_of_homogeneousDualForm (p : ℕ) (ha : GoodNetChoiceExists k F p) (hder : DerivationExists k F p) (hb : NetGeneratesField k F p)
    (hc : SecondDerivNeZero k F p) (hd : DualCoordsGenerateFieldOfGen k F p) (he : DualCurveFormExistsOfGen k F p) (hli : NetLinearIndependent k F p)
    (hmem : NetMemberExists k F p) (hbpf : NetBasePointFree k F p) (htan : TangentMemberExists k F p)
    (htu : TangentMemberUnique k F p) (hrx : NonreducedTangentsFinite k F p) (hDe : HomogeneousDualFormProperty k F p)
    (hl : PencilNonreducedFinite k F p) : GoodNetChoice k F p := by
  intro hFF hk hch hp hp2 y Z B0 hy hZ hZB hB0 hB0ne
  have H : NetChoiceHypotheses k F p y Z B0 := ⟨hFF, hk, hch, hp, hp2, hy, hZ, hZB, hB0, hB0ne⟩
  obtain ⟨g, W, hG⟩ := ha y Z B0 H
  obtain ⟨δ, hδ⟩ := hder y Z B0 H
  have hB := hb y g Z B0 W H hG
  have hC := hc y g Z B0 W δ H hG hδ
  obtain ⟨De, hDi, hDd, hDk⟩ := he y g Z B0 W δ H hG hδ hB hC
  obtain ⟨h1, h2, h3⟩ := hli y g Z B0 W H hG
  obtain ⟨hD1, hD2⟩ := hDe y g Z B0 W δ De H hG hδ (let ⟨d, _, hd⟩ := hDd; ⟨d, hd⟩) hDk
  exact ⟨g, W, hG.1, hG.2.2.1, h1, h2, h3,
    { mem := hmem y g Z B0 W H hG
      basePointFree₄ := hbpf y g Z B0 W H hG
      tan := htan y g Z B0 W H hG
      tan_uniq := htu y g Z B0 W H hG
      finiteNonreducedTangent := hrx y g Z B0 W δ H hG hδ hC (hd y g Z B0 W δ H hG hδ hB hC)
      De := ⟨De, hDi, hDd, hD1, hD2⟩
      line := hl y g Z B0 W H hG }⟩

end G
end PadicSections
