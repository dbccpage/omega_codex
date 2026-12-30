import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Statement
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {W : Type} [CommRing W] {pW : W} {Sg : Type}

def wordCharacterProduct {G : Type} (ch : G → Sg → Wˣ) (g : G) (w : List Sg) : Wˣ := (w.map (ch g)).prod

def Sym (q : ℕ) (Mt : Model W pW Sg) (G : Type) [Group G]
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[PowerQuotientRing W pW κ] Mt.A κ)) (ch : G → Sg → Wˣ) : Prop :=
  (∀ κ g x, Mt.ps κ (ac (κ + 1) g x) = ac κ g (Mt.ps κ x)) ∧ (∀ g d, ch g d ^ (q - 1) = 1) ∧
  ∀ κ g d x, ac κ g (Mt.T d κ x) =
    (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) (ch g d : W)) • Mt.T d κ (ac κ g x)

def modelSumAction {G : Type} [Group G] [Fintype G] (Mt : Model W pW Sg) (κ : ℕ)
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[PowerQuotientRing W pW κ] Mt.A κ)) {n : ℕ} (i : G → Fin n → W) (x : Mt.A κ) :
    Fin n → Mt.A κ :=
  fun c => ∑ g, (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) (i g c)) • ac κ g x

def phM {G : Type} [Group G] (Mt : Model W pW Sg) (κ : ℕ)
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[PowerQuotientRing W pW κ] Mt.A κ)) {n : ℕ}
    (ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G)) (m : Fin n → Mt.A κ) : Fin n → Mt.A κ :=
  fun c => ∑ d, (ph c d).coeff.sum (fun g w => (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) w) • ac κ g (m d))

def IoM (Mu Mt : Model W pW Sg) : Prop :=
  ∃ io : ∀ κ, Mu.A κ →ₗ[PowerQuotientRing W pW κ] Mt.A κ, (∀ κ, Function.Injective (io κ)) ∧
    (∀ d κ x, io κ (Mu.T d κ x) = Mt.T d κ (io κ x)) ∧ ∀ κ x, io κ (Mu.ps κ x) = Mt.ps κ (io (κ + 1) x)

def TrDiff (q : ℕ) (Md Mu : Model W pW Sg) : Prop :=
  ∃ (PP : Type) (_ : Fintype PP) (la : PP → Sg → Wˣ), (∀ P d, la P d ^ (q - 1) = 1) ∧
    ∀ κ (u : List Sg), max κ 1 ≤ u.length →
    ∀ (h1 : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ) (h2 : ∀ x ∈ Mu.L κ, Mu.ModelWordOperator κ u x ∈ Mu.L κ),
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict h1) =
        LinearMap.trace _ _ ((Mu.ModelWordOperator κ u).restrict h2) -
          ∑ P, Ideal.Quotient.mk (Ideal.span {pW ^ κ}) ((wordCharacterProduct la P u : Wˣ) : W)

end

def SymmetricModelLevelStatement {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p)
    (Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (G : Type) [Group G] [Fintype G]
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)) (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ)
    (Sl : Set (LetterTuple X)) (j : Fin X.J) : Prop :=
  ∃ w1 : List (LetterTuple X), (∀ d ∈ w1, d ∈ Sl) ∧ ∀ κ, 1 ≤ κ → ∃ n1 : ℕ,
  ∀ w : List (LetterTuple X), (∀ d ∈ w, d ∈ Sl) → w1.IsInfix w → n1 ≤ w.length → (∀ g, wordCharacterProduct ch g w = 1) →
  ∀ n : ℕ, 1 ≤ n → ∀ E' : Submodule (Wkk X om κ) (Fin n → Mt.A κ),
    (∀ m ∈ E', ∀ c, Mt.ModelWordOperator κ w (m c) = m c) →
    (∀ vs : List (List (LetterTuple X)), (∀ v ∈ vs, (∀ d ∈ v, d ∈ Sl) ∧ v.map (prj X j) = w.map (prj X j) ∧
        ∀ g, wordCharacterProduct ch g v = 1) →
      ∀ m ∈ E', (fun c => Mt.ModelWordOperator κ w (Mt.ModelWordOperator κ vs.flatten (m c))) ∈ E') →
  ∃ Is : Set (G → Fin n → WittRingOfSource X om),
    (∀ i ∈ Is, ∀ x : Mt.A κ, Mt.ModelWordOperator κ w x = x →
      x ∈ Submodule.span (Wkk X om κ) {z | ∃ x' : Mt.A κ, Mt.ModelWordOperator κ w x' = x' ∧
        ∃ u u' : List (LetterTuple X), u.Perm u' ∧ z = Mt.ModelWordOperator κ u x' - Mt.ModelWordOperator κ u' x'} →
      modelSumAction Mt κ ac i x ∈ E') ∧
    ∀ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) G),
      (∀ i ∈ Is, ∀ c, ∃ z : MonoidAlgebra (WittRingOfSource X om) G, ph.mulVec (monoidAlgebraVector i) c = (p : WittRingOfSource X om) ^ κ₁ • z) →
      ∀ m ∈ E', ∃ z : Fin n → Mt.A κ, phM Mt κ ac ph m =
        (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((p : WittRingOfSource X om) ^ κ₁)) • z

end Hzk
end G
end PadicSections
