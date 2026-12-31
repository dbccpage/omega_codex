import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Defs
import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Decomposition

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

def CornerMonoidDataExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ j : Fin X.J,
  ∀ (W0 : Subring (PadicAlgCl p)) (Mv : Model W0 (p : W0) (SiV X)), KummerReductionSourceData.WRing X om W0 → Mv.IsNonemptyWordModel → TgtV Mv →
  ∀ Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → Mu.IsNonemptyWordModel → Mt.IsNonemptyWordModel →
  ∀ (PP : Type) [Fintype PP] (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ), (∀ P d, la P d ^ (qq X - 1) = 1) →
  ∀ iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ, (∀ κ, Function.Injective (iom κ)) →
    (∀ d κ x, iom κ (Mu.T d κ x) = Mt.T d κ (iom κ x)) → (∀ κ x, iom κ (Mu.ps κ x) = Mt.ps κ (iom (κ + 1) x)) →
  ∀ (G : Type) [Group G] [Fintype G] (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ))
    (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ), Sym (qq X) Mt G ac ch →
  ∃ D : CornerMonoidData X om Md Mu Mt Mv G PP j, D.IsCornerMonoidData ch la ac iom ∧
    (∀ i j, Continuous fun h => D.Rt (D.ia h) i j) ∧
    (∀ i j, Continuous fun h => (D.pi h : Matrix (Fin 2) (Fin 2) W0) i j) ∧
    (∀ g, Continuous fun h => ((D.chM g (D.ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) ∧
    (∀ P, Continuous fun h => ((D.laM P (D.ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) ∧
    (∀ s' : Matrix.SpecialLinearGroup (Fin 2) W0, ∃ h, (D.pi h : Matrix (Fin 2) (Fin 2) W0) = s') ∧
    Function.Injective D.io.mulVec ∧ (∀ B, D.io * D.Ru B = D.Rt B * D.io) ∧
    ∀ g B x, D.ρ g ((D.Rt B).mulVec x) = ((D.chM g B : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) • (D.Rt B).mulVec (D.ρ g x)

def CornerLevelCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ j : Fin X.J,
  ∀ (W0 : Subring (PadicAlgCl p)) (Mv : Model W0 (p : W0) (SiV X)), KummerReductionSourceData.WRing X om W0 → Mv.IsNonemptyWordModel → TgtV Mv →
  ∀ Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → Mu.IsNonemptyWordModel → Mt.IsNonemptyWordModel →
  ∀ (PP : Type) [Fintype PP] (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ),
  ∀ (G : Type) [Group G] [Fintype G] (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ))
    (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ), Sym (qq X) Mt G ac ch → SymmetricModelLevelStatement X om Mt G ac ch (Slj X j) j →
  ∀ D : CornerMonoidData X om Md Mu Mt Mv G PP j, D.IsCornerMonoidData ch la ac iom →
    ∀ n : ℕ, 1 ≤ n → ∀ E' : Submodule (WittRingOfSource X om) (Fin n → Fin D.r → WittRingOfSource X om), (∀ m ∈ E', ∀ c, m c ∈ N0M D.Rt) →
      (∀ h : D.HH, D.pi h = 1 → (∀ g, D.chM g (D.ia h) = 1) →
        ∀ m ∈ E', (fun c => (D.Rt (D.ia h)).mulVec (m c)) ∈ E') →
      ∃ I : ℕ → Set (G → Fin n → WittRingOfSource X om),
        (∀ κ, ∀ i ∈ I κ, ∀ x ∈ N0M D.Rt, ∃ e ∈ E', ∃ z : Fin n → Fin D.r → WittRingOfSource X om,
          repSumAction D.ρ i x = e + (p : WittRingOfSource X om) ^ κ • z) ∧
        ∀ κ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) G),
          (∀ i ∈ I κ, ∀ c, ∃ z : MonoidAlgebra (WittRingOfSource X om) G, ph.mulVec (monoidAlgebraVector i) c = (p : WittRingOfSource X om) ^ κ₁ • z) →
          ∀ m ∈ E', ∃ z : Fin n → Fin D.r → WittRingOfSource X om, monoidAlgebraMatrixAction D.ρ ph m = (p : WittRingOfSource X om) ^ κ₁ • z

def BBack : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ j : Fin X.J,
  ∀ (W0 : Subring (PadicAlgCl p)) (Mv : Model W0 (p : W0) (SiV X)), KummerReductionSourceData.WRing X om W0 → Mv.IsNonemptyWordModel → TgtV Mv →
  ∀ Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → Mu.IsNonemptyWordModel → Mt.IsNonemptyWordModel →
  ∀ (PP : Type) [Fintype PP] (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ),
    (∀ κ (u : List (LetterTuple X)), max κ 1 ≤ u.length →
    ∀ (h1 : ∀ x ∈ Md.L κ, Md.ModelWordOperator κ u x ∈ Md.L κ) (h2 : ∀ x ∈ Mu.L κ, Mu.ModelWordOperator κ u x ∈ Mu.L κ),
      LinearMap.trace _ _ ((Md.ModelWordOperator κ u).restrict h1) =
        LinearMap.trace _ _ ((Mu.ModelWordOperator κ u).restrict h2) -
          ∑ P, Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((wordCharacterProduct la P u : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) →
  ∀ (iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ) (G : Type) [Group G] [Fintype G]
    (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)) (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ),
  ∀ D : CornerMonoidData X om Md Mu Mt Mv G PP j, D.IsCornerMonoidData ch la ac iom →
  ∀ k : D.HH, ¬ IsScal (D.pi k) → (∀ P, D.laM P (D.ia k) = 1) →
    (∀ B : D.Mo, Matrix.trace (D.Ru (B * D.ia k)) = Matrix.trace (D.Ru B)) →
    LetterConditionOnModels Md Mv (Slj X j) j

theorem model_statement_of_level_descent (hT : CornerMonoidDataExists) (hL : CornerLevelCondition) (hB : BBack) (hA : WittRingAlgebraicStatement) : DigitWordLemmaModelPart := by
  intro p _ K _ X _ hX om hom j W0 Mv hW hMv hTg Md Mu Mt hMd hMu hMt hTD hIo G _ _ ac ch hsym hblm
  obtain ⟨PP, _, la, hla, htr⟩ := hTD
  obtain ⟨iom, hinj, hTio, hps⟩ := hIo
  obtain ⟨D, hD, hc1, hc2, hc3, hc4, hsl, hioi, hioc, hρ⟩ :=
    hT p K X hX om hom j W0 Mv hW hMv hTg Md Mu Mt hMd hMu hMt PP la hla iom hinj hTio hps G ac ch hsym
  obtain ⟨k, hk1, hk2, hk3⟩ := hA p K X hX om hom W0 hW D.Mo D.HH D.ia D.r D.s D.Rt D.Ru G PP D.chM
    D.laM D.pi hc1 hc2 hc3 hc4 hsl D.io hioi hioc D.ρ hρ
    (hL p K X hX om hom j W0 Mv hW hMv hTg Md Mu Mt hMd hMu hMt PP la iom G ac ch hsym hblm D hD)
  exact hB p K X hX om hom j W0 Mv hW hMv hTg Md Mu Mt hMd hMu hMt PP la htr iom G ac ch D hD k hk1 hk2 hk3

end Hzk
end G
end PadicSections
