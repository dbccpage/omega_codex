import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Statement
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitWords.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def N0M {Mo W : Type} [Monoid Mo] [CommRing W] {r : ℕ} (Rt : Mo →* Matrix (Fin r) (Fin r) W) :
    Submodule W (Fin r → W) :=
  Submodule.span W {v | ∃ (B₁ B B' B₂ : Mo) (x : Fin r → W),
    v = (Rt B₁ * (Rt (B * B') - Rt (B' * B)) * Rt B₂).mulVec x}

def GroupAlgebraTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W0 : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W]
    [TopologicalSpace W] [WRing p W] [IsDiscreteValuationRing W] [CharZero W]
    [Finite (IsLocalRing.ResidueField W)] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    [CommRing W0] [IsDomain W0] [Algebra ℤ_[p] W0] [TopologicalSpace W0] [WRing p W0]
    (ϖ : W), Irreducible ϖ →
  ∀ (Mo : Type) [Monoid Mo] (HH : Type) [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH]
    [CompactSpace HH] [TotallyDisconnectedSpace HH] (ia : HH →* Mo)
    (r s : ℕ) (Rt : Mo →* Matrix (Fin r) (Fin r) W) (Ru : Mo →* Matrix (Fin s) (Fin s) W)
    (G : Type) [Group G] [Fintype G] (PP : Type) [Fintype PP]
    (ch : G → Mo →* Wˣ) (la : PP → Mo →* Wˣ) (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) W0),
    (∀ i j, Continuous fun h => Rt (ia h) i j) →
    (∀ i j, Continuous fun h => (pi h : Matrix (Fin 2) (Fin 2) W0) i j) →
    (∀ g, Continuous fun h => ((ch g (ia h) : Wˣ) : W)) →
    (∀ P, Continuous fun h => ((la P (ia h) : Wˣ) : W)) →
    (∀ s' : Matrix.SpecialLinearGroup (Fin 2) W0, ∃ h, (pi h : Matrix (Fin 2) (Fin 2) W0) = s') →
  ∀ io : Matrix (Fin r) (Fin s) W, Function.Injective io.mulVec → (∀ B, io * Ru B = Rt B * io) →
  ∀ ρ : Representation W G (Fin r → W),
    (∀ g B x, ρ g ((Rt B).mulVec x) = ((ch g B : Wˣ) : W) • (Rt B).mulVec (ρ g x)) →
    (∀ n : ℕ, 1 ≤ n → ∀ E' : Submodule W (Fin n → Fin r → W), (∀ m ∈ E', ∀ c, m c ∈ N0M Rt) →
      (∀ h : HH, pi h = 1 → (∀ g, ch g (ia h) = 1) →
        ∀ m ∈ E', (fun c => (Rt (ia h)).mulVec (m c)) ∈ E') →
      ∃ I : ℕ → Set (G → Fin n → W),
        (∀ κ, ∀ i ∈ I κ, ∀ x ∈ N0M Rt, ∃ e ∈ E', ∃ z : Fin n → Fin r → W, repSumAction ρ i x = e + ϖ ^ κ • z) ∧
        ∀ κ κ₁, κ₁ ≤ κ → ∀ ph : Matrix (Fin n) (Fin n) (MonoidAlgebra W G),
          (∀ i ∈ I κ, ∀ c, ∃ z : MonoidAlgebra W G, ph.mulVec (monoidAlgebraVector i) c = ϖ ^ κ₁ • z) →
          ∀ m ∈ E', ∃ z : Fin n → Fin r → W, monoidAlgebraMatrixAction ρ ph m = ϖ ^ κ₁ • z) →
  ∃ k : HH, ¬ IsScal (pi k) ∧ (∀ P, la P (ia k) = 1) ∧
    ∀ B : Mo, Matrix.trace (Ru (B * ia k)) = Matrix.trace (Ru B)

end Hzk
end G
end PadicSections
