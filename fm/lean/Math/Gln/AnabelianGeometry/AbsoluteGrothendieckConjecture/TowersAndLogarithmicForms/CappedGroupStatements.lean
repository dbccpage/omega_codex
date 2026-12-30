import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.OpenSubgroupDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroCuspWeightNorm : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F)
    (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → NoStableNoncuspidalClass p ρ x →
    ∀ (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V), IsOpen (V : Set F) → MarkSys p α' β' y →
      AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y → ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ H0) (ρ1 : H1 →* MulAut V),
      IsOpen (H1 : Set (padicInertiaSubgroup p)) → (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h1 σ.2⟩ v) →
      ∀ (w : ℤ) (φ : Fin n' → ℂ_[p] → ℂ_[p]), (∀ e, φ e 1 = 0) →
      (∀ (ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ) (r : ℕ) (ks : Fin r → ℤ), IsPPowerOrderChar p ⊤ ψ → HasCohomologyWeights p ρ1 ⊤ ψ r ks →
        ∑ e, φ e (ψ ⟨y e, Subgroup.mem_top _⟩ : ℂ_[p]) = ((∑ i, ks i - w : ℤ) : ℂ_[p])) →
      ∀ (e : Fin n') (ν : ℕ) (ζ : ℂ_[p]), 0 < ν → IsPrimitiveRoot ζ (p ^ ν) → ‖φ e ζ‖ = (p : ℝ) ^ ν

variable {p}
def Cap {X Y : Ctx p} (A : Arith X) (A' : Arith Y) (U : Subgroup X.F) (y0 : X.F) (π : X.F → Y.F) : Prop :=
  IsOpen (U : Set X.F) ∧ y0 ∈ U ∧ ContinuousOn π U ∧ (∀ u ∈ U, ∀ u' ∈ U, π (u * u') = π u * π u') ∧
  (∀ γ : Y.F, ∃ u ∈ U, π u = γ) ∧
  (∀ u ∈ U, π u = 1 ↔ u ∈ (Subgroup.closure {z | ∃ f ∈ U, z = f * y0 * f⁻¹}).topologicalClosure) ∧
  (∀ γ : Y.F, γ ∈ Cusp Y.x ↔ ∃ u ∈ U, u ∈ Cusp X.x ∧ π u = γ) ∧ Y.H0 ≤ X.H0 ∧ A'.G1 ≤ A.G1 ∧
  ∀ (σ : A.G1) (σ' : A'.G1), (σ : padicAbsGaloisGroup p) = σ' → ∀ u ∈ U, A.ρ1 σ u ∈ U ∧ π (A.ρ1 σ u) = A'.ρ1 σ' (π u)
variable (p)

def QuotientByCuspInertia : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → (∃ y0, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) ∧
      ∀ y0 : X.F, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U →
      ∃ (Y : Ctx p) (A' : Arith Y) (π : X.F → Y.F), Cap A A' U y0 π ∧ 3 ≤ Y.n ∧
        ∃ c1 : Fin Y.n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c1)

def BasicStatement : Prop := ∀ (X Y : Ctx p) (A : Arith X) (A' : Arith Y) (U : Subgroup X.F) (c : Fin X.n)
    (t y0 : X.F) (π : X.F → Y.F), Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U → Cap A A' U y0 π →
    ∀ (V' : Subgroup Y.F) (V : Subgroup X.F) (R : ℕ) (b' : Fin R → V'), IsOpen (V' : Set Y.F) →
      (∀ v, v ∈ V ↔ v ∈ U ∧ π v ∈ V') → IsFreeProPBasis p V' R b' →
      ∃ (q : ℕ) (f : Fin (q + 1) → X.F) (b : Fin (R + (q + 1)) → V), IsOpen (V : Set X.F) ∧
        IsFreeProPBasis p V (R + (q + 1)) b ∧ (∀ i, π (b (Fin.castAdd (q + 1) i)) = b' i) ∧
        (∀ k, (b (Fin.natAdd R k) : X.F) = f k * y0 * (f k)⁻¹) ∧ f 0 = 1 ∧ (∀ k, f k ∈ U) ∧
        ∀ u ∈ U, ∃! k, u * (f k)⁻¹ ∈ V

def GenusZeroTwistNormalizesCusp : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F) (x : Fin n → F),
    ProP p F → MarkSys p α β x → Ext p ρ1 ρ x → ∀ c : Fin n,
    ∃ (u : G1 → F) (ρ2 : G1 →* MulAut F) (e : Multiplicative ℤ_[p] →* F), Continuous u ∧
      (∀ σ τ, u (σ * τ) = u σ * ρ1 σ (u τ)) ∧ (∀ σ y, ρ2 σ y = u σ * ρ1 σ y * (u σ)⁻¹) ∧ Continuous e ∧
      e (Multiplicative.ofAdd 1) = x c ∧
      ∀ σ : G1, ρ2 σ (x c) = e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))

def MarkedExtensionSplits₂ : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* G1) (n : ℕ)
    (α β : Fin 0 → pr.ker) (x : Fin n → pr.ker), Continuous pr → Function.Surjective pr → ProP p pr.ker →
    MarkSys p α β x →
    (∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* pr.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ γ : E, ∃ t : pr.ker, γ * x c * γ⁻¹ =
        ((t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : pr.ker) : E)) →
    IsClosed (G1 : Set (padicAbsGaloisGroup p)) → ∀ c : Fin n, ∃ s : G1 →* E, Continuous s ∧ (∀ σ, pr (s σ) = σ) ∧
      ∀ σ, ∃ z ∈ Cyc (x c), s σ * x c * (s σ)⁻¹ = (z : E)

def L0c : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → X.g = 0 → 3 ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → IsLine1 p A.ρ1 X.x
def ReductionStatement : Prop := L0c p → GenusZeroLocalTheoremSplit p

end
end AbsoluteGrothendieck.CrossedProductTowers
