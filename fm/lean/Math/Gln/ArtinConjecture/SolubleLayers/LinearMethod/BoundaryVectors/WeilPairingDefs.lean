import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.LaurentSeries
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.GrothendieckSymbol
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCover
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {I ι X R A : Type} [Fintype I] [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

def inc : Z2 p →+* ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (Z2 p).subtype

def rat (a : I → PInvertedNaturals p) : I → ℚ := fun i => a i

abbrev BanachLaurentSeries.pp {ρ : I → ℝ} (a : Pole p I) : BanachLaurentSeries R ρ →+ R := BanachLaurentSeries.coeff (-rat a.e)

variable (D : Disc p I X) (ρ : I → ℝ)

structure IsRad : Prop where
  pos : ∀ i, 0 < ρ i
  lt : ∀ i, ρ i < 1

def box : Set X := {x | ∀ i, ‖D.T x i 1‖ ≤ ρ i}

def ofFun (f : X → ℂ_[p]) : BanachLaurentSeries ℂ_[p] ρ := ∑' a, BanachLaurentSeries.single ρ (rat a) (D.coeff f a)

def ofInt (j : Z2 p →+* R) (f : X → ℂ_[p]) : BanachLaurentSeries R ρ := ∑' a, BanachLaurentSeries.single ρ (rat a) (j (invFun inc (D.coeff f a)))

def IsKernel [DecidableEq I] (u : I → X → ℂ_[p]) (g : X → ℂ_[p]) (C : ℝ) (κ : (I →₀ ℕ) → Pole p I → ℂ_[p]) : Prop :=
  ∃ c, Symbol.IsCof (BanachLaurentSeries.reg ℂ_[p] ρ) (fun i => ofFun D ρ (u i)) c ∧ (∀ i j, ‖c i j‖ ≤ C) ∧
    ∀ m a, κ m a = BanachLaurentSeries.pp a (ofFun D ρ g * Symbol.kap c m)

def pair [CommRing A] : ((I →₀ ℕ) → A) ≃ₗ[A] MvPolynomial I A →ₗ[A] A := (MvPolynomial.basisMonomials I A).constr A

def mahlerCoefficient [CommRing A] (z : I → A) (𝔣 : (I →₀ ℕ) → A) (m : I →₀ ℕ) : A := pair 𝔣 (∏ i, (.X i - .C (z i)) ^ m i)

def avg [DecidableEq I] (M : ℕ) (h : (I → ℕ) → ℂ_[p]) : ℂ_[p] := (∑ k : I → Fin M, h fun i => k i) / M ^ Fintype.card I

def latPt [Ring A] (b : I → A) (k : I → ℕ) : A := 1 + ∑ i, k i • b i

variable (𝔈 : Curve p) [Fintype ι] [DecidableEq ι] (ω : Q2 p) (o : ι) (γ : ι → Matrix ι ι (Q2 p))

def weil (Γ : Matrix ι ι (Q2 p)) (x : ι ⊕ ι → 𝔈.X) : ℂ_[p] := ∏ i, ∏ j, 𝔈.E (Γ i j • x (.inl i)) (x (.inr j))

structure IsThin : Prop where
  seven : 7 ≤ p
  pow : ω ^ (p - 1) = -1
  left : ∀ l j, γ l o j = if l = j then 1 else 0
  right : ∀ l i, γ l i o = if l = i then 1 else 0
  small : ∀ l i j, i ≠ o → j ≠ o → ‖γ l i j‖ ≤ (p : ℝ)⁻¹

def thin [CommRing A] (a b : ι → A) (l : ι) : A := if l = o then a o * b o else a o * b l + a l * b o

def WeilPairingCoordinate (i : ι ⊕ ι) : (ι ⊕ ι → 𝔈.X) → ℂ_[p] := weil 𝔈 (Sum.elim γ (fun l => ω • γ l) i)

def centre [CommRing A] (T : A) (i : ι ⊕ ι) : A := if i = .inl o then 1 + T else 1

variable (p ι) in
def radii (t : ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun _ => t ^ (p / (p + 1) : ℝ)) fun _ => t ^ (1 / (p + 1) : ℝ)

def IsWeilKernel (T : ℂ_[p]) (g : (ι ⊕ ι → 𝔈.X) → ℂ_[p]) (κ : (ι ⊕ ι →₀ ℕ) → Pole p (ι ⊕ ι) → ℂ_[p]) : Prop :=
  IsKernel (𝔈.disc (ι ⊕ ι)) (radii p ι (‖T‖ ^ (3 / 4 : ℝ))) (fun i x => WeilPairingCoordinate 𝔈 ω γ i x - centre o T i) g (‖T‖ ^ p ^ 3)⁻¹ κ

end ArtinSoluble.L.Vec
