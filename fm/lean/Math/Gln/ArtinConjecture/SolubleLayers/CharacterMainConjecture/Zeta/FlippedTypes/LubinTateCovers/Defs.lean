import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.TestVector
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsDefs
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]

variable (p f K₀) in
structure Unr where
  e : ℕ → Emb p K₀
  r : Emb p K₀ → ℕ
  e_r : ∀ τ, e (r τ) = τ
  r_e : ∀ n, r (e n) = n % f
  t : K₀
  root : IsPrimitiveRoot t (p ^ f - 1)
  e_t : ∀ n, e n t = e 0 t ^ p ^ n
  basis : ∃ b : Module.Basis (Fin f) ℚ_[p] K₀, ∀ i, b i = t ^ i.1

structure Model (U : Unr p f K₀) (L : P.Cover B f κ) where
  C : Rec.Cover p K₀ Unit
  x : L.X ≃+ C.X
  o : WittVector p κ →+* K₀
  e_o : ∀ r a, U.e r (o a) = B.type L.τ₀ r a
  onto : ∀ c, ‖c‖ ≤ 1 → ∃ a, o a = c
  smul : ∀ a y, x (a • y) = o a • x y
  T_eq : ∀ y l, C.D.T (x y) () (Rec.ppow p l) = B.tm 0 (P.Phase.frobeniusZPow p l (L.c y))
  q_eq : ∀ τ y, C.q τ (x y) = B.Log f 0 (U.r τ) (L.c y)
  ind : C.IsInd f U.r fun _ => 1
  base : C.IsBase (fun _ => U.e 0) (x L.ξ)

def toEx (a : Rec.Pole p d) (i : d) : P.Phase.IntAwayPrime p := ⟨a.e i, let ⟨n, m, h⟩ := (a.e i).2; ⟨n, m, mod_cast h⟩⟩

variable (C : Rec.Cover p K₀ Unit)

def vec (τ₀ : Emb p K₀) (ξ : C.X) (Ψ : (d → K₀) → ℂ_[p]) : MvPolynomial (d × Emb p K₀) ℂ_[p] →ₗ[ℂ_[p]] M p d :=
  (MvPolynomial.basisMonomials _ ℂ_[p]).constr ℂ_[p] fun w : d × Emb p K₀ →₀ ℕ => (∏ a, ((w (a, τ₀)).factorial : ℂ_[p])) •
    (C.D.power d).frac (fun a => (fun x => C.q τ₀ (x a)) ^ (w (a, τ₀) + 1)) (fun (c : d → K₀) a => c a • ξ) Ψ
      (fun x => ∏ a, ∏ τ ∈ {τ₀}ᶜ, (C.q τ (x a) / C.q τ ξ) ^ w (a, τ)) 1

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K₀ K] [IsScalarTower ℚ_[p] K₀ K]

variable (K₀) in
def res (τ : Emb p K) : Emb p K₀ := τ.comp (IsScalarTower.toAlgHom ℚ_[p] K₀ K)

structure Induced (b : Module.Basis d K₀ K) where
  G : Rec.Cover p K d
  x : G.X ≃+ (d → C.X)
  T_eq : ∀ y i, G.D.T y i = C.D.T (x y i) ()
  q_eq : ∀ τ y, G.q τ y = ∑ i, τ (b i) * C.q (res K₀ τ) (x y i)
  smul : ∀ (a : K) y i, x (a • y) i = ∑ j, b.repr (a * b j) i • x y j

variable {C} in
def Induced.pt {b : Module.Basis d K₀ K} (H : Induced C b) (ξ : C.X) : H.G.X := H.x.symm fun i => b.repr 1 i • ξ

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
