import Mathlib

open Matrix Topology Filter
open scoped LinearAlgebra.Projectivization

noncomputable section
namespace MumfordTateTateForms.V

variable {K : IntermediateField ℚ ℂ} {n : ℕ}

instance projTop (n : ℕ) : TopologicalSpace (ℙ ℂ (Fin n → ℂ)) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ (Fin n → ℂ))))

abbrev Zeros (T : Finset (MvPolynomial (Fin n) K)) : Type :=
  {p : ℙ ℂ (Fin n → ℂ) // ∀ f ∈ T, MvPolynomial.aeval p.rep f = 0}

def jac (T : Finset (MvPolynomial (Fin n) K)) (v : Fin n → ℂ) : Matrix T (Fin n) ℂ :=
  fun f i => MvPolynomial.aeval v (MvPolynomial.pderiv i f.1)

structure Curve (K : IntermediateField ℚ ℂ) (n : ℕ) where
  T : Finset (MvPolynomial (Fin (n + 2)) K)
  form : ∀ f ∈ T, ∃ d, f.IsHomogeneous d
  smooth : ∀ p : Zeros T, (jac T p.1.rep).rank = n
  conn : ConnectedSpace (Zeros T)
  nontriv : Nontrivial (Zeros T)
  free : ∀ p : Zeros T, p.1.rep 0 ≠ 0 ∨ p.1.rep 1 ≠ 0
  x : Zeros T
  x_rat : ∀ i, x.1.rep i / x.1.rep 0 ∈ K
  x_one : x.1.rep 1 = 0
  param : ∀ w, jac T x.1.rep *ᵥ w = 0 → w 0 = 0 → w 1 = 0 → w = 0

def aug (G : Type) [Group G] : Ideal (MonoidAlgebra ℤ G) :=
  RingHom.ker (MonoidAlgebra.lift ℤ ℤ G 1)
abbrev Lam (G : Type) [Group G] (k : ℕ) : Type := MonoidAlgebra ℤ G ⧸ aug G ^ (k + 1)
abbrev Lat (G : Type) [Group G] (k : ℕ) : Type := Lam G k ⧸ Submodule.torsion ℤ (Lam G k)
def co {G : Type} [Group G] {k s : ℕ} (b : Module.Basis (Fin s) ℤ (Lat G k)) (S : Type) [Ring S]
    (γ : G) : Fin s → S := fun i =>
  (b.repr (Submodule.Quotient.mk (Submodule.Quotient.mk (MonoidAlgebra.of ℤ G γ))) i : ℤ)
def tensorPowerMatrix {S : Type} [CommRing S] {s : ℕ} (i : ℕ) (R : Matrix (Fin s) (Fin s) S) :
    Matrix (Fin i → Fin s) (Fin i → Fin s) S := fun a a' => ∏ x, R (a x) (a' x)

namespace Curve
variable (C : Curve K n)

abbrev Pi1 : Type := FundamentalGroup (Zeros C.T) C.x
abbrev Fn : Type := ∀ p : Zeros C.T, Path.Homotopic.Quotient C.x p → ℂ

variable {C}
def Loc (F : C.Fn) (p : Zeros C.T) (c : Path.Homotopic.Quotient C.x p) (g : Zeros C.T → ℂ) : Prop :=
  ∃ U ∈ 𝓝 p, ∀ q (δ : Path p q), (∀ t, δ t ∈ U) →
    F q (c.trans (Path.Homotopic.Quotient.mk δ)) = g q
def IsSec (d : ℕ) (F : C.Fn) : Prop :=
  ∀ p c a, p.1.rep a ≠ 0 → ∃ g : (Fin (n + 2) → ℂ) → ℂ,
    AnalyticAt ℂ g ((p.1.rep a)⁻¹ • p.1.rep) ∧
    Loc F p c fun q => q.1.rep a ^ d * g ((q.1.rep a)⁻¹ • q.1.rep)
def HasExp (d : ℕ) (F : C.Fn) (γ : C.Pi1) (f : PowerSeries ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (∀ j, PowerSeries.coeff j f = iteratedDeriv j g 0 / j.factorial) ∧
    Loc F C.x (FundamentalGroup.toPath γ) fun q => q.1.rep 0 ^ d * g (q.1.rep 1 / q.1.rep 0)

variable {k s : ℕ} (b : Module.Basis (Fin s) ℤ (Lat C.Pi1 k))
def IsLevel (N d : ℕ) (F : C.Fn) : Prop :=
  IsSec d F ∧ ∀ γ : C.Pi1, co b (ZMod N) γ = co b (ZMod N) 1 →
    ∀ p c, F p (Path.Homotopic.Quotient.trans (FundamentalGroup.toPath γ) c) = F p c
def Conj (σ : ℂ ≃ₐ[K] ℂ) (d : ℕ) (F F' : C.Fn) (γ γ' : C.Pi1) : Prop :=
  ∃ f, HasExp d F γ f ∧ HasExp d F' γ' (PowerSeries.map (σ : ℂ →+* ℂ) f)
def IsGalMod (σ : ℂ ≃ₐ[K] ℂ) (N : ℕ) (R : Matrix (Fin s) (Fin s) (ZMod N)) : Prop :=
  (∀ d F, IsLevel b N d F → ∃ F', IsLevel b N d F' ∧ Conj σ d F F' 1 1) ∧
  ∀ γ γ' : C.Pi1, (∀ d F F', IsLevel b N d F → IsLevel b N d F' → Conj σ d F F' 1 1 →
    Conj σ d F F' γ γ') ↔ R *ᵥ co b (ZMod N) γ = co b (ZMod N) γ'
def IsGal (l : ℕ) [Fact l.Prime] (σ : ℂ ≃ₐ[K] ℂ) (R : Matrix (Fin s) (Fin s) ℤ_[l]) : Prop :=
  ∀ ν : ℕ, IsGalMod b σ (l ^ ν) (R.map (PadicInt.toZModPow ν))
def Tate (l : ℕ) [Fact l.Prime] (i j : ℕ) : Set (Matrix (Fin i → Fin s) (Fin j → Fin s) ℚ_[l]) :=
  {e | ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧ ∀ σ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ F, σ z = z) →
    ∀ R, IsGal b l σ R → tensorPowerMatrix i (R.map (↑)) * e = e * tensorPowerMatrix j (R.map (↑))}

end Curve

def Head : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (n : ℕ) (C : Curve K n) (k : ℕ),
    Module.Finite ℤ (Lam C.Pi1 k) ∧ ∀ (s : ℕ) (b : Module.Basis (Fin s) ℤ (Lat C.Pi1 k)),
      (∀ (l : ℕ) [Fact l.Prime] (σ : ℂ ≃ₐ[K] ℂ), ∃! R, Curve.IsGal b l σ R) ∧
      ∀ i j : ℕ, ∃ W : Submodule ℚ (Matrix (Fin i → Fin s) (Fin j → Fin s) ℚ),
        ∀ (l : ℕ) [Fact l.Prime], Curve.Tate b l i j =
          SetLike.coe (Submodule.span ℚ_[l]
            ((fun w : Matrix _ _ ℚ => w.map (Rat.cast : ℚ → ℚ_[l])) '' (W : Set _)))

end MumfordTateTateForms.V
