import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Defs

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
variable {C A ι : Type} [CommRing C] [CommRing A] [Fintype ι]

def lin (x : A) : A⟦X⟧ := 1 + X * .C x

def lift (c : C → A) (n : A) (F : C⟦X⟧) : A⟦X⟧ := .mk fun j => c (coeff j F) * n ^ j

def mixed (c : C → A) (M N : Matrix ι ι C) : A := ∑ i, ∑ j, c (M i j) * c (N j i)

variable (C ι) in
structure Monad where
  (A B : Matrix ι ι C)
  l : C

def Monad.a (m : Monad C ι) : C := 1 - m.A.trace
def Monad.b (m : Monad C ι) : C := 1 - m.B.trace

@[simps] def Monad.map (m : Monad C ι) (f : C → A) : Monad A ι := ⟨m.A.map f, m.B.map f, f m.l⟩

def Monad.green (m : Monad C ι) (c : C → A) (ξ n : A) (g k : C) : A :=
  mixed c m.A (g • m.B) + ξ * c (g * m.a * m.b) + c (g * k ^ 2 * m.b) * c m.a + (ξ - n) * c (g * k ^ 2 * m.a * m.b) -
    (mixed c (m.l • m.A) ((g * k) • m.B) - mixed c m.A ((g * k * m.l) • m.B) - c (g * k * m.a * m.b) * c m.l)

variable [Algebra ℂ C] [Algebra ℂ A]

def logLin (x : A) : A⟦X⟧ := .mk fun j => -(j : ℂ)⁻¹ • (-x) ^ j

def harmonic (z ξ η : A) : A⟦X⟧ := 1 + X * .C z * (logLin (-η) * (lin (-η))⁻¹ʳ - logLin ξ * (lin ξ)⁻¹ʳ)

def chern (z ξ η σ : A) : A⟦X⟧ := harmonic z ξ η * (lin ξ * lin (-η) - X ^ 2 * .C σ)⁻¹ʳ

namespace Monad
variable (m : Monad C ι)

def denominator (c : C → A) (ξ η n : A) : A⟦X⟧ :=
  (lin ξ + X * lift c n (logLin (1 - m.a) - logLin 1)) * (lin (-η) - X * lift c n (logLin (1 - m.a - m.b) - logLin (1 - m.a))) -
    X ^ 2 * lin n * (m.map PowerSeries.C).green (lift c n) (.C ξ) (.C n) (lin (1 - m.a - m.b))⁻¹ʳ (lin (-m.a) * (lin (1 - m.a))⁻¹ʳ)

def chern (c : C → A) (ξ η n : A) : A⟦X⟧ := harmonic (c 1) ξ η * lin n * (m.denominator c ξ η n)⁻¹ʳ

structure Holds (G : GreenClassMap C A) (ξ η n : A) : Prop where
  left : G.IsRay m.A ξ
  right : G.IsRay m.B η
  agree : G.Agree m.A m.B
  trace : (m.A * m.B).trace = m.a * m.b
  flat_a : G.flat m.a (ξ - n) ∈ G.null
  flat_b : G.flat m.b (η + n) ∈ G.null
  slope (f) : G.bracket m.a f - 1 ⊗ₜ m.a * G.bracket m.l f ∈ G.null
  log : (G.a m.l + ξ - n) ⊗ₜ m.a ∈ G.null

variable (ι) in
abbrev Free := MvPolynomial (Option (Bool × ι × ι)) ℂ

def free : Monad (Free ι) ι := ⟨.of fun i j => .X (some (false, i, j)), .of fun i j => .X (some (true, i, j)), .X none⟩

def eval : Free ι →ₐ[ℂ] C := MvPolynomial.aeval fun v => v.elim m.l fun v => cond v.1 m.B m.A v.2.1 v.2.2

def flow : Derivation ℂ (Free ι) (Free ι) := MvPolynomial.mkDerivation ℂ fun v => v.elim (1 - free.a) fun w => cond w.1 free.b (-free.a) * .X v

variable (ι) in
def poly (j : ℕ) : MvPolynomial (Free ι ⊕ Fin 3) ℂ := coeff j (free.chern (fun f => .X (.inl f)) (.X (.inr 0)) (.X (.inr 1)) (.X (.inr 2)))

end Monad

def tangent {σ : Type} (u v : σ → A) (Φ : MvPolynomial σ ℂ) : A :=
  (MvPolynomial.aeval (fun i => (.inl (u i) + .inr (v i) : DualNumber A)) Φ).snd

def chernPoly (ι : Type) [Fintype ι] (j : ℕ) : MvPolynomial (Fin 4 ⊕ Bool × ι × ι) ℂ :=
  coeff j (lin (.X (.inl 3)) * chern (.X (.inl 0)) (.X (.inl 1)) (.X (.inl 2)) (∑ i, ∑ j, .X (.inr (false, i, j)) * .X (.inr (true, j, i))))

structure GreenClassMap.IsFlag (G : GreenClassMap C A) (M N : Matrix ι ι C) (ξ η : A) : Prop where
  left : G.IsRay M ξ
  right : G.IsRay N η
  agree : G.Agree M N
  trace : M.trace = 1 ∧ N.trace = 1
  mul : M * N = 0 ∧ N * M = 0

end FormsAsCovers.Summit.Height
