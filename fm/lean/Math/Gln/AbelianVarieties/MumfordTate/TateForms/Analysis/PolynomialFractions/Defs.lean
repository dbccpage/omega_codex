import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part08

open Matrix MvPolynomial Filter Topology Complex

noncomputable section
namespace MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.AE (U o Hol)

abbrev R (m : ℕ) := MvPolynomial (Option (Fin m)) ℤ
abbrev PolynomialFractionsAmbient (m n : ℕ) := Matrix (Fin n) (Fin n) (R m)
variable {m n : ℕ}
def zv {S : Type} (z : S) (v : Fin m → S) : Option (Fin m) → S := fun i => i.elim z v
def line {S : Type} [CommRing S] (v : Fin m → S) (P : R m) : Polynomial S := aeval (zv Polynomial.X fun i => Polynomial.C (v i)) P
def ap {S : Type} [CommRing S] (p : Matrix (Fin n × Fin n) (Fin n × Fin n) S) (A : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  .of fun a b => ∑ c, p (a, b) c * A c.1 c.2

section
variable {τ : Type} [Fintype τ] [DecidableEq τ] {s : MvPolynomial τ ℤ} {x : U s}
def loc (F : UniversalCover₂ x → ℂ) (y : UniversalCover₂ x) : (τ → ℂ) → ℂ := Classical.epsilon fun g => AnalyticAt ℂ g y.1.1 ∧ ∀ᶠ y' in 𝓝 y, F y' = g y'.1.1
def pd (i : τ) (F : UniversalCover₂ x → ℂ) (y : UniversalCover₂ x) : ℂ := fderiv ℂ (loc F y) y.1.1 (Pi.single i 1)
end
section
variable {s : R m} {x : U s}
def universalCoverComplexValue (y : UniversalCover₂ x) : ℂ := y.1.1 none
def vv (y : UniversalCover₂ x) (i : Fin m) : ℂ := y.1.1 (some i)
def JoinedInLine (y y' : UniversalCover₂ x) : Prop := JoinedIn {t | vv t = vv y} y y'
def Cusp (κ : ℂ → UniversalCover₂ x) : Prop := ContinuousOn κ {w | 0 < w.im} ∧ ∃ (v : Fin m → ℂ) (r : ℝ), 0 < r ∧
  ((∃ a, aeval (zv a v) s = 0 ∧ ∀ w, 0 < w.im → (κ w).1.1 = zv (a + r * exp (I * w)) v) ∨ ∀ w, 0 < w.im → (κ w).1.1 = zv (r / exp (I * w)) v)
def Mod (F : UniversalCover₂ x → ℂ) : Prop := Hol F ∧ ∀ κ, Cusp κ → ∃ C : ℕ, ∀ w, 1 ≤ w.im → ‖F (κ w)‖ ≤ (Real.exp w.im * (2 + |w.re|)) ^ C
def Near (s₀ : R m) (y : UniversalCover₂ x) : Prop := ∀ a, aeval (zv a (vv y)) s₀ = 0 → ‖universalCoverComplexValue y‖ < ‖a‖
def At (D : MvPolynomial (Fin m) ℤ) (f : ℕ → MvPolynomial (Fin m) ℤ) (y : UniversalCover₂ x) (a : ℂ) : Prop :=
  HasSum (fun j => aeval (vv y) (f j) * universalCoverComplexValue y ^ j / aeval (vv y) D ^ (j + 1)) a
end

end MumfordTateTateForms.AH
