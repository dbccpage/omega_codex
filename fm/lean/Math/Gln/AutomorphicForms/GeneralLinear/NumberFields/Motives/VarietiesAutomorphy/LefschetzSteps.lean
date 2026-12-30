import Gln.GaussianModel.Varieties.Main

open Filter MvPolynomial CategoryTheory RamanujanBound RamanujanBound.Variety GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Weil GaussianVarieties.Weil.Super

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
variable {A : Type} [CommRing A] {X : Variety A} {P : Factor} {m : ℕ}

variable (P) in
structure Stable (B : Matrix P.Var P.Var A) : Prop where
  sq : B * B = 1
  mem : ∀ f ∈ P.eqs, Count.subst B (MvPolynomial.map (Int.castRingHom A) f) ∈ Ideal.span (MvPolynomial.map (Int.castRingHom A) '' P.eqs)

structure IsLin {ι : Type} [Fintype ι] [DecidableEq ι] (e : Embedded X ⟨fun _ : ι => P, fun _ => true⟩) (B : Matrix P.Var P.Var A) (β : Map X X) : Prop where
  linear : β.Linear
  deg (g) : β.deg g = g
  val (k a) : β.ring ((e.system k).val a) = ∑ b, B a b • (e.system k).val b

def equationB (e : Embedded X (P.power m)) (q : ℕ) (B : Matrix P.Var P.Var ℤ) (s : Fin m × P.Var × P.Var) : (X.prod X).A :=
  (∑ b, B s.2.1 b • (X.fst X).ring ((e.system s.1).val b) ^ q) * (X.snd X).ring ((e.system s.1).val s.2.2) -
    (∑ b, B s.2.2 b • (X.fst X).ring ((e.system s.1).val b) ^ q) * (X.snd X).ring ((e.system s.1).val s.2.1)

def graphB (e : Embedded X (P.power m)) (q : ℕ) (B : Matrix P.Var P.Var ℤ) : Ideal (X.prod X).A := .span (.range (equationB e q B))

def twistedB (E : Type) [Field E] (P : Factor) (q : ℕ) (B : Matrix P.Var P.Var ℤ) (σ : Equiv.Perm (Fin m)) : Set (Fin m → P.points E) :=
  {x | ∀ i, ∃ c, ∀ a, ∑ b, (B a b : E) * (x (σ i)).1.rep b ^ q = c * (x i).1.rep a}

abbrev ZModAlgebraicClosure (p : Nat.Primes) := AlgebraicClosure (ZMod p.1)

def cardFixedPointsTwistedFrobenius (P : Factor) (p : Nat.Primes) (B : Matrix P.Var P.Var ℤ) (j : ℕ) : ℕ :=
  {x : P.points (ZModAlgebraicClosure p) | ∃ c, ∀ a, ∑ b, (B a b : ZModAlgebraicClosure p) * x.1.rep b ^ p.1 ^ j = c * x.1.rep a}.ncard

def St_lin : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι] (X : Variety A) (P : Factor) (e : Embedded X ⟨fun _ : ι => P, fun _ => true⟩),
  (∀ B, Stable P B → ∃ β, IsLin e B β) ∧ (∀ B β β', IsLin e B β → IsLin e B β' → β = β') ∧ IsLin e 1 (.id X) ∧
    ∀ B B' β β', IsLin e B β → IsLin e B' β' → IsLin e (B * B') (β.comp β')

open Setting Ground
variable [Ground]

abbrev Coh (P : Factor) := (super germs).H (obj P)
abbrev dg (P : Factor) (j : ℕ) : Submodule ℂ (Coh P) := acts.theorem1.deg P j
abbrev ac (P : Factor) (z : Z) : Module.End ℂ (Coh P) := (acts.act (W := obj P) z).toLinearMap
abbrev pl (f : obj P ⟶ obj P) : Module.End ℂ (Coh P) := (H.pull f).toLinearMap

def Meets (x : PrimePlace L) (M : Matrix P.Var P.Var Qbar) (B : Matrix P.Var P.Var ℤ) : Prop := Stable P (B.map (Int.cast : ℤ → ZMod x.1.1)) ∧
  ∃ O : Subring Qbar, ActsAt x.2 O ∧ ∀ a b, ∃ c ∈ O, M a b = B a b + (x.1.1 : ℕ) * c

def St_approx : Prop := ∀ (P : Factor) M (f : obj P ⟶ obj P), Stable P M → IsLin (obj P).e M f.map → ∀ m > 0, ∀ (c : Equiv.Perm (Fin m) → ℝ) (W : ℕ),
  (∀ w : Fin m → Σ j, Fin (Module.finrank ℂ (acts.theorem1.deg P j)), W ≤ ∑ k, (w k).1 → Young.Kills Sigma.fst c w) → ∀ ε > (0 : ℝ),
    ∀ᶠ q : (PrimePlace L × Z) × ℕ in Ground.frobenius ×ˢ 𝓟 (.Ioi 0), ∀ B, Meets q.1.1 M B →
      ‖∑ σ, c σ • (Young.cyc (fun n => (cardFixedPointsTwistedFrobenius P q.1.1.1 (B ^ n) (q.2 * n) : ℂ)) σ - Young.cyc (fun n => H.str ((pl f * ac P (q.1.2 ^ q.2)) ^ n)) σ)‖ ≤
        ε * ∑ v ∈ Finset.range W, √(modulus (q.1.2 ^ q.2)) ^ v

def St_move : Prop := ∀ (P : Factor) M (f : obj P ⟶ obj P), IsLin (obj P).e M f.map → (∀ j, ∀ y ∈ dg P j, pl f y ∈ dg P j) ∧
  ∀ z (f' : obj P ⟶ obj P), IsLin (obj P).e (M.map (gal z)) f'.map → ac P z * pl f = pl f' * ac P z

def Lefschetz : Prop := ∀ P : Factor, ∃ Φ : Matrix P.Var P.Var Qbar → Module.End ℂ (Coh P), Φ 1 = 1 ∧ ∀ M, Stable P M →
  (∀ M', Stable P M' → Stable P (M * M') → Φ (M * M') = Φ M' * Φ M) ∧ (∀ j, ∀ y ∈ dg P j, Φ M y ∈ dg P j) ∧ (∀ z, ac P z * Φ M = Φ (M.map (gal z)) * ac P z) ∧
    ∀ᶠ x in Ground.frobenius, M.map (gal x.2) = M → ∀ B, Meets x.1 M B → ∀ j > 0, (cardFixedPointsTwistedFrobenius P x.1.1 B j : ℂ) = H.str (Φ M * ac P (x.2 ^ j))

def LefschetzFormulaFromSteps : Prop := St_lin → St_approx → St_move → Lefschetz

end GeneralLinearForms.Link.VarietiesAutomorphy
