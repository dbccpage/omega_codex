import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG (Low)
variable {V P S : Type} [CommRing S]
def hd {τ R : Type} [CommRing R] (α : τ →₀ ℕ) (g : MvPolynomial τ R) : MvPolynomial τ R :=
  (aeval (fun i => (C (X i) + X i : MvPolynomial τ (MvPolynomial τ R))) g).coeff α
def Van (w : V → S) (i : ℕ) (g : MvPolynomial V ℤ) : Prop := ∀ α : V →₀ ℕ, α.degree < i → aeval w (hd α g) = 0
def Szd (θ : S) (s : ℕ) (x : MvPolynomial P S) : Prop := ∃ F : MvPolynomial (Option P) ℤ, Low s F ∧ x = aeval (·.elim (C θ) X) F
def JetProperty : Prop := (∀ (V K S : Type) [CommRing K] [CommRing S] [Algebra K S] (w : V → S) (i : ℕ) (g : MvPolynomial V ℤ),
    map (Int.castRingHom K) g ∈ RingHom.ker (aeval (R := K) w).toRingHom ^ i → Van w i g) ∧
  ∀ (V A : Type) [Fintype V] [DecidableEq V] [CommRing A] (𝔪 : Ideal A) (x y : V → A) (i : ℕ) (g : MvPolynomial V ℤ), (∀ u, x u - y u ∈ 𝔪) →
    aeval x g - ∑ α : V → Fin i, (if ∑ u, (α u : ℕ) < i then aeval y (hd (Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ)) g) * ∏ u, (x u - y u) ^ (α u : ℕ) else 0) ∈ 𝔪 ^ i
def LowPolynomialComposition : Prop := ∀ (V I : Type) [Fintype V] [Fintype I], (∀ F : MvPolynomial I ℤ, ∃ C : ℕ, ∀ (s : ℕ) (x : I → MvPolynomial V ℤ), 0 < s → (∀ i, Low s (x i)) →
    Low (C * s) (aeval x F)) ∧ ∀ x : I → MvPolynomial V ℤ, ∃ C : ℕ, ∀ (s : ℕ) (F : MvPolynomial I ℤ), 0 < s → Low s F → Low (C * s) (aeval x F)
def PolynomialPresentation : Prop := ∀ (V P T : Type) [Fintype V] [DecidableEq V] [Fintype P] [Fintype T] (d B : ℕ) (f : Polynomial ℤ)
  (W : Fin ((Fintype.card P + 2) * (B + 1) + 3) ↪ V), ∃ (c : ℕ) (o : V), o ∈ Set.range W ∧ ∀ᶠ κ : ℕ in Filter.atTop,
  ∀ (K : Type) [Field K] (θ N : K) (a : V → MvPolynomial P K) (ε : T → MvPolynomial P K), N ≠ 0 → f.aeval θ = 0 → f.derivative.aeval θ ≠ 0 →
    Szd (P := P) θ (κ ^ B) (C N) → (∀ i, Szd θ (κ ^ B) (ε i)) → (∀ u ∉ Set.range W, Szd θ (κ ^ B) (N • a u)) →
    ∃ w : V → MvPolynomial P K, (∀ u ∉ Set.range W, w u = a u) ∧ w o = 0 ∧ (∀ u, Szd θ (c * κ ^ B) ((N * f.derivative.aeval θ) • w u)) ∧
      (∀ i, Szd θ (c * κ ^ B) ((N * f.derivative.aeval θ) • ε i)) ∧ Szd (P := P) θ (c * κ ^ B) (C (N * f.derivative.aeval θ)) ∧
      ∀ g : MvPolynomial V ℤ, (∀ i, g.degreeOf (W i) = 0) →
        (∀ α : V →₀ ℕ, α.degree < d → ∃ x : T → MvPolynomial P K, (∀ i, Szd θ (κ ^ B) (x i)) ∧ N • aeval a (hd α g) = ∑ i, ε i ^ (2 * d) * x i) →
        ∃ r : T → MvPolynomial V ℤ, (∀ i, Low (κ ^ 4) (r i) ∧ Van (Function.update w o (ε i)) d (r i)) ∧ Van w d (g - ∑ i, r i)

end MumfordTateTateForms.LU
