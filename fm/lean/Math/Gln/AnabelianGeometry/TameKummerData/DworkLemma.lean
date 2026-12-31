import Mathlib

namespace TameKummerData

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

abbrev PadicBivariateSeries := MvPowerSeries (Fin 2) ℚ_[p]

def Integ (F : PadicBivariateSeries p) : Prop := ∀ k, ‖coeff k F‖ ≤ 1

noncomputable def B4e (i : Fin 2) : PadicBivariateSeries p := X i

noncomputable def B4T (i : Fin 2) : PadicBivariateSeries p := 1 + X i

noncomputable def InvProdSubOne : PadicBivariateSeries p := (B4T p 0 * B4T p 1)⁻¹ - 1

def NN (F : PadicBivariateSeries p) : Prop := ∃ r : PadicBivariateSeries p, Integ p r ∧ F = 1 + B4e p 0 * B4e p 1 * InvProdSubOne p * r

def IsOneModDegreeTwo (F : PadicBivariateSeries p) : Prop := ∀ k : Fin 2 →₀ ℕ, k 0 + k 1 < 2 → coeff k (F - 1) = 0

noncomputable def PadicBinomialCoeff (c : ℤ_[p]) (n : ℕ) : ℚ_[p] :=
  (∏ j ∈ Finset.range n, ((c : ℚ_[p]) - j)) / (n.factorial : ℚ_[p])

noncomputable def BinomialPowSubOne (c : ℤ_[p]) (i : Fin 2) : PadicBivariateSeries p :=
  fun k => if k = Finsupp.single i (k i) ∧ 1 ≤ k i then PadicBinomialCoeff p c (k i) else 0

noncomputable def B4subst (u v F : PadicBivariateSeries p) : PadicBivariateSeries p :=
  fun k => ∑ n ∈ Finset.Iic k, coeff n F * coeff k (u ^ (n 0) * v ^ (n 1))

noncomputable def sig (c : ℤ_[p]) (F : PadicBivariateSeries p) : PadicBivariateSeries p := B4subst p (BinomialPowSubOne p c 0) (BinomialPowSubOne p c 1) F

noncomputable def phi (F : PadicBivariateSeries p) : PadicBivariateSeries p := sig p (p : ℤ_[p]) F

noncomputable def PadicBivariateLog (F : PadicBivariateSeries p) : PadicBivariateSeries p :=
  fun k => ∑ n ∈ Finset.range (k 0 + k 1 + 1),
    if n = 0 then 0 else (-1) ^ (n + 1) / (n : ℚ_[p]) * coeff k ((F - 1) ^ n)

noncomputable def LL (F : PadicBivariateSeries p) : PadicBivariateSeries p :=
  C (p : ℚ_[p])⁻¹ * PadicBivariateLog p (F ^ p * (phi p F)⁻¹)

def Block4b1 : Prop :=
  (∀ F : PadicBivariateSeries p, Integ p F → constantCoeff F = 1 → Integ p (LL p F)) ∧
  (∀ F G : PadicBivariateSeries p, IsOneModDegreeTwo p F → IsOneModDegreeTwo p G → LL p F = LL p G → F = G)

def Block4b2 : Prop := ∀ F : PadicBivariateSeries p, IsOneModDegreeTwo p F → Integ p (LL p F) → Integ p F

def InJ (m : ℕ) (S : PadicBivariateSeries p) : Prop :=
  ∃ a b : PadicBivariateSeries p, Integ p a ∧ Integ p b ∧
    S = a * (B4T p 0 ^ (p ^ m) - 1) + b * (B4T p 1 ^ (p ^ m) - 1)

def OrbitSumsVanish (c : ℤ_[p]) (g : PadicBivariateSeries p) : Prop :=
  ∀ m : ℕ, InJ p m (∑ i ∈ Finset.range (p ^ m), (sig p c)^[i] (LL p g))

def Block4c : Prop :=
  ∀ (c : ℤ_[p]) (g : PadicBivariateSeries p), ‖c - 1‖ < 1 → (∀ n : ℕ, 0 < n → c ^ n ≠ 1) →
    NN p g → OrbitSumsVanish p c g → ∃! f : PadicBivariateSeries p, NN p f ∧ sig p c f = g * f

def SenHyp {G : Type} [Group G] (chi : G →* ℤ_[p]ˣ) (I : Subgroup G) (mu : G → PadicBivariateSeries p) : Prop :=
  (∃ γ : G, ‖((chi γ : ℤ_[p]) : ℚ_[p]) - 1‖ < 1 ∧ ∀ n : ℕ, 0 < n → (chi γ) ^ n ≠ 1) ∧
  (∀ s t : G, s * t * s⁻¹ * t⁻¹ ∈ I) ∧
  (∃ n : ℕ, 0 < n ∧ ∀ s : G, ∃ t ∈ I, chi t = chi s ^ n) ∧
  (∀ s, NN p (mu s)) ∧
  (∀ s t, mu (s * t) = mu s * sig p (chi s : ℤ_[p]) (mu t)) ∧
  (∀ m : ℕ, ∃ S : Finset (PadicBivariateSeries p), ∀ s ∈ I,
    ‖((chi s : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) → ∃ t ∈ S, InJ p m (mu s - t))

def Block4Sen : Prop :=
  ∀ (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ) (I : Subgroup G) (mu : G → PadicBivariateSeries p),
    SenHyp p chi I mu → ∃ f : PadicBivariateSeries p, NN p f ∧ ∀ s, sig p (chi s : ℤ_[p]) f = mu s * f

def Block4 : Prop := p ≠ 2 → Block4b1 p ∧ Block4b2 p ∧ Block4c p ∧ Block4Sen p

noncomputable def OneAddTripleProd : PadicBivariateSeries p := 1 + B4e p 0 * B4e p 1 * InvProdSubOne p

def Block4Witness : Prop :=
  Integ p (OneAddTripleProd p) ∧ IsOneModDegreeTwo p (OneAddTripleProd p) ∧ OneAddTripleProd p ≠ 1 ∧
  ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) = 1 + p ∧
    (let g : PadicBivariateSeries p := sig p (u : ℤ_[p]) (OneAddTripleProd p) * (OneAddTripleProd p)⁻¹
     ‖(u : ℤ_[p]) - 1‖ < 1 ∧ (∀ n : ℕ, 0 < n → (u : ℤ_[p]) ^ n ≠ 1) ∧
     NN p g ∧ g ≠ 1 ∧ OrbitSumsVanish p (u : ℤ_[p]) g) ∧
    SenHyp p (zpowersHom ℤ_[p]ˣ u) ⊤
      (fun s => sig p ((zpowersHom ℤ_[p]ˣ u s : ℤ_[p]ˣ) : ℤ_[p]) (OneAddTripleProd p) * (OneAddTripleProd p)⁻¹)

end TameKummerData
