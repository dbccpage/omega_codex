import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity

section
variable {P ι : Type} {d : ℕ}
def pair (Q : P → ℝ) (s : ℝ) (f f' : P → ℂ) : ℝ := ∑' v, (f v * conj (f' v)).re * Q v ^ (-s)
def size (z : Fin d → ℂ) : ℝ := 1 + ∑ i, ‖z i‖
structure Terms (Q : P → ℝ) (b : P → ℂ) (t : ι → P → ℂ) (z : ι → Fin d → ℂ) (π : ι) (Occ : ℕ → ι → Prop) (T : Finset P) (C : ℕ) (E : ℕ → ℝ → ι → ℂ) : Prop where
  occ : ∀ᶠ j : ℕ in atTop, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ σ, E j s σ ≠ 0 → Occ (C * j) σ
  sum : ∀ N : ℕ, ∀ᶠ j : ℕ in atTop, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ F : Finset ι,
    ∑ σ ∈ F, ‖E j s σ‖ * Real.exp (-pair Q s b (t σ)) * size (z σ) ^ N ≤ Real.exp (C * j)
  main : ∀ᶠ j : ℕ in atTop, ∀ s ∈ Set.Ioc (1 : ℝ) (1 + Real.exp (-(C * j))), Real.exp (pair Q s b (t π) - C * j) ≤ ‖E j s π‖
  small : ∀ (I : List (Fin d)) (V : List P) (A : ℝ), (∀ v ∈ V, v ∉ T) → ∀ᶠ j : ℕ in atTop, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
    ‖∑' σ, (I.map (z σ)).prod * (V.map (t σ)).prod * E j s σ‖ ≤ (s - 1)⁻¹ ^ C * Real.exp (-(A * j))
structure RigidityConclusionData (Q : P → ℝ) (b : P → ℂ) (t : ι → P → ℂ) (z : ι → Fin d → ℂ) (π : ι) (Occ : P → ℕ → ι → Prop) (W : Set P) : Prop where
  one : ∀ v, 1 ≤ Q v
  summable : ∀ s > (1 : ℝ), Summable fun v => Q v ^ (-s)
  log : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v, Q v ^ (-s) ≤ C * Real.log (s - 1)⁻¹
  bdd : ∃ C : ℝ, ∀ v, ‖b v‖ ≤ C ∧ ∀ σ, ‖t σ v‖ ≤ C
  corr : ∃ δ > (0 : ℝ), ∃ᶠ s : ℝ in 𝓝[>] 1, δ * Real.log (s - 1)⁻¹ ≤ pair Q s b (t π)
  self : ∀ w ∈ W, Occ w 0 π
  two : ∀ w ∈ W, ∀ w' ∈ W, ∀ m m' σ, w ≠ w' → Occ w m σ → Occ w' m' σ → Occ w 0 σ
  convex : ∀ w ∈ W, ∀ w' ∈ W, ∃ C : ℝ, ∀ (m m' : ℕ) σ σ', σ ≠ σ' → Occ w m σ → Occ w' m' σ' → ∀ s ∈ Set.Ioc (1 : ℝ) 2,
    pair Q s (t σ) (t σ') ≤ C * (1 + m + m' + Real.log (size (z σ)) + Real.log (size (z σ')))
  terms : ∀ w ∈ W, ∃ T C E, Terms Q b t z π (Occ w) T C E
end
def St_end : Prop := ∀ (P ι : Type) (d : ℕ) (Q : P → ℝ) b t (z : ι → Fin d → ℂ) π Occ W, RigidityConclusionData Q b t z π Occ W → W.Finite

variable {r : ℕ}
abbrev WeightFunction₂ (r : ℕ) : Type := (Fin r → ℤ) → ℂ
def eOp (ε : ℤ) (i : ℕ) (s : WeightFunction₂ r) : WeightFunction₂ r := fun l =>
  if Antitone l then ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin r)), s (l + fun j => if j ∈ I then ε else 0) else 0
def Strip (l m : Fin r → ℤ) : Prop := l ≤ m ∧ ∀ i i', i < i' → m i' ≤ l i
def hUp (j : ℕ) (s : WeightFunction₂ r) : WeightFunction₂ r := fun l =>
  ∑ δ ∈ Finset.Nat.antidiagonalTuple r j, if Strip l (l + fun i => (δ i : ℤ)) then s (l + fun i => (δ i : ℤ)) else 0
def hDn (j : ℕ) (s : WeightFunction₂ r) : WeightFunction₂ r := fun l =>
  ∑ δ ∈ Finset.Nat.antidiagonalTuple r j, if Strip (l - fun i => (δ i : ℤ)) l then s (l - fun i => (δ i : ℤ)) else 0
def ePol (ε : ℤ) (L : List ℂ) (s : WeightFunction₂ r) : WeightFunction₂ r := L.foldr (fun x s => ∑ i ∈ Finset.range (r + 1), (-x) ^ i • eOp ε i s) s
def chain (c : ℕ → ℂ) : ℕ → ℕ → WeightFunction₂ r → WeightFunction₂ r
  | 0, e, s => if e = 0 then s else 0
  | i + 1, e, s => ∑ j ∈ Finset.range (e + 1), c i ^ j • hUp j (chain c i (e - j) s)
def Schur (a : List ℂ) (s : WeightFunction₂ r) : Prop := (∀ l, ¬Antitone l → s l = 0) ∧ ∀ i ≤ r, eOp 1 i s = (a : Multiset ℂ).esymm i • s
def first (ρ : ℝ) (s : WeightFunction₂ (r + 1)) : WeightFunction₂ r := fun l => s (Fin.snoc l 0) / (ρ : ℂ) ^ (∑ i, l i)
def second (ρ : ℝ) (s : WeightFunction₂ (r + 1)) : WeightFunction₂ r := fun l => s (Fin.cons 0 l) * (ρ : ℂ) ^ (∑ i, l i)

def St_wUnram : Prop := ∀ r ≥ 1, ∃ C : ℝ, ∀ (a : List ℂ) (c : ℕ → ℂ), a.length = r + 1 → (∀ z ∈ a, ‖z‖ = 1) → (∀ i, ‖c i‖ = 1) →
  ∃ d : ℕ → ℂ, d 0 = 1 ∧ d 1 = (∑ i ∈ Finset.range (r + 1), c i) * a.sum ∧ (∀ e, ‖d e‖ ≤ C ^ e) ∧
    ∀ ρ > (1 : ℝ), ∀ s : WeightFunction₂ (r + 1), Schur a s → ∀ e : ℕ, (ρ : ℂ) ^ e * chain c (r + 1) e (first ρ s) 0 = d e * s 0
def St_wNormal : Prop := ∀ r ≥ 1, ∀ ρ > (1 : ℝ), ∀ a : List ℂ, a.length = r + 1 → (∀ z ∈ a, ‖z‖ = 1) → ∀ s : WeightFunction₂ (r + 1), Schur a s →
  ePol 1 (a.map fun z => conj z / ρ) (second ρ s) = Pi.single 0 (s 0)
def St_wMain : Prop := ∀ r ≥ 1, ∀ ρ > (1 : ℝ), ∀ (a : List ℂ) (c : ℕ → ℂ), a.length = r + 1 → (∀ z ∈ a, ‖z‖ = 1) → (∀ i, ‖c i‖ = 1) →
  (Multiset.range (r + 1)).map (fun i => conj (c i)) ≠ (a : Multiset ℂ) → ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∃ j' ∈ Set.Icc j (j + r), ∃ P : Polynomial ℂ,
    (∀ s : WeightFunction₂ (r + 1), Schur a s → ∀ e : ℕ, (ρ : ℂ) ^ e *
      chain c (r + 1) e (hDn j' (ePol (-1) (a.map fun z => z / ρ) (ePol 1 (a.map fun z => conj z / ρ) (first ρ s)))) 0 = P.coeff e * s 0) ∧
    ∀ X : ℂ, ‖X - ((ρ : ℂ) ^ 2)⁻¹‖ ≤ Real.exp (-(C * j)) → Real.exp (-(C * j)) ≤ ‖P.eval X‖

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
