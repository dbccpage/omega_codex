import Mathlib

open Filter Topology MeasureTheory Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy

def Gen (h : ℕ) (a : Multiset ℂ) : Prop := ∀ (n : ℕ) (α : Fin n → ℂ), Finset.univ.val.map α = a →
  ∀ κ : Fin n → ℤ, κ ≠ 0 → ∑ i, κ i = 0 → (∀ i, |κ i| ≤ h) → ∏ i, α i ^ κ i ≠ 1

structure Based (n : ℕ) : Type 1 where
  A : Type
  [ring : CommRing A]
  O : Type
  b : Module.Basis O ℤ A
  one : O
  b_one : b one = 1
  du : O → O
  dualDual₃ : ∀ o, du (du o) = o
  bar : A →+* A
  bar_b : ∀ o, bar (b o) = b (du o)
  nonneg : ∀ o o' o'', 0 ≤ b.repr (b o * b o') o''
  adj : ∀ o o', b.repr (b o * b (du o')) one = if o = o' then 1 else 0
  rk : A →+* ℤ
  rk_pos : ∀ o, 0 < rk (b o) ∧ rk (b (du o)) = rk (b o)
  x : O
  rk_x : rk (b x) = n
  gen : ∀ o, ∃ a c : ℕ, b.repr (b x ^ a * b (du x) ^ c) o ≠ 0
  graded : ∀ a c : ℕ, b.repr (b x ^ a * b (du x) ^ c) one ≠ 0 → a = c
attribute [instance] Based.ring

structure Based.Map {n : ℕ} (D : Based n) (T : Type) [AddCommGroup T] where
  φ : D.A →+* AddMonoidAlgebra ℂ T
  wt : D.O → Multiset T
  φ_b : ∀ o, φ (D.b o) = ((wt o).map fun t => AddMonoidAlgebra.single t (1 : ℂ)).sum
  card : ∀ o, ((wt o).card : ℤ) = D.rk (D.b o)
  dual : ∀ o, wt (D.du o) = (wt o).map (-·)

def ev {T : Type} (χ : T → ℂ) (f : AddMonoidAlgebra ℂ T) : ℂ := f.coeff.sum fun t c => c * χ t
def mon {n : ℕ} (α : Fin n → ℂ) (κ : Fin n → ℤ) : ℂ := ∏ i, α i ^ κ i
def circlePoint₂ (t : UnitAddCircle) : ℂ := t.toCircle
abbrev LaurentPolynomialRing (n : ℕ) : Type := AddMonoidAlgebra ℂ (Fin n → ℤ)
def tX {n : ℕ} (i : Fin n) : LaurentPolynomialRing n := AddMonoidAlgebra.single (Pi.single i 1) 1
def torusVandermondeDet (n : ℕ) : LaurentPolynomialRing n := (Matrix.vandermonde (tX (n := n))).det
def permuteVariables {n : ℕ} (γ : Equiv.Perm (Fin n)) (f : LaurentPolynomialRing n) : LaurentPolynomialRing n := AddMonoidAlgebra.mapDomain (fun κ => κ ∘ γ.symm) f

namespace Based
variable {n : ℕ} (D : Based n)
abbrev Point := D.Map UnitAddCircle
variable {D}
def Map.tr (Q : D.Point) (r : D.A) : ℂ := ev circlePoint₂ (Q.φ r)
def Map.Generic (Ψ : D.Map (Fin n → ℤ)) : Prop := Ψ.wt D.x = Finset.univ.val.map fun i => Pi.single i 1
structure Points (𝒬 : Set D.Point) : Prop where
  nn : ∀ r, (∀ Q ∈ 𝒬, 0 ≤ (Q.tr r).re) → 0 ≤ D.b.repr r D.one
  om : ∀ (r r' : D.A) (c : ℝ), r ≠ 0 → c < 1 → (∀ Q ∈ 𝒬, ‖Q.tr r' - circlePoint₂ (Q.wt D.x).sum * Q.tr r‖ ≤ c) →
    ∃ o v w, (∀ Q ∈ 𝒬, Q.wt o = {(Q.wt D.x).sum}) ∧ D.b.repr r v ≠ 0 ∧ D.b.repr r' w ≠ 0 ∧ D.b.repr (D.b w * D.b (D.du v)) o ≠ 0
structure Weyl (𝒬 : Set D.Point) (Ψ : D.Map (Fin n → ℤ)) (Γ : Subgroup (Equiv.Perm (Fin n))) (H g : LaurentPolynomialRing n) : Prop where
  generic : Ψ.Generic
  inv : ∀ γ ∈ Γ, ∀ r, permuteVariables γ (Ψ.φ r) = Ψ.φ r
  char : ∃ (a : Fin n → ℤ) (o : (Fin n → ℤ) → D.O), D.b D.x * D.b (o a) = ∑ i, D.b (o (a + Pi.single i 1)) ∧
    ∀ a', (a' = a ∨ ∃ i, a' = a + Pi.single i 1) →
      torusVandermondeDet n * Ψ.φ (D.b (o a')) = ∑ γ : Γ, (Equiv.Perm.sign γ.1 : ℤ) • permuteVariables γ.1 (H * AddMonoidAlgebra.single a' 1)
  symm : ∀ p : MvPolynomial (Fin n) ℤ, p.IsSymmetric → ∃ r r', Ψ.φ r ≠ 0 ∧ Ψ.φ r' = MvPolynomial.aeval tX p * Ψ.φ r
  value : ∃ δ, Ψ.φ δ ≠ 0 ∧ ∀ Q : D.Point, Q.tr δ ≠ 0 → ∃ α : Fin n → UnitAddCircle, Q.wt D.x = Finset.univ.val.map α ∧
    ∀ r, Q.tr r = ev (mon fun i => circlePoint₂ (α i)) (Ψ.φ r)
  fac : torusVandermondeDet n = g * H
  int : ∀ r, (∀ Q ∈ 𝒬, 0 ≤ (Q.tr r).re) →
    ∫ t : Fin n → UnitAddCircle, ‖ev (mon fun i => circlePoint₂ (t i)) g‖ ^ 2 * (ev (mon fun i => circlePoint₂ (t i)) (Ψ.φ r)).re ≤ Nat.card Γ * (D.b.repr r D.one : ℝ)
end Based

def Lattice : Prop := ∀ n ≥ 2, ∀ (D : Based n) (𝒬 : Set D.Point), Based.Points 𝒬 → (∃ Ψ : D.Map (Fin n → ℤ), Ψ.Generic) →
  ∃ Ψ Γ H g, Based.Weyl 𝒬 Ψ Γ H g

def St_width : Prop := ∀ n (D : Based n) 𝒬 Ψ Γ H g, Based.Weyl (D := D) 𝒬 Ψ Γ H g → ∀ u κ, Ψ.wt u = {κ} → ∀ i j, κ i = κ j
def St_moment : Prop := ∀ n ≥ 1, ∀ (D : Based n) 𝒬 Ψ Γ H g, Based.Weyl (D := D) 𝒬 Ψ Γ H g →
  ∃ j : ℕ, 2 * ((n : ℝ) - 1 / 2) ^ (2 * j) ≤ D.b.repr ((D.b D.x * D.b (D.du D.x)) ^ j) D.one

def tens (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (z * ·)
def Bdd {P : Type} (φ : P → ℂ) : Prop := ∃ C, ∀ v, ‖φ v‖ ≤ C
structure IsMean {P : Type} (M : (P → ℂ) → ℂ) : Prop where
  one : M 1 = 1
  add : ∀ φ ψ, Bdd φ → Bdd ψ → M (φ + ψ) = M φ + M ψ
  smul : ∀ (c : ℂ) φ, Bdd φ → M (c • φ) = c * M φ
  star : ∀ φ, Bdd φ → M (fun v => conj (φ v)) = conj (M φ)
  pos : ∀ φ, Bdd φ → (∀ v, 0 ≤ (φ v).re) → 0 ≤ (M φ).re
structure Fam (n : ℕ) : Type 1 where
  P : Type
  M : (P → ℂ) → ℂ
  mean : IsMean M
  C : Set (P → Multiset ℂ)
  unit : ∀ z ∈ C, (∃ d > 0, ∀ v, (z v).card = d) ∧ ∀ v, ∀ y ∈ z v, ‖y‖ = 1
  one : (fun _ => {1}) ∈ C
  dual : ∀ z ∈ C, (fun v => (z v).map conj) ∈ C
  mul : ∀ z ∈ C, ∀ z' ∈ C, ∃ m : Multiset (P → Multiset ℂ), (∀ y ∈ m, y ∈ C) ∧ ∀ v, tens (z v) (z' v) = m.bind (· v)
  orth : ∀ z ∈ C, ∀ z' ∈ C, M (fun v => (z v).sum * conj (z' v).sum) = if z = z' then 1 else 0
  det : ∀ z ∈ C, ∀ z' ∈ C, (fun v => (z' v).map ((z v).prod * ·)) ∈ C
  c : P → Multiset ℂ
  mem : c ∈ C
  card : ∀ v, (c v).card = n
structure Fam.Inside {n : ℕ} (F : Fam n) (N : ℝ) (Ω : Set F.P) (ρ : F.P → Multiset ℂ) : Prop where
  full : ∀ φ, Bdd φ → (∀ v ∈ Ω, φ v = 0) → F.M φ = 0
  unit : (∃ d > 0, ∀ v, (ρ v).card = d) ∧ ∀ v, ∀ y ∈ ρ v, ‖y‖ = 1
  sub : ∀ v ∈ Ω, ρ v ⊆ F.c v
  norm : (F.M fun v => (ρ v).sum * conj (ρ v).sum).re ≤ N
  char : ∀ z ∈ F.C, ∀ z' ∈ F.C, ∀ j : ℤ, letI m := F.M fun v => (z v).sum * ((ρ v).prod ^ n / (F.c v).prod ^ (ρ v).card) ^ j * conj (z' v).sum
    m = 0 ∨ m = 1 ∧ ∃ u ∈ F.C, (∀ v, (u v).card = 1) ∧ ∀ v, tens (z v) (u v) = z' v

structure Limit {n : ℕ} (F : ℕ → Fam n) (𝒰 : Ultrafilter ℕ) (D : Based n) (𝒬 : Set D.Point) where
  z : D.O → ∀ i, (F i).P → Multiset ℂ
  deg : D.O → ℤ
  mem : ∀ o, ∀ᶠ i in (𝒰 : Filter ℕ), z o i ∈ (F i).C ∧ ∀ v, ((z o i v).card : ℤ) = D.rk (D.b o)
  inj : ∀ o o', deg o = deg o' → (∀ᶠ i in (𝒰 : Filter ℕ), z o i = z o' i) → o = o'
  one : ∀ᶠ i in (𝒰 : Filter ℕ), z D.one i = fun _ => {1}
  x : ∀ᶠ i in (𝒰 : Filter ℕ), z D.x i = (F i).c
  dual : ∀ o, ∀ᶠ i in (𝒰 : Filter ℕ), z (D.du o) i = fun v => (z o i v).map conj
  mul : ∀ o o', ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, tens (z o i v) (z o' i v) = (D.b.repr (D.b o * D.b o')).sum fun y k => k.toNat • z y i v
  occ : ∀ o (a e : ℕ), D.b.repr (D.b D.x ^ a * D.b (D.du D.x) ^ e) o ≠ 0 → deg o = a - e
  deg_mul : ∀ o o' y, D.b.repr (D.b o * D.b o') y ≠ 0 → deg y = deg o + deg o'
  deg_dual : ∀ o, deg (D.du o) = -deg o
  point : ∀ (v : ∀ i, (F i).P) (u : UnitAddCircle), ∃ Q ∈ 𝒬, ∀ o, ∃ (d : ℕ) (α : ℕ → Fin d → ℂ) (β : Fin d → UnitAddCircle),
    (∀ᶠ i in (𝒰 : Filter ℕ), Finset.univ.val.map (α i) = z o i (v i)) ∧ (∀ l, Tendsto (α · l) 𝒰 (𝓝 (circlePoint₂ (β l)))) ∧ Q.wt o = Finset.univ.val.map fun l => β l + deg o • u
def St_limit : Prop := ∀ n ≥ 1, ∀ (F : ℕ → Fam n) (𝒰 : Ultrafilter ℕ), ∃ (D : Based n) (𝒬 : Set D.Point), Based.Points 𝒬 ∧ Nonempty (Limit F 𝒰 D 𝒬)
def St_generic : Prop := ∀ n (F : ℕ → Fam n) (𝒰 : Ultrafilter ℕ) (D : Based n) 𝒬, Limit F 𝒰 D 𝒬 → (𝒰 : Filter ℕ) ≤ atTop → (∀ i, ∃ v, Gen i ((F i).c v)) →
  ∃ Ψ : D.Map (Fin n → ℤ), Ψ.Generic
def Good : Prop := ∀ n ≥ 2, ∀ (N : ℝ) (h' : ℕ), ∃ h, ∀ (F : Fam n) Ω ρ, F.Inside N Ω ρ → (∃ v, Gen h (F.c v)) → ∃ v ∈ Ω, Gen h' (F.c v) ∧ F.c v ⊆ ρ v
def St_good : Prop := Lattice → St_width → St_moment → St_limit → St_generic → Good

abbrev URep (G : Type) [Group G] [TopologicalSpace G] (d : ℕ) : Type := G →ₜ* unitaryGroup (Fin d) ℂ
def eig {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} (ρ : URep G d) (g : G) : Multiset ℂ := (ρ g).val.charpoly.roots
def CompactGroupFewEigenvalues : Prop := ∀ n, ∃ h₀, ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] d (ρ : URep G d) (y : G) (a : Multiset ℂ),
  (∀ g, (eig ρ g).toFinset.card ≤ n) → a.card = n → Gen h₀ a → (eig ρ y).toFinset = a.toFinset → ∃ σ : URep G n, eig σ y = a ∧ ∀ g, eig σ g ⊆ eig ρ g
def St_simple : Prop := ∀ n, ∀ ε > (0 : ℝ), ∃ h₀, ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (σ : URep G n) (y : G), Gen h₀ (eig σ y) → μ.real {g | ¬(eig σ g).Nodup} ≤ ε

def St_coef : Prop := ∀ (a b : Multiset ℂ) (g : ℕ → ℂ), a ≠ b → a.card = b.card → (∀ z ∈ a + b, ‖z‖ = 1) →
  PowerSeries.mk g * (b.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = (a.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod →
  ∃ c > (0 : ℝ), ∀ j₀, ∃ j, j₀ ≤ j ∧ j < j₀ + b.card ∧ c ^ (j + 1) ≤ ‖g j‖
def St_large : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  ∀ (K : ℕ) (b : E) (σ : Fin K → E) (A D e : ℝ), 0 < K → 0 ≤ A → (∀ i, A ≤ B b (σ i)) → (∀ i j, B (σ i) (σ j) ≤ e + if i = j then D else 0) →
  K * A ^ 2 ≤ B b b * (D + K * e)

end UnramifiedPlaces.PotentialAutomorphy
