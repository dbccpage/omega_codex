import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Newforms2

section
variable {A : Type} [CommRing A] {n m : ℕ}
def torus (t : Fin n → Aˣ) : GL (Fin n) A :=
  ⟨diagonal fun i => t i, diagonal fun i => ↑(t i)⁻¹, by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
def column (l : ℕ) (x : Fin l → A) : GL (Fin n) A := uni (i := l) fun p => if p.1.2.val = l then x ⟨p.1.1, p.2.1⟩ else 0
def inverseTranspose (g : GL (Fin n) A) : GL (Fin n) A :=
  ⟨g.invᵀ, g.valᵀ, by rw [← transpose_mul, g.val_inv, transpose_one], by rw [← transpose_mul, g.inv_val, transpose_one]⟩
def longest (n : ℕ) : GL (Fin n) A := ⟨(1 : Matrix _ _ A).submatrix Fin.revPerm (Equiv.refl _), (1 : Matrix _ _ A).submatrix (Equiv.refl _) Fin.revPerm,
  by rw [submatrix_mul_equiv]; simp, by rw [submatrix_mul_equiv]; simp⟩
def pad (n : ℕ) (g : Matrix (Fin m) (Fin m) A) : Matrix (Fin n) (Fin n) A :=
  of fun a b => if h : a.val < m ∧ b.val < m then g ⟨a, h.1⟩ ⟨b, h.2⟩ else if a = b then 1 else 0
def corner (g : GL (Fin (n - 1)) A) : GL (Fin n) A := if h : IsUnit (pad n g.val) then h.unit else 1
def twoRho (l : Fin n → ℤ) : ℤ := ∑ i, ((n : ℤ) - 1 - 2 * i.val) * l i
def complete (β : Multiset ℂ) (t : ℤ) : ℂ := if 0 ≤ t then (symmetric t.toNat β).sum else 0
def schur (β : Multiset ℂ) (l : Fin n → ℤ) : ℂ := if Antitone l then (Matrix.of fun i j : Fin n => complete β (l i - i.val + j.val)).det else 0
def monomials (m j : ℕ) : Finset (Fin m → ℕ) := (Fintype.piFinset fun _ => Finset.range (j + 1)).filter fun γ => ∑ i, γ i ≤ j
end

variable {K : Type} [Field K] [NumberField K] {n : ℕ}
attribute [local instance] borelLocal
local instance borelAdeles : MeasurableSpace (Ad K) := borel _

variable (K) in
def domain : Set (Ad K) :=
  {x | InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 ∈ ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) ∧ ∀ v : Pl K, ‖x.2 v‖ ≤ 1}
variable (K) in
def haar : Measure (Ad K) := Classical.epsilon fun μ : Measure (Ad K) => μ.IsAddHaarMeasure ∧ μ (domain K) = 1
def alongColumn (c : K) (p : ℕ) (φ : G K n → ℂ) (g : G K n) : ℂ := ∫ x in Set.univ.pi fun _ : Fin p => domain K,
  φ (column p x * g) * conj (standardAdelicAdditiveCharacter (algebraMap K (Ad K) c * ∑ a : Fin p, if a.val + 1 = p then x a else 0)) ∂Measure.pi fun _ => haar K
def alongColumns (c : K) (φ : G K n → ℂ) : ℕ → G K n → ℂ
  | 0 => φ
  | j + 1 => alongColumn c (n - 1 - j) (alongColumns c φ j)
def whittaker (c : K) (φ : G K n → ℂ) : G K n → ℂ := alongColumns c φ (n - 1)

def infinitePart : G K n →* G K n := emb
  { toFun := fun x => (x.1, 0), map_zero' := rfl, map_add' := fun _ _ => Prod.ext rfl (add_zero _).symm, map_mul' := fun _ _ => Prod.ext rfl (mul_zero _).symm }
def TrivialAt (v : Pl K) (y : G K n) : Prop := ∀ a b, ((y.val - 1) a b).2 v = 0
def order (v : Pl K) (x : (Ad K)ˣ) : ℤ := -WithZero.log (Valued.v (x.val.2 v))
def InverseDifferent (D : (Ad K)ˣ) : Prop := D.val.1 = 1 ∧ ∀ v : Pl K, ‖D.val.2 v‖ = radius v
def shifted (D : (Ad K)ˣ) (t : Fin n → (Ad K)ˣ) : G K n := torus fun i => D ^ (n - 1 - i.val) * t i

section
variable (v : Pl K) (ϖ : (v.adicCompletion K)ˣ)
def translate (x : GeneralLinearAtPlace v n) (φ : G K n → ℂ) : G K n → ℂ := fun g => φ (g * finitePlaceEmbedding v x)
def raise (i : ℕ) (φ : G K n → ℂ) (g : G K n) : ℂ :=
  ((√(q v) ^ (i + i * (n - 1 - i)) : ℝ) : ℂ)⁻¹ * hecke v (blockScalarDiagonal i ϖ)⁻¹ (fun h : G K (n - 1) => φ (g * corner h)) 1
def raising (γ : Fin (n - 1) → ℕ) (φ : G K n → ℂ) : G K n → ℂ := (List.finRange (n - 1)).foldr (fun i ψ => (raise v ϖ (i.val + 1))^[γ i] ψ) φ
def heckeAtLevel (i : ℕ) (φ : G K n → ℂ) (g : G K n) : ℂ := ∑ᶠ c : Fin (n - 1) → 𝓞 K ⧸ v.asIdeal,
  ∑ᶠ h ∈ MulAction.orbit (KO v (n - 1)) ((blockScalarDiagonal i ϖ : GeneralLinearAtPlace v (n - 1)) : _ ⧸ KO v (n - 1)),
    φ (g * finitePlaceEmbedding v (column (n - 1) (fun a => algebraMap (𝓞 K) _ (c a).out) * corner h.out))
end

variable (π : CuspidalRep K)
def last : Fin π.n := ⟨π.n - 1, Nat.sub_one_lt_of_lt π.pos⟩
def StableAt (v : Pl K) (U : Submodule ℂ (G K π.n → ℂ)) : Prop := ∀ φ ∈ U, (φ = 0 ∨ φ ∈ π.forms) ∧ ∀ x, translate v x φ ∈ U
def Equation (v : Pl K) (β : Multiset ℂ) (a : ℤ) (w : ℂ) : Prop := (∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ^ 2 < q v) ∧ ‖w‖ = 1 ∧
  ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure], ∃ c > (0 : ℝ), ∀ φ ∈ π.forms, ∀ᶠ r : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g,
    w * ((q v ^ a * radius v ^ π.n : ℝ) : ℂ) ^ (-s) * eulerFactorPolynomial β (qs v s) *
      ∫ x, integrand (fun x => if ‖-x‖ ≤ r then psiAt v (of (-x)).trace else 0) (fun h => φ (g * finitePlaceEmbedding v h)) s x ∂onMatrices μ π.n =
    c * conj (eulerFactorPolynomial β (qs v (1 - conj s))) * φ g

structure AtPlace (v : Pl K) : Prop where
  component : ∀ φ ∈ π.forms, ∃ c : π.Component v, LinearMap.range c.i ≤ translates (finitePlaceEmbedding v) φ
  equation (β a w) : Equation π v β a w ↔ β = π.roots v ∧ a = π.conductor v ∧ w = π.rootNumber v
  least (U) : StableAt π v U → U ≠ ⊥ → ∀ l, (∃ φ ∈ U, φ ≠ 0 ∧ HasLevel v l φ) ↔ π.conductor v ≤ l
  bound (l) : ∀ φ ∈ π.vectors, IsEigen φ → HasLevel v l φ → π.conductor v ≤ l
  old (U ϖ j) : StableAt π v U → Unif v ϖ → Set.BijOn (fun φ : monomials (π.n - 1) j → G K π.n → ℂ => ∑ γ : monomials (π.n - 1) j, raising v ϖ γ (φ γ))
    {φ | ∀ γ, φ γ ∈ U ∧ HasLevel v (π.conductor v) (φ γ)} {φ | φ ∈ U ∧ HasLevel v (π.conductor v + j) φ}
  irreducible : ∀ φ ∈ π.forms, HasLevel v (π.conductor v) φ → ∀ ψ ∈ translates (finitePlaceEmbedding v) φ, ψ ≠ 0 → φ ∈ translates (finitePlaceEmbedding v) ψ
  whittaker (ϖ) (c : K) : ∀ φ ∈ π.forms, HasLevel v (π.conductor v) φ → Unif v ϖ → ‖algebraMap K (v.adicCompletion K) c‖ = radius v →
    (∃ y, TrivialAt v y ∧ whittaker c φ y ≠ 0) ∧ ∀ y (l : Fin π.n → ℤ), TrivialAt v y → l (last π) = 0 →
      whittaker c φ (y * finitePlaceEmbedding v (torus fun i => ϖ ^ l i)) = schur (π.roots v) l / (√(q v) : ℂ) ^ twoRho l * whittaker c φ y
  hecke : ∀ φ ∈ π.forms, HasLevel v (π.conductor v) φ → (π.conductor v = 0 → Sat v φ (π.roots v)) ∧ (0 < π.conductor v → (π.roots v).card < π.n ∧
    ∀ ϖ, Unif v ϖ → ∀ i < π.n, heckeAtLevel v ϖ i φ = ((q v : ℂ) ^ (π.n - 1 - i) * (√(q v) : ℂ) ^ (i * (π.n - i)) * (π.roots v).esymm i) • φ)
  gauss (ϖ δ : (v.adicCompletion K)ˣ) (B : Finset (KO v π.n)) : ∀ φ ∈ π.forms, HasLevel v (π.conductor v) φ → Unif v ϖ → ‖δ.val‖ = radius v →
    (∀ κ : KO v π.n, ∃! b, b ∈ B ∧ ∀ i, ‖κ.1.val i (last π) - b.1.val i (last π)‖ ≤ ‖ϖ.val ^ π.conductor v‖) →
    ∑ b ∈ B, psiAt v (-δ.val * b.1.val (last π) (last π) / ϖ.val ^ π.conductor v) • translate v (b.1 * torus fun i => if i = last π then δ / ϖ ^ π.conductor v else δ) φ =
      (conj (π.rootNumber v) * (√(q v) : ℂ) ^ (π.conductor v * π.n)) • φ
  iwahori (α : List ℂ) (d : ℕ) : ∀ φ ∈ π.vectors, IsEigen φ → (∀ k ∈ KO v π.n, (∀ a b, b < a → Valued.v (k.val a b) < 1) → ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) →
    α.length = π.n → 0 ∉ α → (∀ i, 0 < i → i ≤ π.n → IsUOperatorEigenfunction v i φ ((√(q v) ^ (i * (π.n - i)) : ℝ) * (α.take i).prod)) → radius v = q v ^ d →
    π.conductor v + (π.roots v).card = π.n ∧ ∃ r > (0 : ℝ), π.rootNumber v = r * α.prod ^ d * (α.map (-·)).prod / ((π.roots v).map (-·)).prod
  eigenvalueOfU (c : ℂ) : IsTotallyReal K → π.n = 2 → ∀ φ ∈ π.vectors, IsEigen φ →
    (∀ t : (v.adicCompletion K)ˣ, Valued.v t.val = 1 → ∀ g, φ (g * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = φ g) → IsUOperatorEigenfunction v 1 φ (√(q v) * c) → c = 0 ∨ c ∈ π.roots v

def Above (j : Pl K →₀ ℕ) (φ : G K π.n → ℂ) : Prop := ∀ v, HasLevel v (π.conductor v + j v) φ
def count (j : Pl K →₀ ℕ) : ℕ := j.prod fun _ x => (π.n - 1 + x).choose (π.n - 1)
def finiteTranslates (φ : G K n → ℂ) : Submodule ℂ (G K n → ℂ) := translates (fun y : (infinitePart : G K n →* G K n).ker => y.val) φ

structure Global : Prop where
  space : ∃ U : Submodule ℂ (G K π.n → ℂ), (∀ v, StableAt π v U) ∧ ∀ φ, φ ∈ U ↔ φ = 0 ∨ φ ∈ π.forms
  least (U) : (∀ v, StableAt π v U) → U ≠ ⊥ → ∀ 𝔫 : Pl K →₀ ℕ, (∃ φ ∈ U, φ ≠ 0 ∧ ∀ v, HasLevel v (𝔫 v) φ) ↔ ∀ v, π.conductor v ≤ 𝔫 v
  old (j) : ∃ ν : Fin (count π j) → G K π.n →₀ ℂ, (∀ i, ∀ y ∈ (ν i).support, infinitePart y = 1 ∧ ∀ v, j v = 0 → TrivialAt v y) ∧ ∀ U, (∀ v, StableAt π v U) →
    Set.BijOn (fun φ : Fin (count π j) → G K π.n → ℂ => ∑ i, fun g => (ν i).sum fun y c => c * φ i (g * y))
      {φ | ∀ i, φ i ∈ U ∧ Above π 0 (φ i)} {φ | φ ∈ U ∧ Above π j φ}
  dimension : ∀ φ ∈ π.forms, Above π 0 φ → (∀ ψ ∈ finiteTranslates φ, ψ ≠ 0 → φ ∈ finiteTranslates ψ) ∧
    ∀ j, Set.finrank ℂ {ψ | ψ ∈ finiteTranslates φ ∧ Above π j ψ} = count π j
  whittaker (D) : ∀ φ ∈ π.forms, Above π 0 φ → InverseDifferent D → (∃ g, whittaker 1 φ (infinitePart g * shifted D 1) ≠ 0) ∧
    ∀ g (t : Fin π.n → (Ad K)ˣ), t (last π) = 1 → (∀ i, (t i).val.1 = 1) → whittaker 1 φ (infinitePart g * shifted D t) =
      (∏ᶠ v, schur (π.roots v) (fun i => order v (t i)) / (√(q v) : ℂ) ^ twoRho fun i => order v (t i)) * whittaker 1 φ (infinitePart g * shifted D 1)
  fricke (D N : (Ad K)ˣ) (φ φ' : G K π.n → ℂ) : φ ∈ π.forms → Above π 0 φ → InverseDifferent D → N.val.1 = 1 → (∀ v, order v N = π.conductor v) →
    (∀ g, φ' g = φ (inverseTranspose g * blockScalarDiagonal (π.n - 1) N)) →
    (∃ h h', letI π' : CuspidalRep K := ⟨π.n, π.pos, generated φ', h, h'⟩
      φ' ∈ π'.forms ∧ Above π' 0 φ' ∧ π'.conductor = π.conductor ∧ ∀ᶠ v in cofinite, π'.roots v = (π.roots v).map (·⁻¹)) ∧
    ∀ g, Newforms2.whittaker (-1) φ' (infinitePart g * shifted D 1) =
      (∏ᶠ v, π.rootNumber v) ^ (π.n - 1) * Newforms2.whittaker 1 φ (infinitePart (longest π.n * inverseTranspose g) * shifted D 1)

structure Free : Prop where
  adeles (K : Type) [Field K] [NumberField K] : (haar K).IsAddHaarMeasure ∧ haar K (domain K) = 1 ∧ MeasurableSet (domain K) ∧
    (∀ x : Ad K, ∃! ξ : K, algebraMap K (Ad K) ξ + x ∈ domain K) ∧ ∃ D : (Ad K)ˣ, InverseDifferent D
  invariants (K : Type) [Field K] [NumberField K] (π : CuspidalRep K) : π.Invariants
  place (K : Type) [Field K] [NumberField K] (π : CuspidalRep K) (v : Pl K) : AtPlace π v
  global (K : Type) [Field K] [NumberField K] (π : CuspidalRep K) : Global π

end GeneralLinearForms.MainStatements₂.Newforms2
