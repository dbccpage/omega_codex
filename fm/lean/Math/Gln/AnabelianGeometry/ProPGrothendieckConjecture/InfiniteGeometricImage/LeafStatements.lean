import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
abbrev PolynomialPowerSeries (A : Type) [CommRing A] : Type := PowerSeries (Polynomial A)
def mp {A A' : Type} [CommRing A] [CommRing A'] (j : A →+* A') : PolynomialPowerSeries A →+* PolynomialPowerSeries A' := PowerSeries.map (Polynomial.mapRingHom j)
def WeightedDerivative {A : Type} [CommRing A] (β : A) (f : PolynomialPowerSeries A) : PolynomialPowerSeries A := mk fun j => (j * β) • coeff j f + (coeff j f).derivative
section
variable {k : Type} [Field k] (α β : k) {r s t : ℕ}
def cf (i n j : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : k := coeff i ((coeff j f).coeff n)
def dw (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := mk fun j => (coeff j f).sum fun n a => .monomial n (derivative (R := k) a)
def D0 (f : PolynomialPowerSeries k⟦X⟧) : PolynomialPowerSeries k⟦X⟧ := WeightedDerivative (C β) f + C (.C (C α * X)) * dw f
def HasOrderAtLeast (n : ℕ) (f : PolynomialPowerSeries k⟦X⟧) : Prop := ∀ i m j, i + j < n → cf i m j f = 0
def Tm (κ : k) (μ : Fin r → k) (ν : Fin s → k) (B : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)) : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧) := of fun a b => D0 α β (B a b) + (μ a - ν b - κ) • B a b
def IsWeightZeroMatrix (μ : Fin r → k) (ν : Fin s → k) (B : Matrix (Fin r) (Fin s) (PolynomialPowerSeries k⟦X⟧)) : Prop := ∀ a b i n j, cf i n j (B a b) ≠ 0 → n = 0 ∧ i * α + j * β + μ a = ν b
variable (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (S : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧))
def IsSaturatedStable : Prop := ∀ x, (∀ f : PolynomialPowerSeries k⟦X⟧, f ≠ 0 → f • x ∈ S → x ∈ S) ∧ (x ∈ S → (fun a => D0 α β (x a) + μ a • x a) ∈ S)
def de (j : ℕ) (x : Fin r → PolynomialPowerSeries k⟦X⟧) : Fin r → PolynomialPowerSeries k⟦X⟧ := (Tm α β (β - α) μ μ)^[j] B *ᵥ x + if j = 0 then fun a => X * dw (x a) else 0
def LongWordsSmall : Prop := ∀ n, ∃ N, ∀ l : List ℕ, l.length = N → ∀ x a, HasOrderAtLeast n (l.foldr (de α β μ B) x a)
def HasWeightSigns : Prop := ∃ φ : k →+ ℝ, φ α < 0 ∧ (0 < φ β ∨ φ β < 0 ∧ (α = β ∨ φ α < φ β))
def IsErrorLoweredFlag (m N : ℕ) (z : ℕ → PolynomialPowerSeries (Polynomial k)) (Φ : ℕ → Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧)) : Prop := Φ 0 = ⊥ ∧ Φ N = ⊤ ∧ Monotone Φ ∧ (α = β → m = 0 ∨ LongWordsSmall α β μ B) ∧ ∀ n, IsSaturatedStable α β μ (Φ n) ∧ (∀ x ∈ Φ n, de α β μ B 0 x ∈ Φ n) ∧
  HasOrderAtLeast 1 (mp Polynomial.coeToPowerSeries.ringHom (z n)) ∧ ∀ x ∈ Φ (n + 1), de α β μ B (m + 1) x - mp Polynomial.coeToPowerSeries.ringHom (z n) • x ∈ Φ n
variable {Ω : Type} [Field Ω] [Algebra k Ω]
def IntertwinesResidues (μ' : Fin r → k) (n n' u : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω)) : Prop := IsUnit u ∧ ∀ a b, X * (WeightedDerivative (algebraMap k Ω β) (u a b) + algebraMap k Ω (μ' a - μ b) • u a b) = (n' * u - u * n) a b
def Gd (φ : k →+ ℝ) (n : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω)) : Prop := ∃ (c : Fin r → Ω) (o : Fin r → ℕ), ∀ a b j, (0 < φ β → c a = 0) ∧ (coeff j (n a b - if a = b then c a • 1 else 0) ≠ 0 → φ (μ b + β) < φ (μ a + j * β) ∧ (φ β ≤ 0 → o b < o a ∧ c a = c b))
end
def ForallAlgClosedWeights (T : ∀ (k : Type) [Field k] (_ _ : k), ℕ → Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (α β : k) r, α ≠ 0 → T k α β r
def LC : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (β : k) r (μ μ' : Fin r → k) φ (n n' u : Matrix _ _ (PolynomialPowerSeries Ω)), Gd β μ φ n → Gd β μ' φ n' → IntertwinesResidues β μ μ' n n' u → ∃ π : Equiv.Perm (Fin r), μ' ∘ π = μ
def GoodBasisAtPoint : Prop := ForallAlgClosedWeights fun k _ α β r => ∀ (μ : Fin r → k) B m (φ : k →+ ℝ), φ α < 0 → (0 < φ β ∨ φ β < 0 ∧ (α = β ∨ φ α < φ β)) → (Tm α β (β - α) μ μ)^[m + 1] B = 0 →
  (α = β → m = 0 ∨ ∃ N, ∀ l : List ℕ, l.length = N → ∀ x a, HasOrderAtLeast 1 (l.foldr (de α β μ B) x a)) → ∃ g B', IsUnit g ∧ IsWeightZeroMatrix α β μ μ g ∧
  g * B' = B * g + g.map (X * dw ·) ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω), Gd β μ φ (j (C α * X) • B'.map (mp j.toRingHom))
def ExistsEigenbasis : Prop := ForallAlgClosedWeights fun k _ α β r => ∀ A : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧), (∀ a b i n, cf i (n + 1) 0 (A a b) = 0) → ∃ (μ : Fin r → k) (g : _), IsUnit g ∧ Tm α β 0 0 μ g + A * g = 0 ∧ ∀ e, ∑ a, μ a ^ e = (A.map (cf 0 0 0) ^ e).trace
def SaturatedStableFree : Prop := ForallAlgClosedWeights fun k _ α β r => ∀ (μ : Fin r → k) S, IsSaturatedStable α β μ S → ∃ (s : ℕ) (ν : Fin s → k) (p : _), IsWeightZeroMatrix α β μ ν p ∧ Function.Injective p.mulVec ∧ S = LinearMap.range p.mulVecLin
def GradedSequenceCount : Prop := ForallAlgClosedWeights fun k _ α β r => ∀ s t (μ : Fin r → k) (ν : Fin s → k) (ω : Fin t → k) p q N, IsWeightZeroMatrix α β μ ν p → IsWeightZeroMatrix α β ω μ q → Function.Injective p.mulVec → LinearMap.ker q.mulVecLin = LinearMap.range p.mulVecLin →
  (∀ y, (∀ a, HasOrderAtLeast N (y a)) → ∃ x, q *ᵥ x = y) → ∃ m : ℕ, s + t = r ∧ ∑ a, μ a = ∑ a, ν a + ∑ a, ω a ∧ ∑ a, μ a ^ 2 + 2 * α * β * m = ∑ a, ν a ^ 2 + ∑ a, ω a ^ 2 ∧ (m = 0 ↔ Function.Surjective q.mulVec)
def ST : Prop := ForallAlgClosedWeights fun k _ α β r => ∀ (μ : Fin r → k) S, IsSaturatedStable α β μ S → ∃ (s t N : ℕ) (ν : Fin s → k) (ω : Fin t → k) (p q : _), IsWeightZeroMatrix α β μ ν p ∧ IsWeightZeroMatrix α β ω μ q ∧ Function.Injective p.mulVec ∧ S = LinearMap.range p.mulVecLin ∧ S = LinearMap.ker q.mulVecLin ∧
  (∀ y, (∀ a, HasOrderAtLeast N (y a)) → ∃ x, q *ᵥ x = y) ∧ (∀ y, y ᵥ* p = 0 → ∃ y', y = y' ᵥ* q) ∧ ((∃ S', IsCompl S S') → Function.Surjective q.mulVec)
def TwoLeafPointsFirstGood : Prop := ForallAlgClosedWeights fun k _ α β r => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (j j' : k⟦X⟧ →ₐ[k] Ω) (μ μ' : Fin r → k) B B' u m N z Φ Φ', HasWeightSigns α β → j X ≠ 0 → j' X = j X → IsErrorLoweredFlag α β μ B m N z Φ → IsErrorLoweredFlag α β μ' B' m N z Φ' →
  IntertwinesResidues β μ μ' (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) u → (∀ n, (Submodule.span (PolynomialPowerSeries Ω) ((mp j.toRingHom ∘ ·) '' (Φ n : Set _))).map u.mulVecLin = Submodule.span _ ((mp j'.toRingHom ∘ ·) '' (Φ' n : Set _))) →
  (∀ n, ∃ S, IsCompl (Φ n) S) → ∃ c : ℕ, ∑ a, μ' a = ∑ a, μ a ∧ ∑ a, μ' a ^ 2 + 2 * α * β * c = ∑ a, μ a ^ 2
def WeightSignsExist : Prop := ForallAlgClosedWeights fun _ _ α β _ => β ≠ 0 → (∀ q : ℚ, 0 ≤ q → α ≠ q * (β - α)) → HasWeightSigns α β
def OfJ : Prop := (SaturatedStableFree → ST) ∧ (LC → GoodBasisAtPoint → GradedSequenceCount → ST → TwoLeafPointsFirstGood)
end ProPGrothendieck.SO.P
