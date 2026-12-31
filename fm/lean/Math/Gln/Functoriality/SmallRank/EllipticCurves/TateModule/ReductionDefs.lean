import Mathlib
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
section defs
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
abbrev Pt (W : WeierstrassCurve K) : Type := W.toAffine.Point
def pm (W : WeierstrassCurve K) (W' : WeierstrassCurve K') (σ : K → K') : Pt W → Pt W'
  | .zero => 0
  | .some x y _ => if h : W'.toAffine.Nonsingular (σ x) (σ y) then .some _ _ h else 0
def xc {W : WeierstrassCurve K} : Pt W → K
  | .zero => 0
  | .some x _ _ => x
def LocalNaiveHeight (v : Valuation K Γ) {W : WeierstrassCurve K} (P : Pt W) : Γ := max 1 (v (xc P))
def E1 (v : Valuation K Γ) {W : WeierstrassCurve K} (P : Pt W) : Prop := P = 0 ∨ 1 < v (xc P)
structure IsResidueEmbedding (v : Valuation K Γ) (π : K → K') : Prop where
  one : π 1 = 1
  add : ∀ x y, v x ≤ 1 → v y ≤ 1 → π (x + y) = π x + π y
  mul : ∀ x y, v x ≤ 1 → v y ≤ 1 → π (x * y) = π x * π y
  ker : ∀ x, v x ≤ 1 → (π x = 0 ↔ v x < 1)
structure IsIntegralUnitDiscriminant (v : Valuation K Γ) (W : WeierstrassCurve K) : Prop where
  a₁ : v W.a₁ ≤ 1
  a₂ : v W.a₂ ≤ 1
  a₃ : v W.a₃ ≤ 1
  a₄ : v W.a₄ ≤ 1
  a₆ : v W.a₆ ≤ 1
  Δ : v W.Δ = 1
structure Gd (v : Valuation K Γ) (π : K → K') (W : WeierstrassCurve K) (W' : WeierstrassCurve K') : Prop where
  rd : IsResidueEmbedding v π
  int : IsIntegralUnitDiscriminant v W
  eq : W' = ⟨π W.a₁, π W.a₂, π W.a₃, π W.a₄, π W.a₆⟩
def red (v : Valuation K Γ) (π : K → K') (W : WeierstrassCurve K) (W' : WeierstrassCurve K') (P : Pt W) : Pt W' :=
  if v (xc P) ≤ 1 then pm W W' π P else 0
def RatEnd (W : WeierstrassCurve K) (f : Pt W → Pt W) : Prop := ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) K,
  {P : Pt W | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧ q₂.eval ![x, y] ≠ 0 ∧
    ∃ h', f P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite
end defs

structure CurveFunctionField {K : Type} [Field K] (W : WeierstrassCurve K) : Type 1 where
  L : Type
  [fld : Field L]
  j : K →+* L
  g : Pt (W.map j)
  g_ne : g ≠ 0
  ι : Type
  v : ι → Valuation L (WithZero (Multiplicative ℤ))
  π : ι → L → K
  rd : ∀ i, IsResidueEmbedding (v i) (π i)
  cst : ∀ i c, v i (j c) ≤ 1 ∧ π i (j c) = c
  fin : ∀ f, f ≠ 0 → {i | v i f ≠ 1}.Finite
  prod : ∀ f, f ≠ 0 → ∑ᶠ i, WithZero.log (v i f) = 0
  two : ∑ᶠ i, WithZero.log (LocalNaiveHeight (v i) g) = 2
attribute [instance] CurveFunctionField.fld
namespace CurveFunctionField
variable {K : Type} [Field K] {W : WeierstrassCurve K} (D : CurveFunctionField W)
def c (R : Pt W) : Pt (W.map D.j) := pm W _ D.j R
def ev (i : D.ι) (φ : Pt (W.map D.j)) : Pt W := red (D.v i) (D.π i) _ W φ
def dg (φ : Pt (W.map D.j)) : ℤ := ∑ᶠ i, WithZero.log (LocalNaiveHeight (D.v i) φ)
end CurveFunctionField

namespace T
def PointMapAdditive : Prop := ∀ (K K' : Type) [Field K] [Field K'] (W : WeierstrassCurve K),
  (∀ (σ : K →+* K') (W' : WeierstrassCurve K'), W' = W.map σ → Function.Injective (pm W W' σ) ∧
    (∀ P Q, pm W W' σ (P + Q) = pm W W' σ P + pm W W' σ Q) ∧ ∀ P, xc (pm W W' σ P) = σ (xc P)) ∧
  ∀ (C : VariableChange K) (W₁ : WeierstrassCurve K), W₁ = C • W → ∃ e : Pt W₁ ≃+ Pt W,
    (∀ x y h, ∃ h', e (.some x y h) = .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) h') ∧
    ∀ σ : K →+* K, W.map σ = W → C.map σ = C → ∀ P, e (pm W₁ W₁ σ P) = pm W W σ (e P)
def LocalParallelogramLaw : Prop := ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (P Q : Pt W), W.Δ ≠ 0 → ∃ t : K, t ≠ 0 ∧
  (P ≠ 0 → Q ≠ 0 → P ≠ Q → P ≠ -Q → t = (xc P - xc Q) ^ 2) ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ), IsIntegralUnitDiscriminant v W →
    LocalNaiveHeight v (P + Q) * LocalNaiveHeight v (P - Q) * v t = LocalNaiveHeight v P ^ 2 * LocalNaiveHeight v Q ^ 2
def FormalGroupFirstOrder : Prop := ∀ (K : Type) [Field K] (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  (W : WeierstrassCurve K) (P Q : Pt W), IsIntegralUnitDiscriminant v W → E1 v P → E1 v Q → E1 v (P + Q) ∧ E1 v (-P) ∧
    v (xc (P + Q))⁻¹ ≤ max (v (xc P)⁻¹) (v (xc Q)⁻¹) ∧
    (v (xc Q)⁻¹ < v (xc P)⁻¹ → v (xc (P + Q))⁻¹ = v (xc P)⁻¹) ∧
    ∀ m : ℤ, v m = 1 → v (xc (m • P))⁻¹ = v (xc P)⁻¹
def ReductionIsHom : Prop := ∀ (K K' : Type) [Field K] [Field K'] (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) (π : K → K') (W : WeierstrassCurve K) (W' : WeierstrassCurve K'), Gd v π W W' →
  W'.Δ ≠ 0 ∧ (∀ P Q, red v π W W' (P + Q) = red v π W W' P + red v π W W' Q) ∧
  (∀ P, red v π W W' P = 0 ↔ E1 v P) ∧
  (∀ x y h, v x ≤ 1 → v y ≤ 1 ∧ ∃ h', red v π W W' (.some x y h) = .some (π x) (π y) h') ∧
  (IsAlgClosed K → (∀ z, ∃ x, v x ≤ 1 ∧ π x = z) → Function.Surjective (red v π W W'))
def FunctionFieldPlacesExist : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K), W.Δ ≠ 0 → Nonempty (CurveFunctionField W)
def DegreeIsQuadraticForm : Prop := ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (D : CurveFunctionField W), W.Δ ≠ 0 →
  (∀ i, Gd (D.v i) (D.π i) (W.map D.j) W) ∧ (∀ i R, D.ev i (D.c R) = R) ∧
  (∀ φ ψ, D.dg (φ + ψ) + D.dg (φ - ψ) = 2 * D.dg φ + 2 * D.dg ψ) ∧ (∀ φ, 0 ≤ D.dg φ) ∧
  (∀ φ R, D.dg (φ + D.c R) = D.dg φ) ∧ (∀ φ, D.dg φ = 0 → ∃ R, φ = D.c R) ∧
  (∀ φ, φ ≠ 0 → {i | D.ev i φ = 0}.Finite ∧ (∀ i, (D.ev i φ = 0 ↔ 2 ≤ WithZero.log (LocalNaiveHeight (D.v i) φ)) ∧
    (D.ev i φ ≠ 0 → LocalNaiveHeight (D.v i) φ = 1))) ∧
  Function.Bijective (fun i => D.ev i D.g) ∧ (∀ R, D.g ≠ D.c R) ∧
  (∀ i, WithZero.log (LocalNaiveHeight (D.v i) (D.g - D.c (D.ev i D.g))) = 2) ∧
  ∀ f : D.L, (∀ i, D.v i f ≤ 1) → ∃ a, f = D.j a
def N1 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) (n : ℕ), W.Δ ≠ 0 → n ≠ 0 →
  (∀ Q : Pt W, ∃ P, n • P = Q) ∧ Finite {P : Pt W // n • P = 0} ∧
  ((n : K) ≠ 0 → Nat.card {P : Pt W // n • P = 0} = n ^ 2)
def trF {K : Type} [Field K] (W : WeierstrassCurve K) (q : ℕ) : ℤ :=
  q + 1 - Nat.card {P : Pt W // pm W W (· ^ q) P = P}
def N2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p f q : ℕ) [CharP K p] (W : WeierstrassCurve K)
  (F : K →+* K) (a : ℤ), p.Prime → 0 < f → q = p ^ f → (∀ x, F x = x ^ q) → W.map F = W → W.Δ ≠ 0 → a = trF W q →
  (∀ P, pm W W F (pm W W F P) - a • pm W W F P + q • P = 0) ∧ a ^ 2 ≤ 4 * q ∧
  ∀ m n : ℤ, ¬ (p : ℤ) ∣ m →
    (Nat.card {P : Pt W // m • P + n • pm W W F P = 0} : ℤ) = m ^ 2 + a * m * n + q * n ^ 2 ∧
    0 < m ^ 2 + a * m * n + q * n ^ 2
def N3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) (f : Pt W →+ Pt W), W.Δ ≠ 0 →
  RatEnd W f → ∃ t d : ℤ, ∀ m : ℤ, (∃ P, f P ≠ m • P) → Finite {P // f P = m • P} ∧
    (Nat.card {P // f P = m • P} : ℤ) ≤ m ^ 2 - t * m + d
def ORD : Prop := ∀ (K K' : Type) [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] (Γ : Type)
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (π : K → K') (W : WeierstrassCurve K)
  (W' : WeierstrassCurve K') (l : ℕ), l.Prime → (l : K) ≠ 0 → Gd v π W W' → (∀ z, ∃ x, v x ≤ 1 ∧ π x = z) →
  Nat.card {Q : Pt W' // l • Q = 0} = l → ∀ (n : ℕ) (Q : Pt W'), l ^ n • Q = 0 →
    ∃ P : Pt W, l ^ n • P = 0 ∧ red v π W W' P = Q
end T

section tate
variable (l : ℕ) [Fact l.Prime] {A : Type} [AddCommGroup A]
structure Bas (e : ℕ → Fin 2 → A) : Prop where
  zero : ∀ i, e 0 i = 0
  succ : ∀ n i, l • e (n + 1) i = e n i
  span : ∀ n P, l ^ n • P = 0 → ∃ c : Fin 2 → ℤ, P = ∑ i, c i • e n i
  free : ∀ n (c : Fin 2 → ℤ), ∑ i, c i • e n i = 0 → ∀ i, (l : ℤ) ^ n ∣ c i
def Mx (e : ℕ → Fin 2 → A) (f : A → A) (M : Matrix (Fin 2) (Fin 2) ℤ_[l]) : Prop :=
  ∀ n j, f (e n j) = ∑ i, (PadicInt.toZModPow n (M i j)).val • e n i
end tate
namespace T
def TA : Prop := ∀ (l : ℕ) [Fact l.Prime] (A : Type) [AddCommGroup A],
  ((∀ Q : A, ∃ P, l • P = Q) → Nat.card {P : A // l • P = 0} = l ^ 2 → ∃ e : ℕ → Fin 2 → A, Bas l e) ∧
  ∀ e : ℕ → Fin 2 → A, Bas l e → (∀ f : A →+ A, ∃! M, Mx l e f M) ∧ Mx l e id 1 ∧
    (∀ (f f' : A →+ A) M M', Mx l e f M → Mx l e f' M' → Mx l e (f ∘ f') (M * M') ∧ Mx l e (f + f') (M + M')) ∧
    (∀ (f : A →+ A) M (n : ℕ) (m : ℤ), Mx l e f M →
      ((∀ P, l ^ n • P = 0 → f P = m • P) ↔ ∀ i j, (l : ℤ_[l]) ^ n ∣ (M - (m : ℤ_[l]) • 1) i j)) ∧
    (∀ e', Bas l e' → ∃ X : GL (Fin 2) ℤ_[l], ∀ (f : A →+ A) M, Mx l e f M → Mx l e' f (X * M * X⁻¹)) ∧
    (∀ (f : A →+ A) M (a : ℤ) (p q : ℕ), p.Prime → p ≠ l → Mx l e f M → (∀ P, f (f P) - a • f P + q • P = 0) →
      (∀ m : ℤ, ¬ (p : ℤ) ∣ m → (Nat.card {P // m • P + (-1 : ℤ) • f P = 0} : ℤ) = m ^ 2 - a * m + q ∧
        0 < m ^ 2 - a * m + q) → M.trace = a ∧ M.det = q) ∧
    ∀ (f : A →+ A) M (t d : ℤ), Mx l e f M → (∀ m : ℤ, Finite {P // f P = m • P} ∧
      (Nat.card {P // f P = m • P} : ℤ) ≤ m ^ 2 - t * m + d) → ∀ c : ℤ_[l], M ≠ c • 1
end T
end EllipticTateModule
