import Mathlib
open Complex MeasureTheory MvPolynomial
namespace LocalFactorsTheory

structure LocalLFactorData where
  a : ℕ
  μ : Fin a → ℂ
  b : ℕ
  α : Fin b → ℂ
  q : Fin b → ℝ

noncomputable def LocalLFactorData.inv (F : LocalLFactorData) (s : ℂ) : ℂ :=
  (∏ j, (Gammaℝ (s + F.μ j))⁻¹) * ∏ j, (1 - F.α j * (F.q j : ℂ) ^ (-s))

def LocalLFactorData.Reg (F : LocalLFactorData) (x : ℝ) : Prop :=
  (∀ j, 0 < x + (F.μ j).re) ∧ ∀ j, 1 < F.q j ∧ ‖F.α j‖ < F.q j ^ x

def BddStrips (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C

def PartialLFunctionEntireBounded : Prop := ∀ (F : LocalLFactorData) (Λ : ℂ → ℂ), (∀ j, 1 < F.q j) → Differentiable ℂ Λ →
  BddStrips Λ → Differentiable ℂ (fun s => Λ s * F.inv s) ∧
    ∀ a b : ℝ, ∃ K C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Λ s * F.inv s‖ ≤ K * Real.exp (C * |s.im|)

structure ContourShiftHypotheses (ι : Type) (ς : ℝ) (S : Finset ι) (P Pd ε R Z Zs : ι → ℂ → ℂ) (c : ι → ℂ)
    (F Fd : LocalLFactorData) (eR Λ E Ed h H : ℂ → ℂ) : Prop where
  pos : 0 < ς
  reg : F.Reg (ς + 1 / 2)
  euler : ∀ s : ℂ, s.re = ς + 1 / 2 → (∀ v, P v s ≠ 0) ∧ HasProd (fun v => (P v s)⁻¹) (E s)
  euler_product_dual : ∀ s : ℂ, s.re = ς + 1 / 2 → HasProd (fun v => (Pd v s)⁻¹) (Ed s)
  entire : Differentiable ℂ Λ
  bdd : BddStrips Λ
  defΛ : ∀ s : ℂ, s.re = ς + 1 / 2 → Λ s = E s * (F.inv s)⁻¹
  fe : ∀ s : ℂ, s.re = 1 / 2 - ς →
    Λ s = (eR s * ∏ v ∈ S, ε v s) * (Ed (1 - s) * (Fd.inv (1 - s))⁻¹)
  off : ∀ v ∉ S, ε v = 1 ∧ c v = 1 ∧ R v = 1
  cprod : ∏ v ∈ S, c v = 1
  RemainderEntire : ∀ v, Differentiable ℂ (R v)
  R_periodic : ∀ v, ∃ T : ℝ, 0 < T ∧ ∀ s, R v (s + T * I) = R v s
  defR : ∀ v, {s | R v s ≠ Z v s / (P v (s + 1 / 2))⁻¹}.Countable
  zetaIdentity : ∀ v, {s | Zs v s ≠
    c v * (ε v (s + 1 / 2) * (Pd v (1 - (s + 1 / 2)))⁻¹ / (P v (s + 1 / 2))⁻¹) * Z v s}.Countable
  H_entire : Differentiable ℂ H
  defH : ∃ Pol : Finset ℂ, ∀ s ∉ Pol,
    H s = h s * (Λ (s + 1 / 2) * F.inv (s + 1 / 2)) * ∏ v ∈ S, R v s
  hbd : ∃ C T : ℝ, ∀ s : ℂ, |s.re| ≤ ς → T ≤ |s.im| → ‖h s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)

noncomputable def localGammaFactorProduct (F Fd : LocalLFactorData) (eR : ℂ → ℂ) (s : ℂ) : ℂ :=
  eR s * (Fd.inv (1 - s))⁻¹ / (F.inv s)⁻¹

def ContourShiftIdentity : Prop := ∀ (ι : Type) [Countable ι] (ς : ℝ) (S : Finset ι) (P Pd ε R Z Zs : ι → ℂ → ℂ)
  (c : ι → ℂ) (F Fd : LocalLFactorData) (eR Λ E Ed h H : ℂ → ℂ),
  ContourShiftHypotheses ι ς S P Pd ε R Z Zs c F Fd eR Λ E Ed h H →
  (∀ᵐ t : ℝ, Multipliable (fun v => Z v (ς + t * I)) ∧
      h (ς + t * I) * ∏' v, Z v (ς + t * I) = H (ς + t * I)) ∧
  (∀ᵐ t : ℝ, Multipliable (fun v => Zs v (-ς + t * I)) ∧
      h (-ς + t * I) * localGammaFactorProduct F Fd eR (-ς + t * I + 1 / 2) * ∏' v, Zs v (-ς + t * I)
        = H (-ς + t * I)) ∧
  Integrable (fun t : ℝ => H (ς + t * I)) ∧ Integrable (fun t : ℝ => H (-ς + t * I)) ∧
  ∫ t : ℝ, h (ς + t * I) * ∏' v, Z v (ς + t * I) =
    ∫ t : ℝ, h (-ς + t * I) * localGammaFactorProduct F Fd eR (-ς + t * I + 1 / 2) * ∏' v, Zs v (-ς + t * I)

noncomputable def powerPoint {σ : Type} (q : ℝ) (z : σ → ℂ) : σ → ℂ := fun i => (q : ℂ) ^ z i

def Laurent {σ : Type} [Fintype σ] (q : ℝ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ (P : MvPolynomial σ ℂ) (N : ℕ), ∀ z, F z * (∏ i, powerPoint q z i) ^ N = eval (powerPoint q z) P

def IsLaurentPolynomialInPower (q : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (P : Polynomial ℂ) (N : ℕ), ∀ s, f s * ((q : ℂ) ^ s) ^ N = P.eval ((q : ℂ) ^ s)

def RatOn {σ : Type} (q : ℝ) (F : (σ → ℂ) → ℂ) (U : Set (σ → ℂ)) : Prop :=
  ∃ P Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ ∀ z ∈ U, F z * eval (powerPoint q z) Q = eval (powerPoint q z) P

def shiftedOrthantTubeDomain (σ : Type) (θ : ℝ) : Set (σ → ℂ) := {z | ∀ i, -1 / 2 + θ < (z i).re}

def TubeRat : Prop := ∀ (σ : Type) [Fintype σ] (q θ : ℝ), 1 < q → θ < 1 / 2 →
  ∀ Fp Fm : (σ → ℂ) → ℂ, ContinuousOn Fp (shiftedOrthantTubeDomain σ θ) → ContinuousOn Fm (-shiftedOrthantTubeDomain σ θ) →
  RatOn q Fp (shiftedOrthantTubeDomain σ θ) → RatOn q Fm (-shiftedOrthantTubeDomain σ θ) →
  (∀ z ∈ shiftedOrthantTubeDomain σ θ ∩ -shiftedOrthantTubeDomain σ θ, Fp z = Fm z) →
  ∃ G, Laurent q G ∧ (∀ z ∈ shiftedOrthantTubeDomain σ θ, Fp z = G z) ∧ ∀ z ∈ -shiftedOrthantTubeDomain σ θ, Fm z = G z

def IntertwiningDenominatorBound : Prop := ∀ (σ : Type) [Fintype σ] (q : ℝ), 1 < q → ∀ D : (σ → ℂ) → ℂ, Laurent q D →
  D ≠ 0 → ∀ z₀ : σ → ℂ, ∃ p : ℂ → ℂ, IsLaurentPolynomialInPower q p ∧ p ≠ 0 ∧
  (∀ (θ : ℝ) (m : ℕ) (Z iL iLd : (σ → ℂ) → ℂ) (ρ Z' : Fin m → (σ → ℂ) → ℂ) (c : ℂ) (k : σ → ℤ),
    θ < 1 / 2 → c ≠ 0 → ContinuousOn Z (shiftedOrthantTubeDomain σ θ) → RatOn q Z (shiftedOrthantTubeDomain σ θ) →
    (∀ l, ContinuousOn (Z' l) (shiftedOrthantTubeDomain σ θ) ∧ RatOn q (Z' l) (shiftedOrthantTubeDomain σ θ) ∧ Laurent q (ρ l)) →
    Laurent q iL → Laurent q iLd → iLd ≠ 0 →
    (∀ z ∈ shiftedOrthantTubeDomain σ θ ∩ -shiftedOrthantTubeDomain σ θ, D z ≠ 0 → iLd z ≠ 0 →
      (D z)⁻¹ * ∑ l, ρ l z * Z' l (-z) = c * (∏ i, powerPoint q z i ^ k i) * (iLd z)⁻¹ * (Z z * iL z)) →
    (∃ G, Laurent q G ∧ ∀ z ∈ shiftedOrthantTubeDomain σ θ, D z * (Z z * iL z) = G z) ∧
    ∃ e, IsLaurentPolynomialInPower q e ∧ ∀ s : ℂ, (fun i => z₀ i + s) ∈ shiftedOrthantTubeDomain σ θ →
      e s = p s * (Z (fun i => z₀ i + s) * iL (fun i => z₀ i + s))) ∧
  ∀ G, Laurent q G → ∃ e, IsLaurentPolynomialInPower q e ∧ ∀ (s : ℂ) (g : (σ → ℂ) → ℂ),
    ContinuousAt g (fun i => z₀ i + s) → (∀ᶠ z in nhds (fun i => z₀ i + s), D z * g z = G z) →
      e s = p s * g (fun i => z₀ i + s)

def LaurentEntire : Prop := ∀ (q : ℝ) (e : ℂ → ℂ), 1 < q → IsLaurentPolynomialInPower q e →
  Differentiable ℂ e ∧ (∀ s, e (s + (2 * Real.pi / Real.log q : ℝ) * I) = e s) ∧ BddStrips e

def RatVal {σ : Type} (a b : MvPolynomial σ ℂ) (x : σ → ℂ) (w : ℂ) : Prop :=
  ∃ a' b' : MvPolynomial σ ℂ, a * b' = a' * b ∧ eval x b' ≠ 0 ∧ w = eval x a' / eval x b'

def SepConst : Prop := ∀ (ι : Type) [Fintype ι] (σ : ι → Type) (q : ι → ℝ), (∀ v, 1 < q v) →
  ∀ (a b : ∀ v, MvPolynomial (σ v) ℂ), (∀ v, b v ≠ 0) → ∀ Y : Set (∀ v, σ v → ℂ),
  (∀ P : MvPolynomial (Σ v, σ v) ℂ,
    (∀ y ∈ Y, ∀ s : ℂ, eval (fun j => (q j.1 : ℂ) ^ (y j.1 j.2 + s)) P = 0) → P = 0) →
  (∀ y ∈ Y, {s : ℂ | ¬ ∃ w : ι → ℂ,
    (∀ v, RatVal (a v) (b v) (powerPoint (q v) fun i => y v i + s) (w v)) ∧ ∏ v, w v = 1}.Countable) →
  ∃ c : ι → ℂ, (∀ v, a v = C (c v) * b v) ∧ ∏ v, c v = 1

def CompIndep : Prop := ∀ (V : Type) [Nontrivial V] (Comp : V → Type) (sc : ∀ v, Comp v → Prop)
  (c : ∀ v, Comp v → ℂ) (S₀ : Finset V), (∀ v, ∃ x, sc v x) → (∀ v ∉ S₀, ∃ x, c v x = 1) →
  (∀ S₁ : Finset V, S₀ ⊆ S₁ → ∀ x : ∀ v, Comp v, (∃ u ∈ S₁, sc u (x u)) →
    ∏ v ∈ S₁, c v (x v) = 1) →
  ∃ c' : V → ℂ, (∀ v x, c v x = c' v) ∧ (∀ v ∉ S₀, c' v = 1) ∧ ∏ v ∈ S₀, c' v = 1

noncomputable def torusRegularFunctions {σ : Type} [Fintype σ] (ω : σ → ℝ) : Submodule ℂ ((σ → ℂ) → ℂ) :=
  Submodule.span ℂ (Set.range fun a : σ → ℤ => fun z => cexp (∑ i, a i * ω i * z i))

def IdealEigen : Prop := ∀ (σ : Type) [Fintype σ] (ω : σ → ℝ) (G : Set ((σ → ℂ) → (σ → ℂ)))
  (Y : Set (σ → ℂ)), (∀ g ∈ G, ∀ z (s : ℂ), g (fun i => z i + s) = fun i => g z i + s) →
  (∀ y ∈ Y, ∀ s : ℂ, (fun i => y i + s) ∈ Y) →
  ∀ f ∈ torusRegularFunctions ω, (∀ g ∈ G, f ∘ g = f) → (∀ y ∈ Y, f y = 0) →
  f ∈ Submodule.span ℂ {e | e ∈ torusRegularFunctions ω ∧ (∀ g ∈ G, e ∘ g = e) ∧ (∀ y ∈ Y, e y = 0) ∧
    ∃ w : ℝ, ∀ z (s : ℂ), e (fun i => z i + s) = cexp (s * w) * e z}

def MatBound : Prop := ∀ (n D : ℕ) (C b : ℝ), 0 < b → ∃ (K : ℝ) (E : ℕ),
  ∀ (U : Fin n → Matrix (Fin D) (Fin D) ℂ) (B : Fin n → ℝ), (∀ i j k, ‖U i j k‖ ≤ C) →
  (∀ i, b ≤ B i ∧ B i ≤ C) → (∀ i, ∀ l ∈ spectrum ℂ (U i), l ≠ 0 → ‖l‖ ≤ B i) →
  ∀ (a : Fin n → ℕ) (j k : Fin D), ‖(List.ofFn fun i => U i ^ a i).prod j k‖ ≤
    K * (1 + ∑ i, (a i : ℝ)) ^ E * ∏ i, B i ^ a i

def ConeSum : Prop := ∀ (n E : ℕ) (c : ℤ) (q η Y : ℝ), 1 < q → 0 < η →
  ∃ u : (Fin (n + 1) → ℤ) → ℝ, Summable u ∧ ∀ μ : Fin (n + 1) → ℤ,
    (∀ i : Fin n, μ i.succ - c ≤ μ i.castSucc) → -c ≤ μ (Fin.last n) →
    ∀ y : Fin (n + 1) → ℝ, (∀ i, η ≤ y i ∧ y i ≤ Y) → ∀ π : Equiv.Perm (Fin (n + 1)),
      (∏ i, (q ^ (-μ i : ℝ)) ^ y (π i)) * (1 + ∑ i, |(μ i : ℝ)|) ^ E ≤ u μ

def MetaplecticLongRootLemma : Prop := ∀ (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [MeasurableSpace k] [BorelSpace k] (μ : Measure k) [μ.IsAddHaarMeasure] (q : ℝ) (ψ : AddChar k Circle),
  1 < q → (∀ b : k, b ≠ 0 → ∃ j : ℤ, ‖b‖ = q ^ j) → (∀ j : ℤ, ∃ b : k, ‖b‖ = q ^ j) →
  (∀ j : ℤ, μ.real (Metric.closedBall 0 (q ^ j)) = q ^ j) → ‖(2 : k)‖ = 1 → Continuous ψ →
  (∀ b : k, ‖b‖ ≤ 1 → ψ b = 1) → (∃ b : k, ‖b‖ = q ∧ ψ b ≠ 1) →
  let g : k → ℂ := fun b => ∫ x in Metric.closedBall (0 : k) 1, (ψ (b * x ^ 2 / 2) : ℂ) ∂μ
  (∀ b, ‖b‖ ≤ 1 → g b = 1) ∧ (∀ (j : ℕ) b, ‖b‖ = q ^ (2 * j) → g b = ((q : ℂ) ^ j)⁻¹) ∧
  (∀ j : ℕ, ∫ b in Metric.sphere (0 : k) (q ^ (2 * j + 1)), g b ∂μ = 0) ∧
  ∀ z : ℂ, 1 / 2 < z.re →
    Integrable (fun b => starRingEnd ℂ (g b) * ((max 1 ‖b‖ : ℝ) : ℂ) ^ (-(z + 1 / 2))) μ ∧
    ∫ b, starRingEnd ℂ (g b) * ((max 1 ‖b‖ : ℝ) : ℂ) ^ (-(z + 1 / 2)) ∂μ =
      (1 - (q : ℂ) ^ (-(2 * z)))⁻¹ / (1 - (q : ℂ) ^ (-(1 + 2 * z)))⁻¹

def SelfAdjointIdempotentCoefficient : Prop := ∀ (A H : Type) [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : A →ₗ[ℂ] H →ₗ[ℂ] H) (m : A) (l : A → ℂ),
  (∀ a b, ρ (a * b) = ρ a ∘ₗ ρ b) → (∀ a x y, inner ℂ (ρ (star a) x) y = inner ℂ x (ρ a y)) →
  star m = m → m * m = m → (∀ a, m * a * m = l a • m) →
  ∀ x, (∃ y, x = ρ m y) → ‖x‖ = 1 → ∀ a, inner ℂ x (ρ a x) = l a

def UnitaryEquivOfSameMatrixCoefficient : Prop := ∀ (G H₁ H₂ : Type) [Group G] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  (ρ₁ : G →* (H₁ ≃ₗᵢ[ℂ] H₁)) (ρ₂ : G →* (H₂ ≃ₗᵢ[ℂ] H₂)) (x₁ : H₁) (x₂ : H₂),
  Dense (Submodule.span ℂ (Set.range fun g => ρ₁ g x₁) : Set H₁) →
  Dense (Submodule.span ℂ (Set.range fun g => ρ₂ g x₂) : Set H₂) →
  (∀ g, inner ℂ x₁ (ρ₁ g x₁) = inner ℂ x₂ (ρ₂ g x₂)) →
  ∃ T : H₁ ≃ₗᵢ[ℂ] H₂, ∀ g x, T (ρ₁ g x) = ρ₂ g (T x)

def Spread : Prop := ∀ (n : ℕ) (lam : Fin n → ℤ) (L : ℝ) (e : Fin n → ℤˣ) (π : Equiv.Perm (Fin n)),
  0 ≤ L → (∀ (J : Finset (Fin n)) (e' : Fin n → ℤˣ), J.Nonempty →
    L ≤ |((∑ j ∈ J, (e' j : ℤ) * lam j : ℤ) : ℝ)|) →
  (∀ i : Fin n, ∑ j ∈ Finset.Iic i, (e j : ℤ) * lam (π j) < 0) →
  ∀ H : Fin n → ℝ, Antitone H → (∀ i, 0 ≤ H i) →
    ∑ j, (((e j : ℤ) * lam (π j) : ℤ) : ℝ) * H j ≤
      -(2 * L / (n * (n + 1))) * ∑ j : Fin n, ((n : ℝ) - j) * H j

end LocalFactorsTheory
