import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {n : ℕ}
def OO (n : ℕ) : Subgroup (GL (Fin n) ℝ) := Subgroup.closure {o | transposeInverse₃ o = o}
abbrev Pol (n : ℕ) : Type := MvPolynomial (Fin n × Fin n) ℂ
def evM (P : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : ℂ := MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) P
def OrthogonalPolynomialVectors (n : ℕ) (c : ℕ → ℕ × ℂ) : Set (GL (Fin n) ℝ → ℂ) := {f | f ∈ SmoothRealPrincipalSeries n c ∧ ∃ P, ∀ o, transposeInverse₃ o = o → f o = evM P o.val}
def HasDiagonalSignType (ε : ℕ → ℕ) (u : GL (Fin n) ℝ → ℂ) : Prop := ∀ (t : Fin n → ℝˣ) o, (∀ i, ‖(t i).val‖ = 1) → transposeInverse₃ o = o →
  u (dg t * o) = (∏ i : Fin n, ((t i).val : ℂ) ^ ε i) * u o
def Bd (c : ℕ → ℕ × ℂ) : Prop := ∃ C : ℝ, ∀ i, |(c i).2.re| ≤ C
def HasDerivativeGrowthBound (r N : ℕ) (B : ℝ) (Φ : GL (Fin n) ℝ → ℂ) : Prop := ∀ w : List (Fin n × Fin n), w.length ≤ N → ∀ g (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
  ‖wd w Φ g‖ ≤ B * C ^ r
def HasUniformModerateGrowth₂ (r : ℕ) (Φ : GL (Fin n) ℝ → ℂ) : Prop := IsSmoothOnRealGroup Φ ∧ ∀ N, ∃ B, HasDerivativeGrowthBound r N B Φ
def rwM (n l : ℕ) (ξ : Fin l → ℝ) : Matrix (Fin n) (Fin n) ℝ := of fun a b =>
  if a.val + 1 = l then (if h : b.val < l then ξ ⟨b, h⟩ else 0) else if a = b then 1 else 0
def gam (n l : ℕ) (ξ : Fin l → ℝ) : GL (Fin n) ℝ := if h : IsUnit (rwM n l ξ) then h.unit else 1
def Bump (l : ℕ) (F : (Fin l → ℝ) → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ ξ, F ξ ≠ 0 → ‖ξ - fun a => if a.val + 1 = l then 1 else 0‖ ≤ 1 / 2
def inn (l : ℕ) (F : (Fin l → ℝ) → ℂ) (Φ : GL (Fin n) ℝ → ℂ) (x y : Fin l → ℝ) (g : GL (Fin n) ℝ) : ℂ :=
  ∫ ξ, F ξ * exp (-(2 * Real.pi * I * (ξ ⬝ᵥ y : ℝ))) * Φ (col l x * (gam n l ξ)⁻¹ * g)
def osc (l : ℕ) (F : (Fin l → ℝ) → ℂ) (Φ : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : ℂ := ∫ x, inn l F Φ x x g
def Eqz (l : ℕ) (Φ : GL (Fin n) ℝ → ℂ) : Prop := ∀ l', l ≤ l' → l' < n → ∀ (x : Fin l' → ℝ) g,
  Φ (col l' x * g) = exp (2 * Real.pi * I * (lastEntry x : ℝ)) * Φ g
def Low (p : ℕ) (γ : GL (Fin n) ℝ) : Prop := ∀ a b : Fin n, (a < b ∨ p ≤ a.val) → γ.val a b = if a = b then 1 else 0
def HasBoundedCellSupport (l : ℕ) (f : GL (Fin n) ℝ → ℂ) : Prop := ∃ R, ∀ z, IsUnipotentTrivialColumns₂ l z → f (wl n * z) ≠ 0 → HasEntriesBoundedBy R z
structure Inv (V : Set (GL (Fin n) ℝ → ℂ)) (l : ℕ) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ) : Prop where
  lin : ∀ f ∈ V, ∀ f' ∈ V, ∀ c : ℂ, T (c • f + f') = c • T f + T f'
  rt : ∀ f y g, T (fun x => f (x * y)) g = T f (g * y)
  bd : ∃ r M, ∀ N, ∃ A, ∀ f ∈ V, HasUniformModerateGrowth₂ r (T f) ∧ ∀ B, HasOrthogonalDerivativeBound (N + M) f B → HasDerivativeGrowthBound r N (A * B) (T f)
  eq : ∀ f ∈ V, Eqz l (T f)
  low : ∃ ω : GL (Fin n) ℝ → ℂ, ContinuousOn ω {γ | Low (l - 1) γ} ∧ ω 1 = 1 ∧ ∀ f ∈ V, HasBoundedCellSupport l f → ∀ γ, Low (l - 1) γ → T f γ = ω γ * T f 1
  zero : ∀ f ∈ V, (∀ z, IsUnipotentTrivialColumns₂ l z → f (wl n * z) = 0) → T f 1 = 0
  pos : ∀ f ∈ V, HasBoundedCellSupport l f → (∀ z, IsUnipotentTrivialColumns₂ l z → 0 ≤ (exp (-(2 * Real.pi * I * (sup 0 z : ℝ))) * f (wl n * z)).re) →
    0 ≤ (T f 1).re ∧ (0 < (f (wl n)).re → 0 < (T f 1).re)
end

def St_lcR : Prop := (∀ n (o : GL (Fin n) ℝ), o ∈ OO n ↔ transposeInverse₃ o = o) ∧ Lc volume OO PolynomialGaussianFunctions
def RealIwasawaDecompositionSmooth : Prop := ∀ n : ℕ, ∃ (τ : GL (Fin n) ℝ → Fin n → ℝˣ) (κ : GL (Fin n) ℝ → GL (Fin n) ℝ),
  (∀ g, transposeInverse₃ (κ g) = κ g ∧ (∀ i, 0 < (τ g i).val) ∧ ∃ y, Uni y ∧ g = y * dg (τ g) * κ g) ∧
  (∀ y t o, Uni y → transposeInverse₃ o = o → (∀ i, 0 < (t i).val) → τ (y * dg t * o) = t ∧ κ (y * dg t * o) = o) ∧
  (∀ i, IsSmoothOnRealGroup fun g => (Real.log (τ g i).val : ℂ)) ∧ ∀ a b, IsSmoothOnRealGroup fun g => ((κ g).val a b : ℂ)
def St_ext : Prop := ∀ (n : ℕ) (c : ℕ → ℕ × ℂ), (Bd c → IsModerateCharacterFamily fun i => realQuasiCharacter₂ (c i)) ∧ (Submodule.span ℂ (SmoothRealPrincipalSeries n c) : Set _) = SmoothRealPrincipalSeries n c ∧
  (∀ f ∈ SmoothRealPrincipalSeries n c, HasDiagonalSignType (fun i => (c i).1) f) ∧ ∀ P : Pol n, HasDiagonalSignType (fun i => (c i).1) (fun o => evM P o.val) →
    ∃ f ∈ SmoothRealPrincipalSeries n c, ∀ o, transposeInverse₃ o = o → f o = evM P o.val
def OrthogonalReproducingKernel₂ : Prop := ∀ (n d : ℕ) (ε : ℕ → ℕ) ν, IsHaarProbabilityOn (OO n) ν → ∃ Q : Pol n, HasDiagonalSignType ε (fun o => evM Q o.val) ∧ ∀ P : Pol n, P.totalDegree ≤ d →
  ∫ κ, evM Q κ.val * evM P κ.val ∂ν = ∑ e : Fin n → Bool, (∏ i : Fin n, (if e i then -1 else 1 : ℂ) ^ ε i) *
    evM P (diagonal fun i => if e i then -1 else 1)
def OrthogonalPolynomialVectorsSpan : Prop := ∀ (n : ℕ) (c : ℕ → ℕ × ℂ), Bd c → (Submodule.span ℂ (OrthogonalPolynomialVectors n c) : Set _) = OrthogonalPolynomialVectors n c ∧
  Src OO PolynomialGaussianFunctions (fun i => realQuasiCharacter₂ (c i)) (Submodule.span ℂ (OrthogonalPolynomialVectors n c))
def St_gm : Prop := ∀ (ι : Type) [Fintype ι] (R : MvPolynomial ι ℂ) (ε : ι → ℕ) (u : ι → ℂ), (∀ x, 0 < (u x).re) →
  ∫ b : ι → ℝ, MvPolynomial.eval (fun x => (b x : ℂ)) R * ∏ x, ((SignType.sign (b x) : ℝ) : ℂ) ^ ε x *
    exp ((u x - 1) * Real.log |b x|) * Real.exp (-Real.pi * b x ^ 2) =
  ∑ J ∈ R.support, R.coeff J * ∏ x, if Even (ε x + J x) then Gammaℝ (u x + J x) else 0
def PolynomialGramSchmidt : Prop := ∀ n p : ℕ, p < n → ∃ (V : Fin n → Fin n → Pol n) (e : Fin n → Fin n → ℕ) (P₀ : Pol n), ∀ κ : GL (Fin n) ℝ, transposeInverse₃ κ = κ →
  ∀ b : Tri n → ℝ, evM P₀ (κ.val * tri b) = (∏ i : Fin n with i.val < p, (b (dgT i) : ℂ)) ^ 2 ∧ ((∀ i : Fin n, p ≤ i.val → b (dgT i) = 0) →
    ∀ i a : Fin n, i.val + 1 < n → evM (V i a) (κ.val * tri b) =
      (∏ j, ((skewDiagonalEntry p (tri b) j : ℝ) : ℂ) ^ (2 * e i j)) * (skewDiagonalEntry p (tri b) i : ℝ) * (κ.val a i : ℝ))
def OrthogonalPolynomialLastRowFree : Prop := ∀ (n : ℕ) (ε : ℕ → ℕ) (P : Pol n), Even (ε (n - 1)) → HasDiagonalSignType ε (fun o => evM P o.val) → ∃ Q : Pol n,
  (∀ o : GL (Fin n) ℝ, transposeInverse₃ o = o → evM Q o.val = evM P o.val) ∧ ∀ d ∈ Q.support, ∀ i : Fin n,
    Even (ε i + ∑ a, d (i, a)) ∧ (i.val + 1 = n → ∀ a, d (i, a) = 0)
def St_lead : Prop := ∀ (ι : Type) [Fintype ι] (D J : Finset ι) (ε : ι → ℕ) (z : ι → ℂ) (s₀ : ℂ) (N : ℕ) (d₀ : ι → ℕ), J ⊆ D →
  (∀ x ∈ J, ε x = 0 ∧ z x = -s₀ ∧ d₀ x = 0) → (∀ x ∈ D \ J, 0 < (s₀ + z x).re + 2 * N) → (∀ x, Even (ε x + d₀ x)) →
  ∃ a, Differentiable ℂ a ∧ ∀ (R R' : MvPolynomial ι ℂ) (c : ℂ), R' = R * ∏ x ∈ D \ J, MvPolynomial.X x ^ (2 * N) →
    (∀ b : ι → ℝ, (∀ x ∈ J, b x = 0) → MvPolynomial.eval (fun x => (b x : ℂ)) R = c * ∏ x, (b x : ℂ) ^ d₀ x) →
    ∃ E, Differentiable ℂ E ∧ E s₀ = c ∧ ∀ s : ℂ, (∀ x ∈ D, 0 < (s + z x).re) → (s - s₀) ^ J.card * (a s * ∑ d ∈ R'.support, R'.coeff d *
      ∏ x, if Even (ε x + d x) then Gammaℝ ((if x ∈ D then s + z x else 1) + d x) else 0) = E s
def RealPrincipalSeriesLeadingTerm : Prop := ∀ (n m : ℕ) (c : ℕ → ℕ × ℂ) (s₀ : ℂ), 0 < m → m ≤ n → (∀ i, n - m ≤ i → i < n → c i = (0, -s₀)) →
  ∀ p ∈ OrthogonalPolynomialVectors n c, IsZetaLeadingTerm volume OO PolynomialGaussianFunctions (fun i => realQuasiCharacter₂ (c i)) s₀ m p
def DifferentiationUnderIntegralGL : Prop := ∀ (n : ℕ) (X : Type) [MeasurableSpace X] (μ : Measure X) (F : X → GL (Fin n) ℝ → ℂ), (∀ x, IsSmoothOnRealGroup (F x)) →
  (∀ w g, AEStronglyMeasurable (fun x => wd w (F x) g) μ) →
  (∀ w (C : ℝ), ∃ b, Integrable b μ ∧ ∀ x g, HasEntriesBoundedBy C g → ‖wd w (F x) g‖ ≤ b x) →
  IsSmoothOnRealGroup (fun g => ∫ x, F x g ∂μ) ∧ ∀ w g, wd w (fun g => ∫ x, F x g ∂μ) g = ∫ x, wd w (F x) g ∂μ
def ContinuousFunctionalCoefficients : Prop := ∀ (n : ℕ) c (l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ), Bd c → IsBoundedByDerivativesOnOrthogonal (SmoothRealPrincipalSeries n c) l → ∀ f ∈ SmoothRealPrincipalSeries n c,
  Continuous (fun g : GL (Fin n) ℝ => l fun x => f (x * g)) ∧ ∀ f' β, Cpt β → Cnv volume (MonoidHom.id _) β f f' → f' ∈ SmoothRealPrincipalSeries n c ∧
    Cnv volume (MonoidHom.id _) β (fun g => l fun x => f (x * g)) fun g => l fun x => f' (x * g)
def ConvolutionDerivativeBound : Prop := ∀ (n : ℕ) c (β : Mx n ℝ → ℂ) (N : ℕ), Bd c → Cpt β → ContDiff ℝ (⊤ : ℕ∞) β → ∃ A : ℝ, ∀ f ∈ SmoothRealPrincipalSeries n c, ∀ f' (B : ℝ),
  Cnv volume (MonoidHom.id _) β f f' → HasOrthogonalDerivativeBound 0 f B → HasOrthogonalDerivativeBound N f' (A * B)
def St_den : Prop := ∀ (n : ℕ) c (l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ), Bd c → IsBoundedByDerivativesOnOrthogonal (SmoothRealPrincipalSeries n c) l → (∃ f ∈ SmoothRealPrincipalSeries n c, l f ≠ 0) →
  ∃ p ∈ OrthogonalPolynomialVectors n c, ∃ g : GL (Fin n) ℝ, l (fun x => p (x * g)) ≠ 0
def InnerIntegralDecay : Prop := ∀ (n l r M : ℕ) F, 0 < l → l < n → Bump l F → ∃ A : ℝ, ∀ (Φ : GL (Fin n) ℝ → ℂ) B, IsSmoothOnRealGroup Φ → HasDerivativeGrowthBound r M B Φ →
  ∀ x y g (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖inn l F Φ x y g‖ * (1 + ‖y‖) ^ M ≤ A * B * C ^ (r + 2 * M) * (1 + ‖x‖) ^ r
def OscillatoryIntegralModerateGrowth : Prop := ∀ (n l r : ℕ) F, 0 < l → l < n → Bump l F → ∃ (r' M : ℕ) (A : ℝ), ∀ Φ : GL (Fin n) ℝ → ℂ, HasUniformModerateGrowth₂ r Φ →
  (∀ g, Integrable fun x => inn l F Φ x x g) ∧ HasUniformModerateGrowth₂ r' (osc l F Φ) ∧ (∀ w, wd w (osc l F Φ) = osc l F (wd w Φ)) ∧
  (∀ N B, HasDerivativeGrowthBound r (N + M) B Φ → HasDerivativeGrowthBound r' N (A * B) (osc l F Φ)) ∧ ∀ y, HasUniformModerateGrowth₂ r fun g : GL (Fin n) ℝ => Φ (g * y)
def OscillatoryIntegralEquivariance : Prop := ∀ (n l r : ℕ) F (Φ : GL (Fin n) ℝ → ℂ), 0 < l → l < n → Bump l F → HasUniformModerateGrowth₂ r Φ → Eqz (l + 1) Φ → Eqz l (osc l F Φ)
def LongElementTranslateInvariance : Prop := ∀ (n : ℕ) c, Bd c → Inv (SmoothRealPrincipalSeries n c) n fun f g => f (wl n * g)
def WhittakerInductionStep : Prop := ∀ (n l : ℕ) c T, Bd c → 0 < l → l < n → Inv (SmoothRealPrincipalSeries n c) (l + 1) T → ∃ F, Inv (SmoothRealPrincipalSeries n c) l fun f => osc l F (T f)
def St_bump : Prop := ∀ (n : ℕ) c, Bd c → ∃ f ∈ SmoothRealPrincipalSeries n c, HasBoundedCellSupport 0 f ∧ f (wl n) = 1 ∧
  ∀ z, Uni z → 0 ≤ (exp (-(2 * Real.pi * I * (sup 0 z : ℝ))) * f (wl n * z)).re
def ExistsRealWhittakerFunctional : Prop := ∀ (n : ℕ) c, Bd c → ∃ l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ, IsBoundedByDerivativesOnOrthogonal (SmoothRealPrincipalSeries n c) l ∧
  (∀ f ∈ SmoothRealPrincipalSeries n c, ∀ y, Uni y → l (fun x => f (x * y)) = exp (2 * Real.pi * I * (sup 0 y : ℝ)) * l f) ∧ ∃ f ∈ SmoothRealPrincipalSeries n c, l f ≠ 0

end GeneralLinearForms.GodementJacquet
