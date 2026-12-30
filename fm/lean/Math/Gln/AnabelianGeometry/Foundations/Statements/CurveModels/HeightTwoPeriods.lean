import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime]
def IntegerSubring₃ (k : FinitePadicSubfield l) : Subring ℂ_[l] := Subring.closure {c | c ∈ k.1 ∧ ‖c‖ ≤ 1}
structure HeightTwoPeriodRing (k : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] where
  al : k.1 →+* R
  ac : Au l → R →+* R
  Φ : R →+* R
  θ : R →+* ℂ_[l]
  s : ℂ_[l] → R
  A : Subring R
  R₀ : Subring R
  φ : R₀ →+* R₀
  X : R
  u : Au l → R
  b : ℂ_[l]
  ul : IsCompleteUltrametricRing R ∧ 0 < f ∧ (l : ℝ)⁻¹ ≤ ρ ∧ ρ < 1 ∧ IsClosed (A : Set R) ∧ IsClosed (R₀ : Set R) ∧ IsApproximateHom s ρ ∧ b ≠ 0 ∧ Set.InjOn Φ A
  cs : ∀ c : k.1, θ (al c) = c ∧ Φ (al c) = al c ∧ (∀ y, ‖al c * y‖ = ‖(c : ℂ_[l])‖ * ‖y‖) ∧ (‖(c : ℂ_[l])‖ < 1 → ‖(c : ℂ_[l])‖ ≤ ρ) ∧
    (‖(c : ℂ_[l])‖ ≤ 1 → al c ∈ A ∧ ‖s c - al c‖ ≤ ρ ∧ ‖(c : ℂ_[l]) ^ l ^ (2 * f) - c‖ ≤ ρ) ∧
    ((c ^ l ^ 2 = c ∨ ∃ d : ℚ_[l], c = algebraMap _ _ d) → ∃ h : al c ∈ R₀, φ ⟨_, h⟩ = ⟨_, h⟩)
  li : ∀ z, ‖z‖ ≤ 1 → θ (s z) = z ∧ s z ∈ A ∧ ∃ h : s z ∈ R₀, (φ ⟨_, h⟩ : R) = s z ^ l ^ 2
  nm : (∀ y, ‖θ y‖ ≤ ‖y‖ ∧ ‖Φ y‖ ≤ ‖y‖ ∧ (y ∈ A → Φ y ∈ A) ∧ (X * y = 0 → y = 0) ∧ (θ y = 0 ↔ X ∣ y) ∧ ((∀ i, X ^ i ∣ Φ y) → Φ y = 0)) ∧
    ∀ y : R₀, ‖φ y‖ ≤ ‖y‖ ∧ Φ y = (φ^[f] y : R₀)
  ga : ∀ σ, IsIsometryFixingField k σ → ac σ X = u σ * X ∧ θ (u σ) * σ b = chi σ * b ∧ (∀ c, ac σ (al c) = al c) ∧ (∀ z, ‖z‖ ≤ 1 → ‖ac σ (s z) - s (σ z)‖ ≤ ρ) ∧
    ∀ y, θ (ac σ y) = σ (θ y) ∧ ‖ac σ y‖ ≤ ‖y‖ ∧ Φ (ac σ y) = ac σ (Φ y)
  dz : ∀ (I n : Type) [Fintype I] (y : I → n → R₀) (ε : ℤˣ), (∀ i a, φ (y i a) = (ε : ℤ) • l • y i a) →
    (∀ c : I → ℚ_[l], (∀ a, ∑ i, al (algebraMap _ _ (c i)) * y i a = 0) → c = 0) →
    ∃ J : Finset I, Fintype.card I ≤ 2 * J.card ∧ ∀ c : I → k.1, (∀ a, ∑ i ∈ J, al (c i) * y i a = 0) → ∀ i ∈ J, c i = 0
variable {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) {M : Type} [AddCommGroup M] [Module ℚ_[l] M]
def HeightTwoPeriodRing.IsPeriod₂ (g : Au l → M →ₗ[ℚ_[l]] M) (w : M →+ R) : Prop := ∀ x, w x ∈ P.Φ.range ∧
  (∀ c : ℚ_[l], w (c • x) = P.al (algebraMap _ _ c) * w x) ∧ ∀ σ, IsIsometryFixingField k σ → w (g σ x) = P.ac σ (w x)
def HeightTwoPeriodRing.PeriodsIndependent {I : Type} [Fintype I] (w : I → M →+ R) : Prop := ∀ c : I → k.1, (∀ x, ∑ i, P.al (c i) * w i x = 0) → c = 0
variable {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
structure Cv (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] where
  g : Au l → C.toCe.Z l →ₗ[ℚ_[l]] C.toCe.Z l
  π : C.toCe.Z l ≃ₗ[ℚ_[l]] C.toCe.Z l
  L : C.toCe.Q → K
  lg : PolarIndex r → C.toCe.Z l →+ R
  md : C.ι = (IntegerSubring₃ k).subtype ∧ C.toCe.IsFilteredModule l ∧ C.toCe.Lo l L ∧ C.LiftsCoefficientMap C (· ^ l ^ (2 * f)) ρ π.toLinearMap.toAddMonoidHom ∧
    ∀ σ, IsIsometryFixingField k σ → C.LiftsCoefficientMap C σ ρ (g σ).toAddMonoidHom
  pe : ∀ p, P.IsPeriod₂ g (lg p) ∧ ∀ x, lg p (π x) = P.Φ (lg p x) ∧ P.θ (lg p x) = po (C.co (L (C.toCe.at x 0))) p ∧
    Tendsto (fun n => P.Φ^[n] (lg p x)) atTop (nhds 0)
  hat : ∃ (K' : Type) (_ : NormedCommRing K') (C' : PolarGapLaurentChart D R K') (ψ : _) (L' : _), (∀ c (h : c.1 ∈ k.1), C'.ι c = P.al ⟨c, h⟩) ∧
    C.LiftsCoefficientMap C' P.s ρ ψ ∧ C'.toCe.Lo l L' ∧ ∀ p x, lg p x = po (C'.co (L' (C'.toCe.at (l := l) (ψ x) 0))) p
def IsInertiaElement₄ (k : FinitePadicSubfield l) (σ : Au l) : Prop := IsIsometryFixingField k σ ∧ ∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1
end D
def P1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → IsClosed (D.A : Set R) ∧ Set.InjOn D.Φ D.A ∧ ∃ ν : RingSeminorm R, IsNonarchimedean ν ∧
  (∀ b, ν (te b) = ‖sh b‖) ∧ ∀ y, ‖(ϖ : ℂ_[l])‖ * ‖y‖ ≤ ν y ∧ ν y ≤ ‖y‖ ∧ (∀ c, ν (D.al c * y) = ‖(c : ℂ_[l])‖ * ν y) ∧ ∀ n > 0, ν (y ^ n) = ν y ^ n
def P2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ X u, D.IsTeichmullerThetaPair te θ → D.PeriodLimitHypotheses θ X u → ∃ b ≠ (0 : ℂ_[l]), ∀ σ, IsIsometryFixingField k σ → θ (u σ) * σ b = chi σ * b
def P3 : Prop := ∀ (l e : ℕ) [Fact l.Prime] (B : Type) [Field B] (O : ValuationSubring B) (sh : B →*₀ ℂ_[l]) (k : FinitePadicSubfield l) (ϖ : k.1) (q : ℕ) (R : Type)
    [NormedCommRing R] (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) te θ (R₀ : Subring R), D.IsTeichmullerThetaPair te θ → ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹ →
  R₀ = (Subring.closure (insert (D.al (l : k.1)⁻¹) (Set.range fun b => (te b : R)))).topologicalClosure →
  (∀ y : Fin e → R₀, ∑ i : Fin e, D.al ϖ ^ (i : ℕ) * y i = 0 → y = 0) ∧
    ∃ φ : R₀ →+* R₀, Continuous φ ∧ ∀ b (h : (te b : R) ∈ R₀), (φ ⟨_, h⟩ : R) = te b ^ l
def P4 : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ϖ, HilbertFormsHodgeTate.IsUniformizerWithResiduePower k ϖ (l ^ (2 * f)) → ∃ (R : Type) (_ : NormedCommRing R), Nonempty (HeightTwoPeriodRing k ‖(ϖ : ℂ_[l])‖ f R)
def Bd : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ρ (R M I : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) [AddCommGroup M] [Module ℚ_[l] M]
    [FiniteDimensional ℚ_[l] M] [Fintype I] g (w : I → M →+ R), (∀ σ, IsIsometryFixingField k σ → Function.Bijective (g σ)) → (∀ i, P.IsPeriod₂ g (w i)) → P.PeriodsIndependent w →
  Fintype.card I ≤ Module.finrank ℚ_[l] M ∧ ∀ d : ℕ, Fintype.card I = Module.finrank ℚ_[l] M →
    (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g σ)) = chi σ ^ d) →
    Fintype.card I ≤ d + Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun i x => P.θ (w i x))) ∧
    ∀ (J : Type) [Fintype J] (w' : J → M →+ R), (∀ j, P.IsPeriod₂ g (w' j) ∧ ∀ x, P.θ (w' j x) = 0) → P.PeriodsIndependent w' → Fintype.card J ≤ d
def PeriodRangeStatement : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ρ (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) (w : R), w ∈ P.Φ.range →
  (HoldsOnOpenSubgroup₂ fun σ => P.ac σ w = w) → Tendsto (fun n => P.Φ^[n] w) atTop (nhds 0) → w = 0
def C1 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ρ (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R) (D : PolarGapData r (IntegerSubring₃ k)),
  ∃ (K : Type) (_ : NormedCommRing K) (C : PolarGapLaurentChart D ℂ_[l] K) (_ : Module ℚ_[l] (C.toCe.Z l)), Nonempty (Cv P C)
def C2 : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ρ (R K : Type) [NormedCommRing R] [NormedCommRing K] (P : HeightTwoPeriodRing k ρ f R) (D : PolarGapData r (IntegerSubring₃ k))
    (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) x, ((HoldsOnOpenSubgroup₂ fun σ => IsInertiaElement₄ k σ → V.g σ x = x) → x = 0) ∧
  ((∀ n, ∃ δ < (1 : ℝ), ∀ y ∈ C.toCe.G 1, l ^ n • y = 0 → y ∈ C.toCe.G δ) → (∀ p, V.lg p x = 0) → x = 0)
def C3 : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ρ (R K M I : Type) [NormedCommRing R] [NormedCommRing K] (P : HeightTwoPeriodRing k ρ f R) (D : PolarGapData 0 (IntegerSubring₃ k))
    (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) (lam : ℂ_[l]) (ε : ℤˣ) [AddCommGroup M] [Module ℚ_[l] M] [Fintype I]
    (j : I → M →ₗ[ℚ_[l]] C.toCe.Z l), D.Γ = {(0, 0)} → lam ∈ k.1 → lam ^ l ^ 2 = lam → (∀ p i, (D.a p 0 i : ℂ_[l]) ∈ Subring.closure {lam}) →
  C.LiftsCoefficientMap C (· ^ l ^ 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id (C.toCe.Z l)) → LinearIndependent ℚ_[l] j →
  (∀ x, V.π x = ((ε : ℤ) * l) ^ f • x) ∧ ∃ J : Finset I, Fintype.card I ≤ 2 * J.card ∧ P.PeriodsIndependent fun i : J => (V.lg (0, 0)).comp (j i).toAddMonoidHom
end PadicSections.G.LocalCurveModels
