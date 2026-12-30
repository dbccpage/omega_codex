import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.Pullback
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.Z
section tools
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def face {n : ℕ} (j : Fin (n + 2)) (t : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (Fin.cons (1 - ∑ i, t i) t) (fun k => Fin.insertNth k 0 t) j
def simplexFormIntegral {n : ℕ} (β : E → E [⋀^Fin n]→L[ℝ] ℂ) (c : (Fin n → ℝ) → E) : ℂ :=
  ∫ t in Setup.simp n, β (c t) fun i => fderiv ℝ c t (Pi.single i 1)
def prism {n : ℕ} (β : E → E [⋀^Fin (n + 1)]→L[ℝ] ℂ) (h : ℝ × (Fin n → ℝ) → E) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ t in Setup.simp n,
    β (h (s, t)) (Fin.cons (fderiv ℝ h (s, t) (1, 0)) fun i => fderiv ℝ h (s, t) (0, Pi.single i 1))
def vert (n i : ℕ) : Fin n → ℝ := fun k => if k.val + 1 = i then 1 else 0
def shuffleSimplex (q q' : ℕ) (A : Finset ℕ) (u : Fin (q + q') → ℝ) : (Fin q → ℝ) × (Fin q' → ℝ) := ∑ k : Fin (q + q'),
  u k • (vert q (A.filter (· < k.val + 1)).card, vert q' (k.val + 1 - (A.filter (· < k.val + 1)).card))
end tools
def ForallFiniteDimensionalSets (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], Set E → Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (O : Set E), IsOpen O → P E O
def StS : Prop := ForallFiniteDimensionalSets fun E _ _ O => ∀ n (β : E → E [⋀^Fin n]→L[ℝ] ℂ) (c : (Fin (n + 1) → ℝ) → E), ContDiffOn ℝ ∞ β O →
  (∀ t ∈ Setup.simp (n + 1), ContDiffAt ℝ ∞ c t ∧ c t ∈ O) →
  simplexFormIntegral (extDeriv β) c = ∑ j : Fin (n + 2), (-1) ^ j.val * simplexFormIntegral β (c ∘ face j)
def HomInv : Prop := ForallFiniteDimensionalSets fun E _ _ O => (∀ n (β : E → E [⋀^Fin (n + 1)]→L[ℝ] ℂ) (h : ℝ × (Fin (n + 1) → ℝ) → E),
    ContDiffOn ℝ ∞ β O → (∀ x ∈ O, extDeriv β x = 0) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Setup.simp (n + 1), ContDiffAt ℝ ∞ h (s, t) ∧ h (s, t) ∈ O) →
    simplexFormIntegral β (fun t => h (1, t)) - simplexFormIntegral β (fun t => h (0, t)) =
      ∑ j : Fin (n + 2), (-1) ^ j.val * prism β fun z => h (z.1, face j z.2))
def Tri : Prop := ForallFiniteDimensionalSets fun E _ _ O => ∀ q q' (β : E → E [⋀^Fin (q + q')]→L[ℝ] ℂ) (c : (Fin q → ℝ) × (Fin q' → ℝ) → E),
  ContinuousOn β O → (∀ t ∈ Setup.simp q, ∀ t' ∈ Setup.simp q', ContDiffAt ℝ ∞ c (t, t') ∧ c (t, t') ∈ O) →
  ∫ t in Setup.simp q, ∫ t' in Setup.simp q', β (c (t, t')) (Fin.append (fun i => fderiv ℝ c (t, t') (Pi.single i 1, 0))
      fun i => fderiv ℝ c (t, t') (0, Pi.single i 1)) =
    ∑ A ∈ Finset.powersetCard q (Finset.range (q + q')),
      (-1) ^ ((Finset.range (q + q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card * simplexFormIntegral β (c ∘ shuffleSimplex q q' A)
def DominatedParametricIntegralSmooth : Prop := ForallFiniteDimensionalSets fun E _ _ O => ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (α : Type)
  [MeasurableSpace α] (μ : Measure α) (f : E → α → F), (∀ᵐ a ∂μ, ContDiffOn ℝ ∞ (f · a) O) →
  (∀ x ∈ O, AEStronglyMeasurable (f x) μ) → (∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧ ∀ᶠ x in nhds x₀, ∀ᵐ a ∂μ,
    ‖iteratedFDeriv ℝ k (f · a) x‖ ≤ b a) →
  ContDiffOn ℝ ∞ (fun x => ∫ a, f x a ∂μ) O ∧ ∀ x ∈ O, Integrable (fun a => fderiv ℝ (f · a) x) μ ∧
    fderiv ℝ (fun x => ∫ a, f x a ∂μ) x = ∫ a, fderiv ℝ (f · a) x ∂μ
def FDc : Prop := ForallSetups fun K _ _ N X => (∀ dual n (η : X.ValuedDifferentialForm n), X.Closed dual η → ∃ (D : Set X.Z) (C : Set X.H)
    (A : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)), X.IsStrictFundamentalDomain D ∧ IsCompact C ∧ C ⊆ X.cone ∧
    ∀ z ∈ X.slab D, η z.1 z.2.out ≠ 0 → z.1 ∈ C ∧ z.2 ∈ A) ∧
  ∀ D D' (F : X.Z → ℂ), X.IsStrictFundamentalDomain D → X.IsStrictFundamentalDomain D' → AEStronglyMeasurable F (X.μ.restrict {z | z.1 ∈ X.cone}) →
    (∀ g, ∀ z : X.Z, z.1 ∈ X.cone → ((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ) * F (X.act g z.1, iK K N g • z.2) = F z) →
    (IntegrableOn F D X.μ → IntegrableOn F D' X.μ) ∧ ∫ z in D, F z ∂X.μ = ∫ z in D', F z ∂X.μ
def DifferentialFormLemmas : Prop := StS ∧ HomInv ∧ Tri ∧ DominatedParametricIntegralSmooth ∧ FDc
def FundamentalDomainOfQuotient : Prop := S0 → QuotientUnfoldingLintegral → FDc
def Setup.sz {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (x : X.H) : ℝ :=
  1 + ‖x‖ + ∑ σ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖
def EtaGr : Prop := ForallSetups fun _ _ _ _ X => ∀ n k : ℕ, ∃ M : ℕ, ∀ dual (η : X.ValuedDifferentialForm n), X.Closed dual η → ∀ a, ∃ C : ℝ,
  ∀ x ∈ X.cone, ‖iteratedFDeriv ℝ k (η · a) x‖ ≤ C * X.sz x ^ M
def GamInt : Prop := ForallSetups fun _ _ _ _ X => ∀ M : ℕ, ∃ r : ℝ, ∀ t c : ℝ, r < t → 0 < c →
  IntegrableOn (fun x => X.sz x ^ M * X.detProduct₂ x ^ t * Real.exp (-c * ∑ σ, ∑ i, x σ i i)) X.cone
def HomotopyFormulaOfGrowth : Prop := DifferentialFormLemmas → EtaGr → GamInt → S3b
def KernelIntegralPropertyOfGrowth : Prop := DifferentialFormLemmas → EtaGr → GamInt → S3a
def LinearConeReplacementOfFormLemmas : Prop := DifferentialFormLemmas → LinearConeReplacementOfHasSum
section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def IsKernelIntegralForm (X : Setup K N) (D : Set X.Z) (φ : Setup.Test (K := K) (N := N)) (η om : X.ValuedDifferentialForm X.q) : Prop :=
  ∀ x ∈ X.cone, ∀ a v, om x a v = ∫ z in D,
    (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ • ∑' l : GL (Fin N) K,
      (φ (a⁻¹ * iK K N l * z.2.out).val * cexp (-∑ σ : X.Φ, (X.u x z.1 l σ * l.val.map σ.1).trace)) •
      ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
        let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x z.1 l (w (.inl i)) j.1 j.2.1 j.2.2).det) •
          X.Q x z.1 l *ᵥ η z.1 z.2.out fun i => (w (.inr i)).2 ∂X.μ
def OmN : Prop := DifferentialFormLemmas → T1a → ThetaDecayAtZero → T2 → PullbackHasSum → Quo → QuotientUnfoldingLintegral → StY → S1 →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N), ∃ ε : ℤˣ, ∀ X : Setup K N, Fix X X₀ →
    ∀ D η' η φ, X.IsStrictFundamentalDomain D → X.Closed true η' → X.Closed false η → X.IsTest φ →
      ∃ om, IsKernelIntegralForm X D φ η om ∧ X.Closed0 false om ∧ X.ZetaIntegral D φ η' η 0 = ((ε : ℤ) : ℂ) * X.pair D η' om
def BeN : Prop := DifferentialFormLemmas → T1a → ThetaDecayAtZero → T2 → PullbackHasSum → Quo → QuotientUnfoldingLintegral → StY → S1 →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) b₀', ∃ ε : ℤˣ,
    ∀ (X : Setup K N) b, Fix X X₀ → HEq b (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) →
    ∀ D η om φ, X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → IsKernelIntegralForm X D φ η om → X.Closed0 false om →
    ∀ z', X.Cycle true z' → ∃ β, X.Closed0 true β ∧ X.simplexChainIntegral om z' = X.pair D β η ∧
      ∀ z, X.Cycle false z → X.simplexChainIntegral β z = ((ε : ℤ) : ℂ) * X.productChainIntegral b φ z' z
end
def DualCycleIntegralOfFormLemmas : Prop := DifferentialFormLemmas → OmN → BeN → DualCycleIntegralOfHasSum
end ArtinGalois.Z
