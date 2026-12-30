import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc glL)
def LeftKFiniteKernelExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (χ : Fin n → 𝕜 → ℂ) (f h₁ h₂ : Fn 𝕜 n), (∀ a, IsQuasiCharacter₂ (χ a)) → Continuous f → Eqv χ f →
  Continuous h₁ → Continuous h₂ → h₁ 1 ≠ 0 → h₂ 1 ≠ 0 → ∃ κ : Fn 𝕜 n, Cc κ ∧ RightConvolution₅ κ h₁ 1 ≠ 0 ∧ RightConvolution₅ κ h₂ 1 ≠ 0 ∧ RightConvolution₅ κ f ∈ AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ χ
def LocalConvolutionProperties : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (κ : Fn 𝕜 n), Cc κ → (∀ W, Continuous W → Continuous (RightConvolution₅ κ W)) ∧
  ∀ a : Fn 𝕜 n, Cc a → ∃ κ' : Fn 𝕜 n, Cc κ' ∧ ∀ W, Continuous W → RightConvolution₅ a (RightConvolution₅ κ W) = RightConvolution₅ κ' W
open RankinSelbergTheory in
def TensorKernelsAndBumps : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (ν : Measure (ArchimedeanGL₃ K m)), ν.IsHaarMeasure →
  (∃ c : ℂ, c ≠ 0 ∧ ∀ (κ F : RP K → Fn ℝ m) (κ' F' : CP K → Fn ℂ m) g, (∀ w, Continuous (κ w) ∧ Continuous (F w)) →
    (∀ w, Continuous (κ' w) ∧ Continuous (F' w)) →
    ArchimedeanWhittakerTheory.RightConvolution₃ ν (archimedeanPureTensor κ κ') (archimedeanPureTensor F F') g = c * archimedeanPureTensor (fun w => RightConvolution₅ (κ w) (F w)) (fun w => RightConvolution₅ (κ' w) (F' w)) g) ∧
  ∀ (E : SymplecticTransfer.URep (ArchimedeanGL₃ K m)) (x : E.E) (h : RP K → Fn ℝ m) (h' : CP K → Fn ℂ m), x ≠ 0 → (∀ w, Continuous (h w) ∧ h w 1 ≠ 0) →
    (∀ w, Continuous (h' w) ∧ h' w 1 ≠ 0) → ∃ (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (κ : RP K → Fn ℝ m) (κ' : CP K → Fn ℂ m), (glL (RP K) (CP K) m).Test a ∧
      (∀ y, a (rI y) = archimedeanPureTensor κ κ' y) ∧ (∀ w, Cc (κ w) ∧ RightConvolution₅ (κ w) (h w) 1 ≠ 0) ∧ (∀ w, Cc (κ' w) ∧ RightConvolution₅ (κ' w) (h' w) 1 ≠ 0) ∧
      ∫ g, a (rI g) • E.ρ g x ∂ν ≠ 0
def upS {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (κ f : Fn 𝕜 n) : Fn 𝕜 n := RightConvolution₅ κ fun y => f (SymplecticTransfer.Jn n 𝕜 * y)
open RankinSelbergTheory in
def KernelIdentityOnLine : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (CR : CF ℝ) (eR : ℕ → CR.I) (CC : CF ℂ) (eC : ℤ → CC.I)
  (e : RP K → Fin (n + 1) → ℕ) (l : CP K → Fin (n + 1) → ℤ) (μ : ArchimedeanWhittakerTheory.Par K (n + 1)) (dR : RP K → Fin (n + 1) → ℝ) (dC : CP K → Fin (n + 1) → ℝ)
  (fR VR : RP K → ℂ → Fn ℝ (n + 1)) (fC VC : CP K → ℂ → Fn ℂ (n + 1)) (κR : RP K → Fn ℝ (n + 1)) (κC : CP K → Fn ℂ (n + 1))
  (ν : Measure (ArchimedeanGL₃ K (n + 1))) (a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ) (kr : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ) (Fk : ArchimedeanGL₃ K n → ℂ) (F₀ : ArchimedeanWhittakerTheory.ArchimedeanMaximalCompact K (n + 1) → ℂ),
  (∀ i u, CR.ch (eR i) u = chR i u) → (∀ i u, CC.ch (eC i) u = chC i u) → ν.IsHaarMeasure →
  (∀ v, StrictAnti (dR v) ∧ WhittakerPairFamily₂ CR false (fun i => (eR (e v i), μ.1 v i)) (dR v) (fR v) (VR v) ∧ Cc (κR v)) →
  (∀ v, StrictAnti (dC v) ∧ WhittakerPairFamily₂ CC false (fun i => (eC (l v i), μ.2 v i)) (dC v) (fC v) (VC v) ∧ Cc (κC v)) →
  (glL (RP K) (CP K) (n + 1)).Test a → Measurable (Function.uncurry kr) →
  (∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖kr g x‖ * ArchimedeanWhittakerTheory.ht x ^ r) ν ∧ ∫ x, ‖kr g x‖ * ArchimedeanWhittakerTheory.ht x ^ r ∂ν ≤ C * ArchimedeanWhittakerTheory.ht g ^ N) →
  (∀ W, Continuous W → ArchimedeanWhittakerTheory.IsPolynomiallyBounded W → ArchimedeanWhittakerTheory.IsArchimedeanUnipotentEquivariant false W → ∀ g h,
    ArchimedeanWhittakerTheory.RightConvolution₃ ν (kr g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * ArchimedeanWhittakerTheory.RightConvolution₃ ν (fun x => a (rI x)) W g) → Continuous F₀ → ∀ g g',
  (∫ x, kr g x * ArchimedeanWhittakerTheory.ArchimedeanHeightBounds.cF F₀ (archimedeanPureTensor (fun v => upS (κR v) (fR v 0)) fun v => upS (κC v) (fC v 0)) x ∂ν) *
      ArchimedeanWhittakerTheory.RightConvolution₃ ν (fun x => a (rI x)) (archimedeanPureTensor (fun v => RightConvolution₅ (κR v) (VR v 0)) fun v => RightConvolution₅ (κC v) (VC v 0)) g' =
    (∫ x, kr g' x * ArchimedeanWhittakerTheory.ArchimedeanHeightBounds.cF F₀ (archimedeanPureTensor (fun v => upS (κR v) (fR v 0)) fun v => upS (κC v) (fC v 0)) x ∂ν) *
      ArchimedeanWhittakerTheory.RightConvolution₃ ν (fun x => a (rI x)) (archimedeanPureTensor (fun v => RightConvolution₅ (κR v) (VR v 0)) fun v => RightConvolution₅ (κC v) (VC v 0)) g
open RankinSelbergTheory ArchimedeanWhittakerTheory.R CyclicBaseChange.C in
def LinkB (b : Bool) : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (CR : CF ℝ) (eR : ℕ → CR.I)
  (CC : CF ℂ) (eC : ℤ → CC.I), 0 < n → π.Unitary → (∀ i u, CR.ch (eR i) u = chR i u) → (∀ i u, CC.ch (eC i) u = chC i u) →
  ∃ (e : RP K → Fin n → ℕ) (l : CP K → Fin n → ℤ) (k : RP K → Fin n → ℕ) (c : ArchimedeanWhittakerTheory.Par K n), IsDiscreteSeriesBlockData k ∧ BlockParityCondition e k ∧ Ord k c ∧ HasSmallRealParts (1 / 2) k c ∧
    (∀ v, π.parR v = blockRealParameter (e v) (k v) (c.1 v)) ∧ (∀ v, π.parC v = prC (l v) (c.2 v)) ∧
    ∀ (dR : RP K → Fin n → ℝ) (𝒞R : RP K → Submodule ℂ ((ℂ → Fn ℝ n) × (ℂ → Fn ℝ n))) (lamR : RP K → Fn ℝ n → LocalHarmonicAnalysis.Lr.G ℝ n → ℂ)
      (dC : CP K → Fin n → ℝ) (𝒞C : CP K → Submodule ℂ ((ℂ → Fn ℂ n) × (ℂ → Fn ℂ n))) (lamC : CP K → Fn ℂ n → LocalHarmonicAnalysis.Lr.G ℂ n → ℂ),
      (∀ v, LocalRelationHypotheses CR b (fun i => (eR (wr (e v) (k v) (c.1 v) i).1, (wr (e v) (k v) (c.1 v) i).2)) (dR v) (𝒞R v) (lamR v)) →
      (∀ v, LocalRelationHypotheses CC b (fun i => (eC (l v i), c.2 v i)) (dC v) (𝒞C v) (lamC v)) →
      ∃ W W', (∀ v, LkO (𝒞R v) (lamR v) (W v)) ∧ (∀ v, LkO (𝒞C v) (lamC v) (W' v)) ∧ Fac b π (archimedeanPureTensor W W')
def SignChangeOfCuspFormRelation : Prop := LinkB false → LinkB true
theorem cuspFormRelation_of_signChange (h : LinkB false) (f : SignChangeOfCuspFormRelation) : LinkT := fun K _ _ n π b => by
  cases b
  exacts [h K n π, f h K n π]
end FontaineMazurTheory.Z
