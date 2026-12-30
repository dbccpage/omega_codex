import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.CasimirOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.ODE.Gronwall
section
open Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
abbrev G (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := GL (Fin n) 𝕜
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
scoped instance (priority := high) gM : MeasurableSpace (G 𝕜 n) := borel _
scoped instance gB : BorelSpace (G 𝕜 n) := ⟨rfl⟩
abbrev MaximalCompactGL (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Subgroup (G 𝕜 n) := UnitaryMaximalCompact 𝕜 (Fin n)
abbrev dk (𝕜 : Type) [RCLike 𝕜] : ℕ := Module.finrank ℝ 𝕜
open Classical in
def hm (S : Subgroup (G 𝕜 n)) : Measure S := if _h : CompactSpace S then Measure.haarMeasure ⊤ else 0
theorem hm_isHaarMeasure (S : Subgroup (G 𝕜 n)) [h : CompactSpace S] : (hm S).IsHaarMeasure := by
  rw [hm, dif_pos h]; infer_instance
theorem isProbabilityMeasure_hm (S : Subgroup (G 𝕜 n)) [h : CompactSpace S] : IsProbabilityMeasure (hm S) := by
  rw [hm, dif_pos h]; exact ⟨Measure.haarMeasure_self⟩
instance : CompactSpace (MaximalCompactGL 𝕜 n) := isCompact_iff_compactSpace.1 Loc.isCompact_unitaryMaximalCompact
def MatrixCoefficientModule (σ : URep (G 𝕜 n)) (a : σ.E) : Submodule ℂ (G 𝕜 n → ℂ) := LinearMap.range (cf σ 1 a)
def dI (g : G 𝕜 n) (a : Fin n) : ℝ := ‖(iwasawa_decomposition₂ g).choose.val a a‖
def ph (ν : Fin n → ℝ) (g : G 𝕜 n) : ℝ := ∏ a, dI g a ^ (dk 𝕜 * (ν a + (rhoB n a).re))
def RowExteriorNorm (i : ℕ) (g : G 𝕜 n) : ℝ := ∏ a : Fin n with i ≤ a.val, dI g a
def Eqv (χ : Fin n → 𝕜 → ℂ) (f : G 𝕜 n → ℂ) : Prop :=
  ∀ b g : G 𝕜 n, b.val.BlockTriangular id → f (b * g) = cB χ b * f g
def EqD (F : G 𝕜 n → ℂ) : Prop := ∀ b g : G 𝕜 n, b.val.BlockTriangular id →
  F (b * g) = (∏ a, (‖b.val a a‖ : ℂ) ^ (2 * (dk 𝕜 : ℂ) * rhoB n a)) * F g
structure IsQuasiCharacter₂ (χ : 𝕜 → ℂ) : Prop where
  one : χ 1 = 1
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → χ (x * y) = χ x * χ y
  sm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ {x | x ≠ 0}
  un : ∀ x, ‖x‖ = 1 → ‖χ x‖ = 1
abbrev LowerLeftBlockIndex (n j : ℕ) := {p : Fin n × Fin n // p.2.val < j ∧ j ≤ p.1.val}
def nM (j : ℕ) (X : LowerLeftBlockIndex n j → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun a b => if h : b.val < j ∧ j ≤ a.val then X ⟨(a, b), h⟩ else 0
theorem nM_mul_nM (j : ℕ) (X Y : LowerLeftBlockIndex n j → 𝕜) : nM j X * nM j Y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  unfold nM; split_ifs with h h' <;> first | omega | simp
def nb (j : ℕ) (X : LowerLeftBlockIndex n j → 𝕜) : G 𝕜 n :=
  ⟨1 + nM j X, 1 - nM j X, by simp [mul_sub, add_mul, nM_mul_nM], by simp [sub_mul, mul_add, nM_mul_nM]⟩
def MemMaximalParabolic (j : ℕ) (g : G 𝕜 n) : Prop := ∀ a b : Fin n, b.val < j → j ≤ a.val → g.val a b = 0
theorem memMaximalParabolic_iff {j : ℕ} {g : G 𝕜 n} : MemMaximalParabolic j g ↔ g.val.BlockTriangular fun a => decide (j ≤ a.val) :=
  ⟨fun h a b e => by
    have := Bool.lt_iff.1 e
    exact h a b (by simpa using this.1) (by simpa using this.2),
   fun h a b h1 h2 => h (Bool.lt_iff.2 ⟨by simpa using h1, by simpa using h2⟩)⟩
def MaximalParabolicSubgroup (𝕜 : Type) [RCLike 𝕜] (n j : ℕ) : Subgroup (G 𝕜 n) where
  carrier := {g | MemMaximalParabolic j g}
  one_mem' := memMaximalParabolic_iff.2 blockTriangular_one
  mul_mem' a b := memMaximalParabolic_iff.2 ((memMaximalParabolic_iff.1 a).mul (memMaximalParabolic_iff.1 b))
  inv_mem' {g} h := memMaximalParabolic_iff.2 (by
    have := g.invertible
    rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular (memMaximalParabolic_iff.1 h))
def MaximalCompactInterLevi (𝕜 : Type) [RCLike 𝕜] (n j : ℕ) : Subgroup (G 𝕜 n) := MaximalCompactGL 𝕜 n ⊓ MaximalParabolicSubgroup 𝕜 n j
theorem isClosed_Pj (j : ℕ) : IsClosed (MaximalParabolicSubgroup 𝕜 n j : Set (G 𝕜 n)) := by
  show IsClosed {g : G 𝕜 n | ∀ a b : Fin n, b.val < j → j ≤ a.val → g.val a b = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const
instance (j : ℕ) : CompactSpace (MaximalCompactInterLevi 𝕜 n j) := isCompact_iff_compactSpace.1 (Loc.isCompact_unitaryMaximalCompact.inter_right (isClosed_Pj j))
abbrev UpperTriangularIndex (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}
def uM (b : UpperTriangularIndex n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := fun a c => if h : a ≤ c then b ⟨(a, c), h⟩ else 0
def IwasawaLebesgueMeasure (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (μ : Measure (Fin n → Fin n → 𝕜)) (β : Measure (UpperTriangularIndex n → 𝕜)),
  μ.IsAddHaarMeasure → β.IsAddHaarMeasure → ∃ c : NNReal, c ≠ 0 ∧ ∀ φ : (Fin n → Fin n → 𝕜) → ENNReal, Measurable φ →
    ∫⁻ x, φ x ∂μ = c * ∫⁻ b, ∫⁻ k : MaximalCompactGL 𝕜 n, ENNReal.ofReal (∏ a : Fin n, ‖b ⟨(a, a), le_rfl⟩‖ ^ (dk 𝕜 * a.val)) *
      φ (uM b * k.1.val : Matrix _ _ 𝕜) ∂hm _ ∂β
def Inv (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (F : G 𝕜 n → ℂ), Continuous F → EqD F → ∀ g,
  ∫ k : MaximalCompactGL 𝕜 n, F (k * g) ∂hm _ = ∫ k : MaximalCompactGL 𝕜 n, F k ∂hm _
def Big (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n j : ℕ), ∀ μ : Measure (LowerLeftBlockIndex n j → 𝕜), μ.IsAddHaarMeasure → ∃ c : ℝ, 0 < c ∧
    ∀ F : G 𝕜 n → ℂ, Continuous F → EqD F →
      Integrable (fun p : (LowerLeftBlockIndex n j → 𝕜) × MaximalCompactInterLevi 𝕜 n j => F (p.2 * nb j p.1)) (μ.prod (hm _)) ∧
      ∫ k : MaximalCompactGL 𝕜 n, F k ∂hm _ = c * ∫ X, ∫ k : MaximalCompactInterLevi 𝕜 n j, F (k * nb j X) ∂hm _ ∂μ
def Ext (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ n : ℕ, (∀ a, SmoothG fun g : G 𝕜 n => (dI g a : ℂ)) ∧
  (∀ b k : G 𝕜 n, b.val.BlockTriangular id → k ∈ MaximalCompactGL 𝕜 n → ∀ a, dI (b * k) a = ‖b.val a a‖) ∧
  (∀ (χ : Fin n → 𝕜 → ℂ) (F : G 𝕜 n → ℂ), (∀ a, IsQuasiCharacter₂ (χ a)) →
    (∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n, F (t * k) = (∏ a, χ a (t.val a a)) * F k) →
    ∃ f, Eqv χ f ∧ (∀ k ∈ MaximalCompactGL 𝕜 n, f k = F k) ∧ (Continuous F → Continuous f) ∧ (SmoothG F →
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : MaximalCompactGL 𝕜 n => fun x : MaximalCompactGL 𝕜 n => F (x * k))) → f ∈ PrincipalSeriesSubmodule₂ χ))
def Mon (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n j i : ℕ) (X : LowerLeftBlockIndex n j → 𝕜) (t : ℝ), 0 ≤ t → t ≤ 1 →
  1 ≤ RowExteriorNorm i (nb j (t • X)) ∧ RowExteriorNorm i (nb j (t • X)) ≤ RowExteriorNorm i (nb j X) ∧ t ^ n * RowExteriorNorm i (nb j X) ≤ RowExteriorNorm i (nb j (t • X)) ∧
  RowExteriorNorm 0 (nb j X) = 1 ∧ 1 + ‖X‖ ^ 2 ≤ RowExteriorNorm j (nb j X) ^ 2
def GK (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n j : ℕ) (μ : Measure (LowerLeftBlockIndex n j → 𝕜)), μ.IsAddHaarMeasure → ∀ ε : ℝ, 0 < ε →
  Integrable (fun p : (LowerLeftBlockIndex n j → 𝕜) × MaximalCompactInterLevi 𝕜 n j => ph (fun a : Fin n => if a.val < j then ε else 0) (p.2.1 * nb j p.1))
    (μ.prod (hm _))
def Psi (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ n j : ℕ,
  ∃ ψ ∈ PrincipalSeriesSubmodule₂ (fun (a : Fin n) (x : 𝕜) => (‖x‖ : ℂ) ^ (-(dk 𝕜 : ℂ) * rhoB n a)),
    (∀ p g, MemMaximalParabolic j p → ψ (p * g) = ψ g) ∧ ∀ X, ψ (nb j X) = ((RowExteriorNorm j (nb j X) ^ 2)⁻¹ : ℝ)
def CasselmanTheoremReal : Prop := ∀ (n : ℕ) (σ : URep (G ℝ n)) (a : σ.E), a ≠ 0 → ∃ (e : Fin n → ℕ) (u : Fin n → ℂ),
  Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i)) (MatrixCoefficientModule σ a)
def CasselmanTheoremComplex : Prop := ∀ (n : ℕ) (σ : URep (G ℂ n)) (a : σ.E), a ≠ 0 → ∃ (k : Fin n → ℤ) (u : Fin n → ℂ),
  Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun i => chC (k i) (u i)) (MatrixCoefficientModule σ a)
def ExR : Prop := ∀ (n : ℕ) (M : Submodule ℂ (G ℝ n → ℂ)) (e : Fin n → ℕ) (u : Fin n → ℂ),
  Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i)) M → ∃ φ, HasRealParameter (MonoidHom.id _) M φ
def ComplexExistenceStatement : Prop := ∀ (n : ℕ) (M : Submodule ℂ (G ℂ n → ℂ)) (k : Fin n → ℤ) (u : Fin n → ℂ),
  Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun i => chC (k i) (u i)) M → ∃ φ, HasComplexParameter (MonoidHom.id _) M φ
def pr (f₀ f : G 𝕜 n → ℂ) (g : G 𝕜 n) : ℂ := ∫ k : MaximalCompactGL 𝕜 n, conj (f₀ k) * f (k * g) ∂hm _
def PrincipalSeriesMatrixCoefficient (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (σ : URep (G 𝕜 n)) (a : σ.E) (χ : Fin n → 𝕜 → ℂ)
  (P : Submodule ℂ (G 𝕜 n → ℂ)) T, a ≠ 0 → (∀ i, IsQuasiCharacter₂ (χ i)) → P ≤ PrincipalSeriesSubmodule₂ χ → IsGK P → IsGKModuleMap (MonoidHom.id _) P (MatrixCoefficientModule σ a) T →
    ∀ u : KFiniteVectorSpace σ, ∃ f₀ ∈ P, ∀ f ∈ P, ∀ w : KFiniteVectorSpace σ, T f = cf σ 1 a w → ∀ g, ⟪u.1, σ.ρ g w.1⟫_ℂ = pr f₀ f g
def Brk (ν : Fin n → ℝ) (j : ℕ) : Prop := j ≤ n ∧ ∀ a b : Fin n, a.val < j → j ≤ b.val → ν b < ν a
structure Adm (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ) (P : Submodule ℂ (G 𝕜 n → ℂ)) (S : Subgroup (G 𝕜 n)) : Prop where
  qc : ∀ a, IsQuasiCharacter₂ (χ a)
  le : P ≤ PrincipalSeriesSubmodule₂ χ
  gk : IsGK P
  anti : Antitone ν
  sK : S ≤ MaximalCompactGL 𝕜 n
  sc : CompactSpace S
  sP : ∀ j, Brk ν j → ∀ s ∈ S, MemMaximalParabolic j s
  mul : ∀ j, Brk ν j → ∀ ψ ∈ PrincipalSeriesSubmodule₂ (fun (a : Fin n) (x : 𝕜) => (‖x‖ : ℂ) ^ (-(dk 𝕜 : ℂ) * rhoB n a)),
    (∀ p g, MemMaximalParabolic j p → ψ (p * g) = ψ g) → ∀ f ∈ P, ψ * f ∈ P
  cen : ∀ j, Brk ν j → ∀ t : ℝ, 0 < t →
    ‖∏ a : Fin n with a.val < j, χ a (t : 𝕜)‖ = t ^ (dk 𝕜 * ∑ a : Fin n with a.val < j, ν a)
  db : ∀ f ∈ P, ∀ f₀ ∈ P, ∀ v, Continuous v → Eqv (fun a x => (χ a x)⁻¹) v → (∀ k ∈ MaximalCompactGL 𝕜 n, v k = conj (f₀ k)) →
    ∃ C : ℝ, ∀ x y, ‖∫ s : S, f (s * x) * v (s * y) ∂hm _‖ ≤ C * ∫ s : S, ph ν (s.1 * x) * ph (-ν) (s.1 * y) ∂hm _
def RealInducedAdmissibility : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) → (Antitone fun i => (a i).2) →
    ∃ S, Adm (realInducingCharacter β a ε) (fun i => (a (β.blk i)).2) (realStandardModule β a ε) S
def Coef (χ : Fin n → 𝕜 → ℂ) (F : G 𝕜 n → ℂ) : Prop := ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
  (_ : SecondCountableTopology Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y) (μ : Measure Y) (κ : Y → G 𝕜 n)
  (w : Y → G 𝕜 n → ℂ), IsFiniteMeasure μ ∧ Continuous κ ∧ (∀ y, κ y ∈ MaximalCompactGL 𝕜 n) ∧ Continuous (Function.uncurry w) ∧
    (∀ y, Eqv χ (w y)) ∧ ∀ g, F g = ∫ y, w y (κ y * g) ∂μ
open Classical in
def RealCommonCoefficientExponents : Prop := ∀ (n : ℕ) (e e' : Fin n → ℕ) (u u' : Fin n → ℂ) (F : G ℝ n → ℂ), F ≠ 0 →
  Coef (fun i => chR (e i) (u i)) F → Coef (fun i => chR (e' i) (u' i)) F →
    Finset.univ.val.map u = Finset.univ.val.map u' ∧ ∀ z : ℂ,
      (Finset.univ.filter fun i => ∃ m : ℤ, u i + e i = z + 2 * m).card =
      (Finset.univ.filter fun i => ∃ m : ℤ, u' i + e' i = z + 2 * m).card
def ComplexCommonCoefficientExponents : Prop := ∀ (n : ℕ) (k k' : Fin n → ℤ) (u u' : Fin n → ℂ) (F : G ℂ n → ℂ), F ≠ 0 →
  Coef (fun i => chC (k i) (u i)) F → Coef (fun i => chC (k' i) (u' i)) F →
    Finset.univ.val.map (fun i => u i + (k i : ℂ) / 2) = Finset.univ.val.map fun i => u' i + (k' i : ℂ) / 2
def Link (P P' : Submodule ℂ (G 𝕜 n → ℂ)) : Prop := ∃ f₀ ∈ P, ∃ f₀' ∈ P', f₀ ≠ 0 ∧ f₀' ≠ 0 ∧
  (∀ f ∈ P, ∃ f' ∈ P', pr f₀ f = pr f₀' f') ∧ ∀ f' ∈ P', ∃ f ∈ P, pr f₀ f = pr f₀' f'
def Lim (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (χ χ' : Fin n → 𝕜 → ℂ) ν ν' P P' S S',
  Adm χ ν P S → Adm χ' ν' P' S' → Link P P' → ν = ν' ∧ ∀ j (h : Brk ν j), ∃ F : G 𝕜 j → ℂ, F ≠ 0 ∧
    Coef (fun a x => (χ (Fin.castLE h.1 a) x)⁻¹) F ∧ Coef (fun a x => (χ' (Fin.castLE h.1 a) x)⁻¹) F
def LanglandsUnitaryReal : Prop := ∀ (n : ℕ) (σ : URep (G ℝ n)) (a : σ.E), a ≠ 0 → ∃! φ, HasRealParameter (MonoidHom.id _) (MatrixCoefficientModule σ a) φ
def LanglandsUnitaryComplex : Prop := ∀ (n : ℕ) (σ : URep (G ℂ n)) (a : σ.E), a ≠ 0 → ∃! φ, HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule σ a) φ
end LocalHarmonicAnalysis.Lr
end
end
section
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.B
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section pad
variable {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
def pad (M : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 := fun a c => if p a ∧ p c then M a c else (1 : Matrix ι ι 𝕜) a c
variable {p}
theorem pad_mul {M : Matrix ι ι 𝕜} (h : ∀ a c, p a → ¬ p c → M a c = 0) (N : Matrix ι ι 𝕜) :
    pad p (M * N) = pad p M * pad p N := by
  ext a b
  by_cases ha : p a
  · by_cases hb : p b
    · simp only [pad, mul_apply, ha, hb, and_self, if_true, true_and, and_true]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : p c
      · simp [hc]
      · have : a ≠ c := by rintro rfl; exact hc ha
        simp [hc, h a c ha hc, one_apply_ne this]
    · have : a ≠ b := by rintro rfl; exact hb ha
      simp only [pad, mul_apply, ha, hb, and_false, if_false, true_and, one_apply_ne this]
      rw [Finset.sum_eq_single b]
      · simp [hb, one_apply_ne this]
      · intro c _ e; simp [one_apply_ne e]
      · simp
  · simp only [pad, mul_apply, ha, false_and, if_false]
    rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro c _ e; simp [one_apply_ne e.symm]
    · simp
theorem pad_H (M : Matrix ι ι 𝕜) : pad p Mᴴ = (pad p M)ᴴ := by
  ext a b
  simp only [pad, conjTranspose_apply, and_comm (a := p b)]
  split_ifs
  · rfl
  · by_cases e : a = b
    · subst e; simp
    · simp [one_apply_ne e, one_apply_ne (Ne.symm e)]
theorem pad_one : pad p (1 : Matrix ι ι 𝕜) = 1 := by ext a b; simp [pad]
theorem pad_conj {M : Matrix ι ι 𝕜} (h : ∀ a c, p a → ¬ p c → M a c = 0) (N : Matrix ι ι 𝕜) :
    pad p (M * N * Mᴴ) = pad p M * pad p N * (pad p M)ᴴ := by
  have : pad p (N * Mᴴ) = pad p N * (pad p M)ᴴ := by
    rw [← conjTranspose_conjTranspose (N * Mᴴ), pad_H, conjTranspose_mul, conjTranspose_conjTranspose, pad_mul h,
      conjTranspose_mul, pad_H, conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc, pad_mul h, this, Matrix.mul_assoc]
theorem det_pad_conj {M : Matrix ι ι 𝕜} (h : ∀ a c, p a → ¬ p c → M a c = 0) (N : Matrix ι ι 𝕜) :
    (pad p (M * N * Mᴴ)).det = ((‖(pad p M).det‖ ^ 2 : ℝ) : 𝕜) * (pad p N).det := by
  rw [pad_conj h, det_mul, det_mul, det_conjTranspose, mul_right_comm, RCLike.star_def, RCLike.mul_conj]; simp
end pad
theorem det_pad_tri {p : Fin n → Prop} [DecidablePred p] {M : Matrix (Fin n) (Fin n) 𝕜} (h : M.BlockTriangular id) :
    (pad p M).det = ∏ a with p a, M a a := by
  rw [det_of_isUpperTriangular (fun a b (e : b < a) => by simp [pad, h e, one_apply_ne e.ne']), Finset.prod_filter]
  exact Finset.prod_congr rfl fun a _ => by simp [pad]
theorem tri_diag {M N : Matrix (Fin n) (Fin n) 𝕜} (h : M.BlockTriangular id) (h' : N.BlockTriangular id) (a) :
    (M * N) a a = M a a * N a a := by
  rw [mul_apply, Finset.sum_eq_single a]
  · intro c _ e
    rcases lt_or_gt_of_ne e with e | e
    · rw [h e, zero_mul]
    · rw [h' e, mul_zero]
  · simp
theorem K_inv {k : G 𝕜 n} (h : k ∈ MaximalCompactGL 𝕜 n) : (k⁻¹).val = k.valᴴ :=
  (left_inv_eq_right_inv (mem_unitaryMaximalCompact.1 h) k.mul_inv).symm
theorem K_mul {k : G 𝕜 n} (h : k ∈ MaximalCompactGL 𝕜 n) : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 h)
theorem norm_diag_eq_one_of_triangular_compact {t : G 𝕜 n} (h : t.val.BlockTriangular id) (h' : t ∈ MaximalCompactGL 𝕜 n) (a) : ‖t.val a a‖ = 1 := by
  have := (tri_inv h).2 a
  rw [K_inv h', conjTranspose_apply] at this
  have := congrArg norm this
  rw [norm_star, norm_inv] at this
  have h0 := norm_pos_iff.2 (tri_ne h a)
  field_simp at this
  nlinarith
theorem cmp {b k b' k' : G 𝕜 n} (hb : b.val.BlockTriangular id) (hk : k ∈ MaximalCompactGL 𝕜 n) (hb' : b'.val.BlockTriangular id)
    (hk' : k' ∈ MaximalCompactGL 𝕜 n) (e : b * k = b' * k') :
    ∃ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id ∧ b = b' * t ∧ k' = t * k := by
  have : b'⁻¹ * b = k' * k⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]; simp
  exact ⟨k' * k⁻¹, mul_mem hk' (inv_mem hk), this ▸ (tri_inv hb').1.mul hb, by rw [← this]; simp, by simp⟩
theorem dI_triangular_mul_compact {b k : G 𝕜 n} (hb : b.val.BlockTriangular id) (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI (b * k) a = ‖b.val a a‖ := by
  obtain ⟨k', hk', hb', e⟩ := (iwasawa_decomposition₂ (b * k)).choose_spec
  obtain ⟨t, h1, h2, h3, -⟩ := cmp hb hk hb' hk' e
  conv_rhs => rw [h3, Units.val_mul, tri_diag hb' h2, norm_mul, norm_diag_eq_one_of_triangular_compact h2 h1, mul_one]
  rfl
theorem iwasawaDiag_pos (g : G 𝕜 n) (a) : 0 < dI g a :=
  let ⟨_, _, h, _⟩ := (iwasawa_decomposition₂ g).choose_spec; norm_pos_iff.2 (tri_ne h a)
theorem dI_mul_compact_eq (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : dI (g * k) = dI g := funext fun a => by
  obtain ⟨b, k', h1, h2, rfl⟩ := iwasawa_decomposition₂ g
  rw [mul_assoc, dI_triangular_mul_compact h2 (mul_mem h1 hk), dI_triangular_mul_compact h2 h1]
theorem dI_eq_one_of_mem_maximalCompact {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI k a = 1 := by
  have := dI_triangular_mul_compact (b := 1) blockTriangular_one hk a
  simpa using this
theorem zero_lt_rowExteriorNorm (i) (g : G 𝕜 n) : 0 < RowExteriorNorm i g := Finset.prod_pos fun a _ => iwasawaDiag_pos g a
theorem Dl_mul_of_mem_KK (i) (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : RowExteriorNorm i (g * k) = RowExteriorNorm i g := by simp [RowExteriorNorm, dI_mul_compact_eq g hk]
theorem Dl_eq_one_of_mem_KK (i) {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : RowExteriorNorm i k = 1 := by simp [RowExteriorNorm, dI_eq_one_of_mem_maximalCompact hk]
theorem rowExteriorNorm_eq_mul_succ (a : Fin n) (g : G 𝕜 n) : RowExteriorNorm a g = dI g a * RowExteriorNorm (a + 1) g := by
  rw [RowExteriorNorm, RowExteriorNorm, ← Finset.prod_insert (f := dI g) (by simp)]
  congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
def RowGramMatrix (i : ℕ) (x : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := pad (fun a => i ≤ a.val) (x * xᴴ)
theorem tri_P {b : Matrix (Fin n) (Fin n) 𝕜} (hb : b.BlockTriangular id) (i : ℕ) (a c : Fin n) (h : i ≤ a.val)
    (h' : ¬ i ≤ c.val) : b a c = 0 := hb (show c < a from by rw [Fin.lt_def]; omega)
theorem gram_mul_maximalCompact (b : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : (b * k).val * (b * k).valᴴ = b.val * 1 * b.valᴴ := by
  rw [← K_mul hk, Units.val_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
theorem det_Gm (i) (g : G 𝕜 n) : (RowGramMatrix i g.val).det = ((RowExteriorNorm i g ^ 2 : ℝ) : 𝕜) := by
  obtain ⟨b, k, h1, h2, rfl⟩ := iwasawa_decomposition₂ g
  rw [RowGramMatrix, gram_mul_maximalCompact b h1, det_pad_conj (tri_P h2 i), pad_one, det_one, mul_one, det_pad_tri h2, norm_prod, RowExteriorNorm]
  simp only [dI_triangular_mul_compact h2 h1]
theorem Dl_mul_of_memMaximalParabolic {i} {p : G 𝕜 n} (h : MemMaximalParabolic i p) (g) :
    RowExteriorNorm i (p * g) = ‖(pad (fun a => i ≤ a.val) p.val).det‖ * RowExteriorNorm i g := by
  have := det_Gm i (p * g)
  rw [RowGramMatrix, Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.val, ← Matrix.mul_assoc,
    det_pad_conj (fun a c h1 h2 => h a c (not_le.1 h2) h1), ← RowGramMatrix, det_Gm, ← RCLike.ofReal_mul, RCLike.ofReal_inj,
    ← mul_pow] at this
  exact (pow_left_inj₀ (mul_nonneg (norm_nonneg _) (zero_lt_rowExteriorNorm i g).le) (zero_lt_rowExteriorNorm _ _).le two_ne_zero).1 this |>.symm
theorem exists_iwasawa_diag_eq_dI (g : G 𝕜 n) : ∃ b : G 𝕜 n, ∃ k ∈ MaximalCompactGL 𝕜 n, b.val.BlockTriangular id ∧ g = b * k ∧
    ∀ a, b.val a a = (dI g a : 𝕜) := by
  obtain ⟨b, k, h1, h2, rfl⟩ := iwasawa_decomposition₂ g
  let p : Fin n → 𝕜 := fun i => b.val i i / (‖b.val i i‖ : 𝕜)
  have n0 (i) : (‖b.val i i‖ : 𝕜) ≠ 0 := by simpa using tri_ne h2 i
  have pp : ∀ i, star (p i) * p i = 1 := fun i => by
    have := n0 i
    simp only [p, RCLike.star_def, map_div₀, RCLike.conj_ofReal]
    rw [div_mul_div_comm, RCLike.conj_mul]; field_simp
  have u1 : (diagonal p)ᴴ * diagonal p = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, pp, diagonal_one]
  let t : G 𝕜 n := ⟨diagonal p, (diagonal p)ᴴ, mul_eq_one_comm.1 u1, u1⟩
  have e : (b * t⁻¹).val = b.val * diagonal (star p) := by rw [← diagonal_conjTranspose]; rfl
  refine ⟨b * t⁻¹, t * k, mul_mem (mem_unitaryMaximalCompact.2 u1) h1, ?_, by simp, fun a => ?_⟩
  · rw [e]; exact h2.mul (blockTriangular_diagonal _)
  · have := n0 a
    rw [e, mul_diagonal, dI_triangular_mul_compact h2 h1]
    simp only [p, Pi.star_apply, RCLike.star_def, map_div₀, RCLike.conj_ofReal]
    rw [← mul_div_assoc, RCLike.mul_conj]; field_simp
def bP (g : G 𝕜 n) : G 𝕜 n := (exists_iwasawa_diag_eq_dI g).choose
def iwasawaCompactPart (g : G 𝕜 n) : G 𝕜 n := (exists_iwasawa_diag_eq_dI g).choose_spec.choose
theorem kP_mem_KK (g : G 𝕜 n) : iwasawaCompactPart g ∈ MaximalCompactGL 𝕜 n := (exists_iwasawa_diag_eq_dI g).choose_spec.choose_spec.1
theorem bP_blockTriangular (g : G 𝕜 n) : (bP g).val.BlockTriangular id := (exists_iwasawa_diag_eq_dI g).choose_spec.choose_spec.2.1
theorem eq_bP_mul_kP (g : G 𝕜 n) : g = bP g * iwasawaCompactPart g := (exists_iwasawa_diag_eq_dI g).choose_spec.choose_spec.2.2.1
theorem bP_diag_eq_dI (g : G 𝕜 n) (a) : (bP g).val a a = (dI g a : 𝕜) := (exists_iwasawa_diag_eq_dI g).choose_spec.choose_spec.2.2.2 a
theorem kP_apply_eq_adjugate (g : G 𝕜 n) (a e) : (iwasawaCompactPart g).val a e =
    (dI g a : 𝕜) * ((RowGramMatrix a g.val).det⁻¹ * ∑ c, (RowGramMatrix a g.val).adjugate a c * g.val c e) := by
  have hb := bP_blockTriangular g
  have hi := (tri_inv hb).1
  set P := fun c : Fin n => a.val ≤ c.val
  have e1 : RowGramMatrix a g.val = pad P (bP g).val * (pad P (bP g).val)ᴴ := by
    conv_lhs => rw [eq_bP_mul_kP g]
    rw [RowGramMatrix, gram_mul_maximalCompact _ (kP_mem_KK g), pad_conj (tri_P hb a), pad_one, Matrix.mul_one]
  have e2 : pad P ((bP g)⁻¹).val * pad P (bP g).val = 1 := by
    rw [← pad_mul (tri_P hi a), ← Units.val_mul, inv_mul_cancel, Units.val_one, pad_one]
  have d0 : (RowGramMatrix a g.val).det ≠ 0 := by rw [det_Gm]; simpa using (zero_lt_rowExteriorNorm _ _).ne'
  have e3 : (RowGramMatrix a g.val).det • pad P ((bP g)⁻¹).val = (pad P (bP g).val)ᴴ * (RowGramMatrix a g.val).adjugate := by
    rw [← Matrix.one_mul (pad P (bP g).val)ᴴ, ← e2, Matrix.mul_assoc _ _ _ᴴ, ← e1, Matrix.mul_assoc, mul_adjugate]
    simp
  have e4 (c) : (RowGramMatrix a g.val).det * ((bP g)⁻¹).val a c = dI g a * (RowGramMatrix a g.val).adjugate a c := by
    have := congrFun (congrFun e3 a) c
    rw [mul_apply, Finset.sum_eq_single a] at this
    · simp only [Matrix.smul_apply, conjTranspose_apply, pad, P, le_refl, true_and, and_self, if_true, bP_diag_eq_dI,
        RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul] at this
      rw [← this]; split_ifs with h
      · rfl
      · rw [tri_P hi a a c le_rfl h, one_apply_ne (by rintro rfl; exact h le_rfl)]
    · intro c _ h
      simp only [conjTranspose_apply, pad, P, le_refl, and_true, one_apply_ne h]
      split_ifs with h'
      · rw [hb (show a < c from lt_of_le_of_ne h' h.symm)]; simp
      · simp
    · simp
  have : iwasawaCompactPart g = (bP g)⁻¹ * g := by rw [eq_inv_mul_iff_mul_eq, ← eq_bP_mul_kP]
  rw [this, Units.val_mul, mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  field_simp
  linear_combination (g.val c e) * e4 c
end LocalHarmonicAnalysis.Lr.B
end
end
section
open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.C
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
section poly
open MvPolynomial
variable {n : ℕ}
theorem mono_ind (P : Submodule ℂ (MvPolynomial (Fin n) ℂ)) {d : ℕ}
    (h : ∀ s : Fin n →₀ ℕ, ∑ a, s a ≤ d → monomial s 1 ∈ P) {p} (hp : totalDegree p ≤ d) : p ∈ P := by
  rw [p.as_sum]
  refine P.sum_mem fun s hs => ?_
  have := P.smul_mem (p.coeff s) (h s (le_trans (by rw [Finsupp.sum_fintype]; simp) ((le_totalDegree hs).trans hp)))
  simpa [smul_monomial] using this
theorem totalDegree_mul_le_add {p q : MvPolynomial (Fin n) ℂ} {i j} (h : totalDegree p ≤ i) (h' : totalDegree q ≤ j) :
    totalDegree (p * q) ≤ i + j := (totalDegree_mul _ _).trans (add_le_add h h')
theorem totalDegree_esymm_le (k : ℕ) : totalDegree (esymm (Fin n) ℂ k) ≤ k :=
  totalDegree_finsetSum_le fun t ht => (totalDegree_finsetProd _ _).trans (by
    simp [totalDegree_X, (Finset.mem_powersetCard.1 ht).2])
theorem newton (C : ℕ → Submodule ℂ (MvPolynomial (Fin n) ℂ)) (lo : ∀ e p, totalDegree p ≤ e → p ∈ C e)
    (hp : ∀ k j h, totalDegree h ≤ j → h * psum (Fin n) ℂ (k + 1) ∈ C (j + k)) {e : ℕ} (he : n * n ≤ e) {p}
    (h : totalDegree p ≤ e + 1) : p ∈ C e := by
  have sg : ∀ (m e : ℕ) p, p ∈ C e → (-1) ^ m * p ∈ C e := fun m e p h => by
    rcases neg_one_pow_eq_or (MvPolynomial (Fin n) ℂ) m with x | x <;> simpa [x]
  have es : ∀ k j h, totalDegree h ≤ j → h * esymm (Fin n) ℂ (k + 1) ∈ C (j + k) := fun k j h hh => by
    have : ((k + 1 : ℕ) : ℂ) • (h * esymm (Fin n) ℂ (k + 1)) ∈ C (j + k) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_left_comm, mul_esymm_eq_sum, mul_left_comm, Finset.mul_sum]
      refine sg _ _ _ ((C _).sum_mem fun a ha => ?_)
      obtain ⟨a, b⟩ := a
      have ha : a + b = k + 1 ∧ a < k + 1 := by
        have := Finset.mem_filter.1 ha
        exact ⟨by simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using this.1, this.2⟩
      obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have := sg a _ _ (hp b _ _ (totalDegree_mul_le_add hh (totalDegree_esymm_le a)))
      rw [show j + a + b = j + k by omega] at this
      convert this using 1; ring
    exact ((C _).smul_mem_iff (by exact_mod_cast Nat.succ_ne_zero k)).1 this
  refine mono_ind _ (fun s hs => ?_) h
  by_cases c : ∑ a, s a ≤ e
  · exact lo _ _ ((totalDegree_monomial_le _ _).trans (by rwa [Finsupp.sum_fintype] <;> simp))
  obtain ⟨a, ha⟩ : ∃ a, n < s a := by
    by_contra! z
    have : ∑ a, s a ≤ n * n := by simpa using Finset.sum_le_card_nsmul Finset.univ (fun a => s a) n fun a _ => z a
    omega
  have V := congrArg (Polynomial.eval (X a)) (Multiset.prod_X_sub_X_eq_sum_esymm
    (Finset.univ.val.map (X : Fin n → MvPolynomial (Fin n) ℂ)))
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero (by simp; exact ⟨a, by simp⟩),
    ← esymm_eq_multiset_esymm, Finset.sum_range_succ'] at V
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Polynomial.eval_add,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, esymm_zero, pow_zero, one_mul, Nat.sub_zero] at V
  obtain ⟨t, rfl⟩ : ∃ t, s = t + Finsupp.single a n := ⟨s - Finsupp.single a n, (tsub_add_cancel_of_le (by simpa using ha.le)).symm⟩
  have ht : ∑ b, t b + n ≤ e + 1 := by simpa [Finset.sum_add_distrib, Finsupp.single_apply] using hs
  rw [← one_mul (1 : ℂ), ← monomial_mul, ← X_pow_eq_monomial, eq_neg_of_add_eq_zero_right V.symm, mul_neg,
    neg_mem_iff, Finset.mul_sum]
  refine (C _).sum_mem fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have := sg (k + 1) _ _ (es k (e - k) (monomial t 1 * X a ^ (n - (k + 1))) ((totalDegree_mul_le_add (i := ∑ b, t b) (j := n - (k + 1))
    ((totalDegree_monomial_le _ _).trans (by rw [Finsupp.sum_fintype] <;> simp)) (by simp [totalDegree_X_pow])).trans (by omega)))
  rw [show e - k + k = e by omega] at this
  convert this using 1; ring
open scoped IsMulCommutative in
theorem ex_ev {A : Type} [Ring A] [Algebra ℂ A] (H : Fin n → A) (h : ∀ a b, H a * H b = H b * H a) :
    ∃ ev : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A, ∀ a, ev (X a) = H a := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := Set.range H) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact h a b)
  exact ⟨(Algebra.adjoin ℂ (Set.range H)).val.comp (aeval fun a => ⟨H a, Algebra.subset_adjoin ⟨a, rfl⟩⟩), by simp⟩
end poly
theorem common_eig {V I : Type} [AddCommGroup V] [Module ℂ V] (T : I → Module.End ℂ V)
    (h : ∀ i j, T i * T j = T j * T i) (Λ : Submodule ℂ V) [FiniteDimensional ℂ Λ] (h0 : Λ ≠ ⊥)
    (hT : ∀ i, ∀ x ∈ Λ, T i x ∈ Λ) : ∃ x ∈ Λ, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i x = c • x := by
  induction hd : Module.finrank ℂ Λ using Nat.strong_induction_on generalizing Λ with
  | _ d ih =>
    by_cases c : ∀ i, ∃ c : ℂ, ∀ x ∈ Λ, T i x = c • x
    · obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 h0
      exact ⟨x, hx, x0, fun i => (c i).imp fun _ h => h x hx⟩
    push Not at c
    obtain ⟨i, hi⟩ := c
    have : Nontrivial Λ := Submodule.nontrivial_iff_ne_bot.2 h0
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((T i).restrict (hT i))
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    obtain ⟨y, y1, y2⟩ := hi c
    let Q := Λ ⊓ (T i).eigenspace c
    have : FiniteDimensional ℂ Q := Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨z, z1, z2⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e =>
      y2 (Module.End.mem_eigenspace_iff.1 ((show Q = Λ from e).ge y1).2))) Q
      ((Submodule.ne_bot_iff _).2 ⟨x.1, ⟨x.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hx.apply_eq_smul)⟩,
        fun e => hx.2 (Subtype.ext e)⟩)
      (fun j z hz => ⟨hT j z hz.1, Module.End.mem_eigenspace_iff.2 (by
        rw [← Module.End.mul_apply, h, Module.End.mul_apply, Module.End.mem_eigenspace_iff.1 hz.2, map_smul])⟩) rfl
    exact ⟨z, z1.1, z2⟩
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def hD (𝕜 : Type) [RCLike 𝕜] (h : Fin n → ℝ) : Mx 𝕜 n := diagonal fun a => (h a : 𝕜)
def DiagonalMatrixUnit (𝕜 : Type) [RCLike 𝕜] (a : Fin n) : Mx 𝕜 n := single a a 1
def prA (X : Mx 𝕜 n) : Mx 𝕜 n := ∑ a, RCLike.re (X a a) • DiagonalMatrixUnit 𝕜 a
theorem prA_apply (X : Mx 𝕜 n) (i j) : prA X i j = if i = j then (RCLike.re (X i i) : 𝕜) else 0 := by
  simp only [prA, DiagonalMatrixUnit, Matrix.sum_apply, Matrix.smul_apply, single_apply]
  rw [Finset.sum_eq_single i (fun b _ h => by simp [h]) (by simp)]
  simp [RCLike.real_smul_eq_coe_mul]
theorem sub_prA_mem_of_skew_of_single (P : Submodule ℝ (Mx 𝕜 n)) (hk : ∀ Y, Yᴴ = -Y → Y ∈ P) (hn : ∀ i j c, i < j → single i j c ∈ P) (X) :
    X - prA X ∈ P := by
  rw [matrix_eq_sum_single (X - prA X)]
  refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · exact hn _ _ _ h
  · refine hk _ ?_
    have : star ((X - prA X) i i) = -(X - prA X) i i := by
      simp only [Matrix.sub_apply, prA_apply, if_true, RCLike.star_def]
      apply RCLike.ext <;> simp
    rw [conjTranspose_single, this]
    ext a b; simp only [single_apply, Matrix.neg_apply]; split_ifs <;> simp
  · rw [← sub_add_cancel (single i j _) (single i j ((X - prA X) i j))ᴴ]
    exact add_mem (hk _ (by simp)) (by rw [conjTranspose_single]; exact hn _ _ _ h)
theorem sk_K {Y : Mx 𝕜 n} (h : Yᴴ = -Y) (t : ℝ) : matrixExpGL Y t ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
  have : ((t : 𝕜) • Y)ᴴ = ((-t : ℝ) : 𝕜) • Y := by simp [h]
  rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
  simp [expG_zero])
theorem expG_diagonal_val (d : Fin n → 𝕜) (t : ℝ) : (matrixExpGL (diagonal d) t).val = diagonal fun a => NormedSpace.exp ((t : 𝕜) * d a) := by
  rw [expG_val, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1; funext i
  rw [Pi.coe_exp]; rfl
theorem expG_hD_val (h : Fin n → ℝ) (t : ℝ) : (matrixExpGL (hD 𝕜 h) t).val = hD 𝕜 fun a => Real.exp (t * h a) := by
  rw [hD, expG_diagonal_val, hD]
  congr 1; funext i
  rw [← RCLike.ofReal_mul, RCLike.ofReal, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
theorem Ad_expG_hD_single (h : Fin n → ℝ) (t : ℝ) (i j) (c : 𝕜) :
    Ad (matrixExpGL (hD 𝕜 h) t) (single i j c) = Real.exp (t * (h i - h j)) • single i j c := by
  show (matrixExpGL (hD 𝕜 h) t).val * single i j c * ((matrixExpGL (hD 𝕜 h) t)⁻¹).val = _
  rw [← expG_neg, expG_hD_val, expG_hD_val, hD, hD]
  ext a b
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e
    rw [RCLike.real_smul_eq_coe_mul, mul_right_comm, ← RCLike.ofReal_mul, ← Real.exp_add]; congr 3; ring
  · simp
theorem exp_n {i j : Fin n} (h : i ≠ j) (c : 𝕜) (t : ℝ) : (matrixExpGL (single i j c) t).val = 1 + single i j (t * c) := by
  rw [expG_val, NormedSpace.exp_eq_tsum 𝕜]
  simp only
  rw [tsum_eq_sum (s := Finset.range 2) fun m hm => ?_]
  · simp [Finset.sum_range_succ, RCLike.real_smul_eq_coe_mul]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from not_lt.1 (mt Finset.mem_range.2 hm))
    rw [pow_add, sq, smul_single, single_mul_single_of_ne _ _ _ _ h.symm]; simp
theorem HH_eq_hD_single (a : Fin n) : DiagonalMatrixUnit 𝕜 a = hD 𝕜 (Pi.single a 1) := by
  ext i j; simp only [DiagonalMatrixUnit, hD, single_apply, diagonal_apply, Pi.single_apply]; split_ifs <;> (try simp_all) <;> omega
theorem hD_eq_sum_smul_HH (h : Fin n → ℝ) : hD 𝕜 h = ∑ a, h a • DiagonalMatrixUnit 𝕜 a := by
  rw [show ∑ a, h a • DiagonalMatrixUnit 𝕜 a = prA (hD 𝕜 h) by simp [prA, hD]]
  ext i j; rw [prA_apply]; simp [hD, diagonal_apply]
end LocalHarmonicAnalysis.Lr.C
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.C
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
abbrev KFiniteEnd := Module.End ℂ (KFiniteVectorSpace σ)
theorem sc_of (T T' : KFiniteEnd σ) (ad : ∀ g (u v : KFiniteVectorSpace σ), ⟪(T' v).1, σ.ρ g u.1⟫_ℂ = ⟪v.1, σ.ρ g (T u).1⟫_ℂ) :
    ∃ c : ℂ, ∀ v, T v = c • v := by
  have TK : ∀ {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (u : KFiniteVectorSpace σ), T (kV σ hk u) = kV σ hk (T u) := fun {k} hk u =>
    ext_inner_left ℂ fun v => by
      have a := ad 1 (kV σ hk u) v
      simp only [(ur σ).one] at a
      exact a.symm.trans (ad k u v)
  obtain ⟨u, u0, hu⟩ := ex_kf σ _ (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_commutant_orbit (generalLinearMatrixGroup₂ 𝕜 n) σ hu
  have : FiniteDimensional ℂ (sp σ u) := hu
  let L := Submodule.span ℂ (range fun m : ℕ => (T ^ m) ⟨u, hu⟩)
  have : FiniteDimensional ℂ L := by
    have : FiniteDimensional ℂ (W.comap (KFiniteVectorSpace σ).subtype) :=
      Module.Finite.of_injective ((KFiniteVectorSpace σ).subtype.restrict (q := W) fun x hx => hx) fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun x : W => x.1) e))
    refine Submodule.finiteDimensional_of_le (S₂ := W.comap (KFiniteVectorSpace σ).subtype) (Submodule.span_le.2 ?_)
    rintro _ ⟨m, rfl⟩
    obtain ⟨c, c1, c2⟩ := exists_bounded_equivariant_extension σ (kSpan_invariant σ u) ((KFiniteVectorSpace σ).subtype ∘ₗ (T ^ m) ∘ₗ Submodule.inclusion (fd_V σ (kSpan_invariant σ u)))
      fun k hk x => by
        have : ∀ (m : ℕ) y, (T ^ m) (kV σ hk y) = kV σ hk ((T ^ m) y) := fun m y => by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, TK]; rfl
        exact congrArg Subtype.val (this m ⟨x.1, _⟩)
    have := hW c c1
    rwa [c2 ⟨u, mem_kSpan_self σ u⟩] at this
  have st : ∀ x ∈ L, T x ∈ L := (Submodule.span_le (p := L.comap T)).2 (by
    rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m + 1, by simp [pow_succ']⟩)
  have : Nontrivial L := ⟨⟨⟨u, hu⟩, Submodule.subset_span ⟨0, rfl⟩⟩, 0, fun e => u0 (congrArg (·.1.1) e)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict st)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have e : T x.1 = c • x.1 := congrArg Subtype.val hx.apply_eq_smul
  have k : ∀ v, T' v = conj c • v := fun v => Subtype.ext (sub_eq_zero.1 (total σ (range fun g => σ.ρ g x.1.1) (by
    rintro g _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, (ur σ).mul _ _ _⟩) ⟨1, (ur σ).one _⟩
    (fun z => hx.2 (Subtype.ext (Subtype.ext z))) (by
    rintro _ ⟨g, rfl⟩
    rw [← inner_conj_symm, inner_sub_left, ad, e]
    simp [inner_smul_left])))
  refine ⟨c, fun u => ext_inner_left ℂ fun v => ?_⟩
  have a := ad 1 u v
  simp only [(ur σ).one, k] at a
  refine a.symm.trans ?_
  simp [inner_smul_right]; ring
def trL : Mx 𝕜 n →ₗ[ℝ] ℝ where
  toFun Z := ∑ a, RCLike.re (Z a a)
  map_add' X Y := by simp [Finset.sum_add_distrib]
  map_smul' c X := by simp [RCLike.smul_re, Finset.mul_sum]
def PP : ℕ → Mx 𝕜 n →ₗ[ℝ] KFiniteEnd σ
  | 0 => trL.smulRight 1
  | k + 1 => ∑ i, LinearMap.mulLeft ℝ (DL σ (bb i)) ∘ₗ PP k ∘ₗ LinearMap.mulRight ℝ (bb i)ᴴ
def RecursiveTraceOperator : ℕ → Mx 𝕜 n →ₗ[ℝ] KFiniteEnd σ
  | 0 => trL.smulRight 1
  | k + 1 => -∑ i, LinearMap.mulRight ℝ (DL σ (bb i)) ∘ₗ RecursiveTraceOperator k ∘ₗ LinearMap.mulRight ℝ (bb i)ᴴ
theorem recursiveOperator_succ_eq_sum (k Z) : PP σ (k + 1) Z = ∑ i, (DL σ (bb i) : KFiniteEnd σ) * PP σ k (Z * (bb i)ᴴ) := by simp [PP]
theorem PQ_succ_eq_neg_sum (k Z) : RecursiveTraceOperator σ (k + 1) Z = -∑ i, RecursiveTraceOperator σ k (Z * (bb i)ᴴ) * DL σ (bb i) := by simp [RecursiveTraceOperator]
theorem Ad_mul (g : GL (Fin n) 𝕜) (X Y) : Ad g (X * Y) = Ad g X * Ad g Y := by simp [Ad, mul_assoc]
theorem P_ad (g k) : ∀ Z (u v : KFiniteVectorSpace σ), ⟪(RecursiveTraceOperator σ k (Ad g Z) v).1, σ.ρ g u.1⟫_ℂ = ⟪v.1, σ.ρ g (PP σ k Z u).1⟫_ℂ := by
  induction k with
  | zero =>
    intro Z u v
    have : trL (Ad g Z) = trL Z := by
      have := BB_Ad_left_eq_Ad_inv_right g Z 1
      simpa [BB, Ad, trace, trL] using this
    simp only [PP, RecursiveTraceOperator, LinearMap.smulRight_apply, this]
    generalize trL Z = c
    show ⟪(c : ℂ) • v.1, _⟫_ℂ = ⟪_, σ.ρ g ((c : ℂ) • u.1)⟫_ℂ
    rw [inner_smul_left, map_smul, inner_smul_right]; simp
  | succ k ih =>
    intro Z u v
    let β := (LinearMap.mul ℝ (KFiniteEnd σ)).compl₁₂ (RecursiveTraceOperator σ k ∘ₗ LinearMap.mulLeft ℝ (Ad g Z)) (DL σ)
    have e := (casimirSum_adjoint_invariant β 1).trans (casimirSum_adjoint_invariant β g).symm
    simp only [Ad_one, β, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
      LinearMap.mulLeft_apply, ← Ad_mul] at e
    rw [recursiveOperator_succ_eq_sum, PQ_succ_eq_neg_sum, e]
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, Submodule.coe_neg, Submodule.coe_sum, inner_neg_left,
      sum_inner, map_sum, inner_sum, Module.End.mul_apply, ih, D_conj]
    simp
theorem exists_PP_one_eq_smul (k) : ∃ c : ℂ, ∀ v, PP σ k 1 v = c • v :=
  sc_of σ _ (RecursiveTraceOperator σ k 1) fun g u v => by simpa [Ad] using P_ad σ g k 1 u v
theorem sum_prA_basis_eq_sum_HH {Z : Type} [AddCommGroup Z] [Module ℝ Z] (β : Mx 𝕜 n →ₗ[ℝ] Mx 𝕜 n →ₗ[ℝ] Z) :
    ∑ i, β (prA (bb i)) (bb i)ᴴ = ∑ a, β (DiagonalMatrixUnit 𝕜 a) (DiagonalMatrixUnit 𝕜 a) := by
  simp only [prA, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrArg conjTranspose (sum_traceForm_smul_basis (DiagonalMatrixUnit 𝕜 a))
  have e : (DiagonalMatrixUnit 𝕜 a)ᴴ = DiagonalMatrixUnit 𝕜 a := by simp [DiagonalMatrixUnit, conjTranspose_single]
  rw [e, conjTranspose_sum] at this
  conv_rhs => rw [← congrArg (β (DiagonalMatrixUnit 𝕜 a)) this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]; congr 1
  simp [BB, DiagonalMatrixUnit, trace_single_mul]
end LocalHarmonicAnalysis.Lr.C
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.C
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
def kL {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : KFiniteEnd σ where
  toFun := kV σ hk
  map_add' a b := Subtype.ext (map_add (σ.ρ k) _ _)
  map_smul' c a := Subtype.ext (map_smul (σ.ρ k) _ _)
def Ks (W : Submodule ℂ (KFiniteVectorSpace σ)) : Prop := ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)), ∀ w ∈ W, kV σ hk w ∈ W
def Kst (W : Submodule ℂ (KFiniteVectorSpace σ)) : Prop := ∀ Y : Mx 𝕜 n, Yᴴ = -Y → ∀ w ∈ W, DL σ Y w ∈ W
theorem Ks.compact_stable {W : Submodule ℂ (KFiniteVectorSpace σ)} [FiniteDimensional ℂ W] (h : Ks σ W) : Kst σ W := fun Y hY w hw => by
  have m : ∀ t, σ.ρ (matrixExpGL Y t) w.1 ∈ W.map (KFiniteVectorSpace σ).subtype := fun t => ⟨_, h _ (sk_K hY t) w hw, rfl⟩
  obtain ⟨z, hz, e⟩ := (W.map (KFiniteVectorSpace σ).subtype).closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_lieAction σ Y w))
    (.of_forall fun t => (W.map (KFiniteVectorSpace σ).subtype).smul_of_tower_mem _ (sub_mem (m _) (m _)))
  rwa [← show z = _ from Subtype.ext e]
theorem fd_comap (W : Submodule ℂ σ.E) [FiniteDimensional ℂ W] : FiniteDimensional ℂ (W.comap (KFiniteVectorSpace σ).subtype) :=
  Module.Finite.of_injective ((KFiniteVectorSpace σ).subtype.restrict (q := W) fun x hx => hx) fun a b e =>
    Subtype.ext (Subtype.ext (congrArg (fun x : W => x.1) e))
theorem sup_st {ι : Type} (p : ι → Submodule ℂ (KFiniteVectorSpace σ)) (T : KFiniteEnd σ) (h : ∀ i, ∀ w ∈ p i, T w ∈ ⨆ i, p i) :
    ∀ w ∈ ⨆ i, p i, T w ∈ ⨆ i, p i := fun w hw => (iSup_le (a := (⨆ i, p i).comap T) h) hw
theorem ex_W (U : Submodule ℂ (KFiniteVectorSpace σ)) [FiniteDimensional ℂ U] : ∃ W : Submodule ℂ (KFiniteVectorSpace σ), FiniteDimensional ℂ W ∧ U ≤ W ∧ Ks σ W := by
  obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.1 (inferInstance : Module.Finite ℂ U)
  have : ∀ i : s, FiniteDimensional ℂ ((sp σ i.1.1).comap (KFiniteVectorSpace σ).subtype) := fun i =>
    have : FiniteDimensional ℂ (sp σ i.1.1) := i.1.2
    fd_comap σ _
  refine ⟨⨆ i : s, (sp σ i.1.1).comap (KFiniteVectorSpace σ).subtype, inferInstance, Submodule.span_le.2 fun u hu =>
    Submodule.mem_iSup_of_mem (⟨u, hu⟩ : s) (mem_kSpan_self σ _), fun k hk => ?_⟩
  exact sup_st σ _ (kL σ hk) fun i w hw => Submodule.mem_iSup_of_mem i (kSpan_invariant σ _ k hk _ hw)
def FirstOrderOperatorSpan : Submodule ℂ (KFiniteEnd σ) := Submodule.span ℂ (insert 1 (range fun i => (DL σ (bb i) : KFiniteEnd σ)))
theorem one_U : 1 ∈ FirstOrderOperatorSpan σ := Submodule.subset_span (.inl rfl)
theorem D_U (X) : (DL σ X : KFiniteEnd σ) ∈ FirstOrderOperatorSpan σ := by
  rw [← sum_traceForm_smul_basis X, map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (.inr ⟨i, rfl⟩))
theorem U_ind {d} (P : Submodule ℂ (KFiniteEnd σ)) (h1 : FirstOrderOperatorSpan σ ^ d ≤ P) (h2 : ∀ X, ∀ T ∈ FirstOrderOperatorSpan σ ^ d, (DL σ X : KFiniteEnd σ) * T ∈ P) :
    FirstOrderOperatorSpan σ ^ (d + 1) ≤ P := by
  rw [pow_succ', Submodule.mul_le]
  intro A hA T hT
  refine (Submodule.span_le (p := P.comap (LinearMap.mulRight ℂ T))).2 ?_ hA
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [by simpa using h1 hT, h2 _ _ hT]
theorem U_zero (P : Submodule ℂ (KFiniteEnd σ)) (h : 1 ∈ P) : FirstOrderOperatorSpan σ ^ 0 ≤ P := by
  rw [pow_zero, Submodule.one_eq_span]; exact Submodule.span_le.2 (by simpa)
theorem U_mul {i j} {S T} (h : S ∈ FirstOrderOperatorSpan σ ^ i) (h' : T ∈ FirstOrderOperatorSpan σ ^ j) : S * T ∈ FirstOrderOperatorSpan σ ^ (i + j) :=
  pow_add (FirstOrderOperatorSpan σ) i j ▸ Submodule.mul_mem_mul h h'
theorem U_D {j} (X) {T} (h' : T ∈ FirstOrderOperatorSpan σ ^ j) : (DL σ X : KFiniteEnd σ) * T ∈ FirstOrderOperatorSpan σ ^ (j + 1) :=
  pow_succ' (FirstOrderOperatorSpan σ) j ▸ Submodule.mul_mem_mul (D_U σ X) h'
theorem U_mono : Monotone fun d : ℕ => FirstOrderOperatorSpan σ ^ d := monotone_nat_of_le_succ fun d T h => by
  have := Submodule.mul_mem_mul (one_U σ) h
  rwa [← pow_succ', one_mul] at this
theorem U_one (d) : 1 ∈ FirstOrderOperatorSpan σ ^ d := U_mono σ (Nat.zero_le d) (by
  show _ ∈ FirstOrderOperatorSpan σ ^ 0; rw [pow_zero]; exact Submodule.one_le.1 le_rfl)
theorem br (X Y) : (DL σ Y : KFiniteEnd σ) * DL σ X = DL σ (Y * X - X * Y) + DL σ X * DL σ Y := LinearMap.ext (lieAction_comm_bracket σ X Y)
theorem commutator_DL_mem_firstOrder_pow (X) (d) : ∀ T ∈ FirstOrderOperatorSpan σ ^ d, T * DL σ X - DL σ X * T ∈ FirstOrderOperatorSpan σ ^ d := by
  change ∀ T ∈ FirstOrderOperatorSpan σ ^ d, T ∈ (FirstOrderOperatorSpan σ ^ d).comap (LinearMap.mulRight ℂ (DL σ X : KFiniteEnd σ) - LinearMap.mulLeft ℂ (DL σ X : KFiniteEnd σ))
  induction d with
  | zero => exact U_zero σ _ (by simp)
  | succ d ih =>
    refine U_ind σ _ (fun T h => U_mono σ d.le_succ (ih T h)) fun Y T h => ?_
    have := add_mem (U_D σ Y (show T * DL σ X - DL σ X * T ∈ _ from ih T h)) (U_D σ (Y * X - X * Y) h)
    rw [eq_sub_of_add_eq (br σ X Y).symm] at this
    show (DL σ Y : KFiniteEnd σ) * T * DL σ X - DL σ X * (DL σ Y * T) ∈ FirstOrderOperatorSpan σ ^ (d + 1)
    convert this using 1
    simp only [mul_sub, sub_mul, mul_assoc]; abel
theorem PP_mem_firstOrder_pow (k) : ∀ Z, PP σ k Z ∈ FirstOrderOperatorSpan σ ^ k := by
  induction k with
  | zero => exact fun Z => Submodule.smul_of_tower_mem _ (trL Z) (U_one σ 0)
  | succ k ih => exact fun Z => recursiveOperator_succ_eq_sum σ k Z ▸ Submodule.sum_mem _ fun i _ => U_D σ _ (ih _)
set_option maxHeartbeats 1000000 in
open MvPolynomial in
theorem fin_cl (cl : Submodule ℂ (KFiniteVectorSpace σ) → Submodule ℂ (KFiniteVectorSpace σ)) (c1 : ∀ U, U ≤ cl U) (c2 : ∀ U U', U ≤ cl U' → cl U ≤ cl U')
    (c3 : ∀ U, Kst σ U → ∀ i j c, i < j → ∀ y ∈ U, DL σ (single i j c) y ∈ cl U) :
    ∃ U0 : Submodule ℂ (KFiniteVectorSpace σ), FiniteDimensional ℂ U0 ∧ cl U0 = ⊤ := by
  obtain ⟨u, u0, hu⟩ := ex_kf σ _ (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))
  obtain ⟨W, fd, uW, hW⟩ := ex_W σ (ℂ ∙ ⟨u, hu⟩)
  let F : ℕ → Submodule ℂ (KFiniteVectorSpace σ) := fun d => Submodule.map₂ LinearMap.id (FirstOrderOperatorSpan σ ^ d) W
  have Fm : ∀ {d T w}, T ∈ FirstOrderOperatorSpan σ ^ d → w ∈ W → T w ∈ F d := fun h h' => Submodule.apply_mem_map₂ _ h h'
  have Fi : ∀ {d} (P : Submodule ℂ (KFiniteVectorSpace σ)), (∀ T ∈ FirstOrderOperatorSpan σ ^ d, ∀ w ∈ W, T w ∈ P) → F d ≤ P := fun P h => Submodule.map₂_le.2 h
  have Fk : ∀ d, Kst σ (F d) := fun d Y hY => Fi (Submodule.comap (DL σ Y) _) fun T hT w hw => by
    have := sub_mem (Fm hT (hW.compact_stable σ Y hY w hw)) (Fm (commutator_DL_mem_firstOrder_pow σ Y d T hT) hw)
    simpa using this
  let C : ℕ → Submodule ℂ (KFiniteEnd σ) := fun d => ⨅ w : W, (cl (F d)).comap (LinearMap.applyₗ w.1)
  have mC : ∀ {d T}, T ∈ C d ↔ ∀ w ∈ W, T w ∈ cl (F d) := by simp [C]
  have UC : ∀ {d e T}, T ∈ FirstOrderOperatorSpan σ ^ d → d ≤ e → T ∈ C e := fun h l => mC.2 fun w hw => c1 _ (Fm (U_mono σ l h) hw)
  have kc : ∀ {i j e S T} X, S ∈ FirstOrderOperatorSpan σ ^ i → T ∈ FirstOrderOperatorSpan σ ^ j → i + j ≤ e → S * DL σ (X - prA X) * T ∈ C e :=
    fun {i j e S T} X hS hT l => by
      have a : (DL σ (X - prA X) : KFiniteEnd σ) * (S * T) ∈ C e := mC.2 fun w hw =>
        sub_prA_mem_of_skew_of_single (((cl (F e)).restrictScalars ℝ).comap ((DL σ).flip ((S * T) w)))
          (fun Y hY => c1 _ (Fk e Y hY _ (Fm (U_mono σ l (U_mul σ hS hT)) hw)))
          (fun a b c h => c3 _ (Fk e) a b c h _ (Fm (U_mono σ l (U_mul σ hS hT)) hw)) X
      convert add_mem a (UC (U_mul σ (commutator_DL_mem_firstOrder_pow σ (X - prA X) i S hS) hT) l) using 1
      simp only [mul_sub, sub_mul, mul_assoc]; abel
  obtain ⟨ev, he⟩ := ex_ev (A := KFiniteEnd σ) (fun a => DL σ (DiagonalMatrixUnit 𝕜 a)) fun a b => by
    rw [br, show DiagonalMatrixUnit 𝕜 a * DiagonalMatrixUnit 𝕜 b - DiagonalMatrixUnit 𝕜 b * DiagonalMatrixUnit 𝕜 a = 0 by simp [HH_eq_hD_single, hD, diagonal_mul_diagonal, mul_comm], map_zero, zero_add]
  have eU : ∀ {j h}, totalDegree h ≤ j → ev h ∈ FirstOrderOperatorSpan σ ^ j := fun {j h} hh =>
    mono_ind ((FirstOrderOperatorSpan σ ^ j).comap ev.toLinearMap) (fun s hs => U_mono σ hs (by
      show ev (monomial s 1) ∈ FirstOrderOperatorSpan σ ^ ∑ a, s a
      clear hs
      induction s using Finsupp.induction_linear with
      | zero => exact (show ev (monomial 0 1) = 1 from map_one ev) ▸ U_one σ _
      | add s t a b =>
        have := U_mul σ a b
        rw [← map_mul, monomial_mul, one_mul] at this
        simpa only [Finsupp.add_apply, Finset.sum_add_distrib] using this
      | single a k =>
        rw [← X_pow_eq_monomial, map_pow, he]
        simpa [Finsupp.single_apply] using Submodule.pow_mem_pow _ (D_U σ (DiagonalMatrixUnit 𝕜 a)) k)) hh
  have tX : ∀ {j} {h : MvPolynomial (Fin n) ℂ} (a), totalDegree h ≤ j → totalDegree (h * X a) ≤ j + 1 :=
    fun a hh => totalDegree_mul_le_add hh (totalDegree_X a).le
  have ps : ∀ e k j h Z, totalDegree h ≤ j → j + k ≤ e + 1 →
      ev h * PP σ k Z - ∑ a, (RCLike.re (Z a a) : ℝ) • ev (h * X a ^ k) ∈ C e := fun e k => by
    induction k with
    | zero => intro j h Z _ _; simp [PP, trL, Finset.sum_smul, Finset.mul_sum]
    | succ k ih =>
      intro j h Z hh l
      have e1 := sum_prA_basis_eq_sum_HH ((LinearMap.mul ℝ (KFiniteEnd σ)).compl₁₂ (DL σ) (PP σ k ∘ₗ LinearMap.mulLeft ℝ Z))
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.mulLeft_apply] at e1
      have a := (C e).sum_mem (t := Finset.univ) fun i _ => kc (bb i) (eU hh) (PP_mem_firstOrder_pow σ k (Z * (bb i)ᴴ)) (e := e) (by omega)
      have b := (C e).sum_mem (t := Finset.univ) fun a _ => ih (j + 1) _ (Z * DiagonalMatrixUnit 𝕜 a) (tX a hh) (by omega)
      convert add_mem a b using 1
      simp only [map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, e1, recursiveOperator_succ_eq_sum, map_mul, he]
      rw [sub_add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ x => by simp [DiagonalMatrixUnit, mul_single_apply_of_ne, x]) (by simp)]
      simp [DiagonalMatrixUnit, pow_succ', he]
  have nw := fun e (l : n * n ≤ e) p => newton (fun e => (C e).comap ev.toLinearMap) (fun e p h => UC (eU h) le_rfl)
    (fun k j h hh => by
      obtain ⟨c, hc⟩ := exists_PP_one_eq_smul σ (k + 1)
      have := ps (j + k) (k + 1) j h 1 hh le_rfl
      rw [show PP σ (k + 1) 1 = c • 1 from LinearMap.ext hc, mul_smul_comm, mul_one] at this
      have := sub_mem ((C _).smul_mem c (UC (eU hh) (Nat.le_add_right j k))) this
      simpa [psum, Finset.mul_sum] using this) l (p := p)
  have wd : ∀ e, n * n ≤ e → ∀ d j h, totalDegree h ≤ j → j + d ≤ e + 1 →
      FirstOrderOperatorSpan σ ^ d ≤ (C e).comap (LinearMap.mulLeft ℂ (ev h)) := fun e l d => by
    induction d with
    | zero => exact fun j h hh l' => U_zero σ _ (by simpa using nw e l h (hh.trans l'))
    | succ d ih =>
      refine fun j h hh l' => U_ind σ _ (ih j h hh (by omega)) fun Y T hT => ?_
      have b := (C e).sum_mem (t := Finset.univ) fun a _ => (C e).smul_of_tower_mem (RCLike.re (Y a a))
        (show ev (h * X a) * T ∈ C e from ih (j + 1) _ (tX a hh) (by omega) hT)
      show ev h * (DL σ Y * T) ∈ C e
      convert add_mem (kc Y (eU hh) hT (e := e) (by omega)) b using 1
      simp [prA, map_sum, he, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have all : ∀ d, F d ≤ cl (F (n * n)) := fun d => by
    induction d with
    | zero => exact Fi _ fun T hT w hw => c1 _ (Fm (U_mono σ (Nat.zero_le _) hT) hw)
    | succ d ih =>
      by_cases l : n * n ≤ d
      · refine Fi _ fun T hT w hw => c2 _ _ ih (mC.1 ?_ w hw)
        simpa using wd d l (d + 1) 0 1 (by simp) (by omega) hT
      · exact Fi _ fun T hT w hw => c1 _ (Fm (U_mono σ (by omega) hT) hw)
  refine ⟨F (n * n), Module.Finite.iff_fg.2 (Submodule.FG.map₂ _ (Submodule.FG.pow
    (Submodule.fg_span ((finite_range _).insert _)) _) (Module.Finite.iff_fg.1 fd)), eq_top_iff.2 ?_⟩
  have FK : ∀ d k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)), FirstOrderOperatorSpan σ ^ d ≤ ⨅ w : W, (F d).comap (kL σ hk ∘ₗ LinearMap.applyₗ w.1) := fun d k hk => by
    induction d with
    | zero => exact U_zero σ _ ((Submodule.mem_iInf _).2 fun w => show kV σ hk w ∈ F 0 from Fm (U_one σ 0) (hW k hk w w.2))
    | succ d ih =>
      have le : F d ≤ F (d + 1) := Fi _ fun T hT w hw => Fm (U_mono σ d.le_succ hT) hw
      refine U_ind σ _ (ih.trans (iInf_mono fun w => Submodule.comap_mono le)) fun Y T hT => (Submodule.mem_iInf _).2 fun w => ?_
      show kV σ hk (DL σ Y (T w)) ∈ F (d + 1)
      rw [D_K]
      exact Fi (Submodule.comap (DL σ (Ad k Y)) (F (d + 1))) (fun T hT w hw => by have := Fm (U_D σ (Ad k Y) hT) hw; exact this) ((Submodule.mem_iInf _).1 (ih hT) w)
  have FD : ∀ {d} Y, F d ≤ (F (d + 1)).comap (DL σ Y) := fun {d} Y => Fi _ fun T hT w hw => by
    have := Fm (U_D σ Y hT) hw
    exact this
  rw [← kFinite_submodule_eq_top_of_invariant σ (⨆ d, F d) (fun k hk => sup_st σ _ (kL σ hk) fun d w hw => Submodule.mem_iSup_of_mem d
      (Fi ((F d).comap (kL σ hk)) (fun T hT w hw => (Submodule.mem_iInf _).1 (FK d k hk hT) ⟨w, hw⟩) hw))
    (fun Y => sup_st σ _ (DL σ Y) fun d w hw => Submodule.mem_iSup_of_mem (d + 1) (FD Y hw))
    ((Submodule.ne_bot_iff _).2 ⟨⟨u, hu⟩, Submodule.mem_iSup_of_mem 0 (Fm (U_one σ 0) (uW (Submodule.mem_span_singleton_self _))),
      fun e => u0 (congrArg Subtype.val e)⟩)]
  exact iSup_le all
end LocalHarmonicAnalysis.Lr.C
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.C
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
def nV : Submodule ℂ (KFiniteVectorSpace σ) := Submodule.span ℂ {x | ∃ i j c y, i < j ∧ x = DL σ (single i j c) y}
theorem dense_V {x : σ.E} (h : ∀ y : KFiniteVectorSpace σ, ⟪y.1, x⟫_ℂ = 0) : x = 0 := by
  have inv : ∀ g, ∀ v ∈ (KFiniteVectorSpace σ)ᗮ, σ.ρ g⁻¹ v ∈ (KFiniteVectorSpace σ)ᗮ := gl_gen
    (fun k hk v hv => (Submodule.mem_orthogonal _ _).2 fun u hu => by rw [← in_inv]; exact hv _ (rho_mem_VK_of_mem_KU σ hk hu))
    (fun X v hv => (Submodule.mem_orthogonal _ _).2 fun u hu => by
      rw [← in_inv, inner_eq_zero_symm]
      exact exp_orth σ X ⟨u, hu⟩ v fun m => inner_eq_zero_symm.1 (hv _ (Subtype.property _)))
    fun a b ha hb v hv => by rw [_root_.mul_inv_rev, (ur σ).mul]; exact hb _ (ha v hv)
  obtain ⟨u, u0, hu⟩ := ex_kf σ _ (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))
  have o : (KFiniteVectorSpace σ)ᗮ = ⊥ := (σ.irr _ (Submodule.isClosed_orthogonal _) fun g v hv => by
    simpa using inv g⁻¹ v hv).resolve_right fun e => u0
      (inner_self_eq_zero.1 ((e.ge (Submodule.mem_top (x := u))) _ hu))
  exact o.le fun y hy => h ⟨y, hy⟩
theorem eq_zero_of_gronwall_rapid_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ Φ' : ℝ → E} (d : ∀ t, HasDerivAt Φ (Φ' t) t) {K : ℝ}
    (b : ∀ t, 1 ≤ t → ‖Φ' t‖ ≤ K * ‖Φ t‖) (h : ∀ N : ℕ, ∃ C, ∀ t, 0 ≤ t → ‖Φ t‖ ≤ C * Real.exp (-(N * t))) : Φ 1 = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K + 1)
  obtain ⟨C, hC⟩ := h N
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  have lim := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (C * Real.exp (-K))
  rw [mul_zero] at lim
  refine norm_le_zero_iff.1 (ge_of_tendsto lim ((eventually_ge_atTop 1).mono fun T hT => ?_))
  have e : ∀ s, HasDerivAt (fun s => Φ (T - s)) (-Φ' (T - s)) s := fun s => by
    simpa [Function.comp_def] using (d (T - s)).scomp s ((hasDerivAt_id s).const_sub T)
  have := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := T - 1) (K := K) (ε := 0)
    (fun s _ => (e s).continuousAt.continuousWithinAt) (fun s _ => (e s).hasDerivWithinAt)
    (by simpa using hC T (by linarith)) (fun s hs => by simpa using b (T - s) (by linarith [hs.2])) (T - 1) ⟨by linarith, le_rfl⟩
  rw [gronwallBound_ε0, sub_sub_cancel, mul_assoc, ← Real.exp_add] at this
  refine this.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) C0
set_option maxHeartbeats 1000000 in
theorem nV_ne_top : nV σ ≠ ⊤ := fun top => by
  obtain ⟨u, u0, hu⟩ := ex_kf σ _ (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))
  obtain ⟨W, fd, uW, hW⟩ := ex_W σ (ℂ ∙ ⟨u, hu⟩)
  let b := Module.finBasis ℂ W
  let H : Mx 𝕜 n := hD 𝕜 fun a => (a : ℝ)
  let q : ℝ → KFiniteVectorSpace σ →ₗ[ℂ] (_ → ℂ) := fun t => LinearMap.pi fun i =>
    (innerSL ℂ (b i).1.1).toLinearMap ∘ₗ (rL σ (matrixExpGL H t)).toLinearMap ∘ₗ (KFiniteVectorSpace σ).subtype
  have qa : ∀ t y i, q t y i = ⟪(b i).1.1, σ.ρ (matrixExpGL H t) y.1⟫_ℂ := fun _ _ _ => rfl
  have A : ∀ v ∈ W, ∃ C, 0 ≤ C ∧ ∀ t y, ‖⟪v.1, σ.ρ (matrixExpGL H t) y.1⟫_ℂ‖ ≤ C * ‖q t y‖ := fun v hv =>
    ⟨∑ i, ‖b.repr ⟨v, hv⟩ i‖, by positivity, fun t y => by
      rw [show v.1 = ∑ i, b.repr ⟨v, hv⟩ i • (b i).1.1 from
        (congrArg (·.1.1) (b.sum_repr ⟨v, hv⟩)).symm.trans (by simp only [Submodule.coe_sum, Submodule.coe_smul]),
        sum_inner, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, ← qa]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg _)⟩
  let M : Submodule ℂ (KFiniteVectorSpace σ) → AddSubmonoid (ℝ → ℝ) := fun U => .closure {g | ∃ z ∈ U, g = fun t => ‖q t z‖}
  have Mm : ∀ {U z}, z ∈ U → (fun t => ‖q t z‖) ∈ M U := fun h => AddSubmonoid.subset_closure ⟨_, h, rfl⟩
  have Ms : ∀ U (c : ℂ), ∀ g ∈ M U, ‖c‖ • g ∈ M U := fun U c g hg => by
    induction hg using AddSubmonoid.closure_induction with
    | mem g h =>
      obtain ⟨z, hz, rfl⟩ := h
      convert Mm (U.smul_mem c hz) using 1
      funext t; simp [norm_smul]
    | zero => simp
    | add _ _ _ _ a b => rw [smul_add]; exact add_mem a b
  let cl : Submodule ℂ (KFiniteVectorSpace σ) → Submodule ℂ (KFiniteVectorSpace σ) := fun U =>
    { carrier := {y | ∃ g ∈ M U, ∀ t, 1 ≤ t → ‖q t y‖ ≤ g t}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨_, add_mem a a', fun t h => by
        rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (b t h) (b' t h))⟩
      smul_mem' := fun c y ⟨g, a, b⟩ => ⟨_, Ms U c g a, fun t h => by
        rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (b t h) (norm_nonneg _)⟩ }
  have Mi : ∀ {U} (P : (ℝ → ℝ) → Prop), (∀ z ∈ U, P fun t => ‖q t z‖) → P 0 → (∀ a b, P a → P b → P (a + b)) →
      ∀ g ∈ M U, P g := fun P h1 h2 h3 g hg =>
    AddSubmonoid.closure_induction (by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz) h2 (fun a b _ _ => h3 a b) hg
  obtain ⟨U0, fd0, h0⟩ := fin_cl σ cl (fun U y hy => ⟨_, Mm hy, fun _ _ => le_rfl⟩)
    (fun U U' h y ⟨g, a, b⟩ => by
      obtain ⟨g', a', b'⟩ := Mi (fun g => ∃ g' ∈ M U', ∀ t, 1 ≤ t → g t ≤ g' t) h ⟨0, zero_mem _, by simp⟩
        (fun _ _ ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨_, add_mem a a', fun t h => add_le_add (b t h) (b' t h)⟩) g a
      exact ⟨g', a', fun t h => (b t h).trans (b' t h)⟩)
    fun U hU i j c ij y hy => by
      have hY : (single i j c - single j i (conj c))ᴴ = -(single i j c - single j i (conj c)) := by
        simp [conjTranspose_single]
      choose C C0 hC using fun l => A _ (hW.compact_stable σ _ hY _ (b l).2)
      refine ⟨_, add_mem (Ms U (∑ l, C l : ℝ) _ (Mm hy)) (Mm (hU _ hY y hy)), fun t ht => ?_⟩
      have ij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
      set s : ℝ := t * (j - i)
      have s1 : 1 ≤ s := by nlinarith
      let Z : Mx 𝕜 n := Real.exp s • single i j c - Real.exp (-s) • single j i (conj c)
      have aZ : Ad (matrixExpGL H t) Z = single i j c - single j i (conj c) := by
        simp only [Z, H, map_sub, map_smul, Ad_expG_hD_single, smul_smul, ← Real.exp_add]
        rw [show s + t * (i - j) = 0 by ring, neg_add_cancel]; simp
      have e : (Real.exp s - Real.exp (-s)) • q t (DL σ (single i j c) y) =
          q t (DL σ Z y) - Real.exp (-s) • q t (DL σ (single i j c - single j i (conj c)) y) := by
        simp only [Z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower]
        module
      have e1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e2 := Real.add_one_le_exp s
      have e3 : ‖q t (DL σ Z y)‖ ≤ (∑ l, C l) * ‖q t y‖ :=
        (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun l _ => C0 l) (norm_nonneg _))).2 fun l => by
          rw [qa, ← norm_neg, ← D_conj, aZ]
          exact (hC l t y).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun l _ => C0 l) (Finset.mem_univ l)) (norm_nonneg _))
      have e4 := (congrArg norm e).le.trans (norm_sub_le _ _)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.exp_pos _).le] at e4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun l _ => C0 l)]
      nlinarith [norm_nonneg (q t (DL σ (single i j c) y)), norm_nonneg (q t (DL σ (single i j c - single j i (conj c)) y))]
  let y := Module.finBasis ℂ U0
  let Φ : ℝ → _ → _ → ℂ := fun t j => q t (y j).1
  have B : ∀ z, ∃ C, 0 ≤ C ∧ ∀ t, 1 ≤ t → ‖q t z‖ ≤ C * ‖Φ t‖ := fun z => by
    obtain ⟨g, a, b⟩ := h0.ge (Submodule.mem_top (x := z))
    obtain ⟨C, C0, hC⟩ := Mi (fun g => ∃ C, 0 ≤ C ∧ ∀ t, g t ≤ C * ‖Φ t‖) (fun v hv =>
      ⟨∑ i, ‖y.repr ⟨v, hv⟩ i‖, by positivity, fun t => by
        beta_reduce
        rw [show q t v = ∑ i, y.repr ⟨v, hv⟩ i • Φ t i from
          (congrArg (q t ·.1) (y.sum_repr ⟨v, hv⟩)).symm.trans (by
            simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Φ]), Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg _)⟩) ⟨0, le_rfl, by simp⟩
      (fun _ _ ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨_, add_nonneg a a', fun t => by
        rw [add_mul]; exact add_le_add (b t) (b' t)⟩) g a
    exact ⟨C, C0, fun t h => (b t h).trans (hC t)⟩
  have dec : ∀ (N : ℕ) (z v : KFiniteVectorSpace σ), ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖⟪v.1, σ.ρ (matrixExpGL H t) z.1⟫_ℂ‖ ≤ C * Real.exp (-(N * t)) :=
    fun N => by
    induction N with
    | zero => exact fun z v => ⟨‖v.1‖ * ‖z.1‖, by positivity, fun t _ => by simpa using norm_inner_le_norm v.1 (σ.ρ (matrixExpGL H t) z.1)⟩
    | succ N ih =>
      intro z v
      have hz := top.ge (Submodule.mem_top (x := z))
      induction hz using Submodule.span_induction with
      | mem x h =>
        obtain ⟨i, j, c, z, ij, rfl⟩ := h
        obtain ⟨C, C0, hC⟩ := ih z (DL σ (single i j c) v)
        refine ⟨C, C0, fun t ht => ?_⟩
        have ij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
        rw [← norm_neg, ← D_conj, Ad_expG_hD_single, map_smul]
        show ‖⟪((Real.exp _ : ℝ) : ℂ) • (DL σ (single i j c) v).1, _⟫_ℂ‖ ≤ _
        rw [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine (mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le).trans ?_
        rw [mul_left_comm, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by push_cast; nlinarith)) C0
      | zero => exact ⟨0, le_rfl, by simp⟩
      | add x x' _ _ a b =>
        obtain ⟨C, C0, a⟩ := a; obtain ⟨C', C0', b⟩ := b
        refine ⟨_, add_nonneg C0 C0', fun t h => ?_⟩
        rw [Submodule.coe_add, map_add, inner_add_right, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (a t h) (b t h))
      | smul c x _ a =>
        obtain ⟨C, C0, a⟩ := a
        refine ⟨‖c‖ * C, by positivity, fun t h => ?_⟩
        rw [Submodule.coe_smul, map_smul, inner_smul_right, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (a t h) (norm_nonneg _)
  choose K K0 hK using fun j => B (DL σ H (y j).1)
  have z1 : Φ 1 = 0 := eq_zero_of_gronwall_rapid_decay (Φ' := fun t j => q t (DL σ H (y j).1)) (K := ∑ j, K j)
    (fun t => hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun i => by
      simpa [Φ, qa] using (hasDerivAt_const t (b i).1.1).inner ℂ (hasDerivAt_rho_expG σ H (y j).1 t))
    (fun t h => (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun l _ => K0 l) (norm_nonneg _))).2 fun l =>
      (hK l t h).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => K0 l) (Finset.mem_univ l)) (norm_nonneg _)))
    fun N => by
      choose C C0 hC using fun j i => dec N (y j).1 (b i).1
      have : 0 ≤ ∑ j, ∑ i, C j i := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => C0 j i
      refine ⟨∑ j, ∑ i, C j i, fun t h => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hC j i t h).trans (mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (fun l _ => C0 j l) (Finset.mem_univ i)).trans (Finset.single_le_sum
            (f := fun j => ∑ i, C j i) (fun j _ => Finset.sum_nonneg fun i _ => C0 j i) (Finset.mem_univ j))) (Real.exp_pos _).le)⟩
  obtain ⟨C, -, hC⟩ := A _ (uW (Submodule.mem_span_singleton_self _))
  refine u0 ((σ.ρ (matrixExpGL H 1)⁻¹).injective ((dense_V σ fun z => ?_).trans (map_zero _).symm))
  obtain ⟨C', -, h'⟩ := B z
  have := h' 1 le_rfl
  rw [z1, norm_zero, mul_zero, norm_le_zero_iff] at this
  have := this ▸ hC 1 z
  rw [← in_inv, inner_eq_zero_symm]
  simpa using this
end LocalHarmonicAnalysis.Lr.C
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.C
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
def dK : (Fin n → unitary 𝕜) →* GL (Fin n) 𝕜 where
  toFun z := ⟨diagonal fun a => (z a).1, diagonal fun a => star (z a).1,
    by simp [diagonal_mul_diagonal, Unitary.coe_mul_star_self, -RCLike.star_def],
    by simp [diagonal_mul_diagonal, Unitary.coe_star_mul_self, -RCLike.star_def]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [diagonal_mul_diagonal])
theorem dK_mem_KU (z : Fin n → unitary 𝕜) : dK z ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
  have := (dK z).inv_mul
  rwa [show ((dK z)⁻¹).val = (dK z).valᴴ from (diagonal_conjTranspose _).symm] at this)
theorem Ad_dK_single (z : Fin n → unitary 𝕜) (i j) (c : 𝕜) : Ad (dK z) (single i j c) = single i j (z i * c * star (z j).1) := by
  show diagonal (fun a => (z a).1) * single i j c * diagonal (fun a => star (z a).1) = _
  ext a b
  rw [mul_diagonal, diagonal_mul, single_apply, single_apply]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e; rfl
  · simp
theorem exists_eq_dK_of_blockTriangular {t} (h : t ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (h' : t.val.BlockTriangular id) : ∃ z, t = dK z := by
  have e : (t⁻¹).val = t.valᴴ := Units.inv_eq_of_mul_eq_one_left (mem_unitaryMaximalCompact.1 h)
  have := tri_inv h'
  rw [e] at this
  refine ⟨fun a => ⟨t.val a a, Unitary.mem_iff_star_mul_self.2 ?_⟩, Units.ext (Matrix.ext fun a b => ?_)⟩
  · rw [show star (t.val a a) = _ from this.2 a, inv_mul_cancel₀ (tri_ne h' a)]
  · show _ = diagonal (fun a => t.val a a) a b
    rcases lt_trichotomy a b with x | rfl | x
    · rw [diagonal_apply_ne _ x.ne]; simpa using this.1 x
    · simp
    · rw [diagonal_apply_ne _ x.ne']; exact h' x
theorem rz (lam : KFiniteVectorSpace σ →ₗ[ℂ] ℂ) (W : Submodule ℂ (KFiniteVectorSpace σ)) [FiniteDimensional ℂ W] : ∃ a ∈ W, ∀ w ∈ W, ⟪a.1, w.1⟫_ℂ = lam w := by
  have := FiniteDimensional.complete ℂ W
  let a := (InnerProductSpace.toDual ℂ W).symm (LinearMap.toContinuousLinearMap (lam ∘ₗ W.subtype))
  exact ⟨a.1, a.2, fun w hw => by
    have : ⟪a, (⟨w, hw⟩ : W)⟫_ℂ = _ := InnerProductSpace.toDual_symm_apply
    exact this⟩
theorem ex_a (lam : KFiniteVectorSpace σ →ₗ[ℂ] ℂ) (u : KFiniteVectorSpace σ) : ∃ a : σ.E, ∀ w : KFiniteVectorSpace σ, w.1 ∈ sp σ u.1 → ⟪a, w.1⟫_ℂ = lam w := by
  have : FiniteDimensional ℂ (sp σ u.1) := u.2
  have := fd_comap σ (sp σ u.1)
  obtain ⟨a, -, h⟩ := rz σ lam ((sp σ u.1).comap (KFiniteVectorSpace σ).subtype)
  exact ⟨a, h⟩
theorem lam_d (lam : KFiniteVectorSpace σ →ₗ[ℂ] ℂ) {Y : Mx 𝕜 n} (hY : Yᴴ = -Y) (u : KFiniteVectorSpace σ) :
    HasDerivAt (fun t => lam (kV σ (sk_K hY t) u)) (lam (DL σ Y u)) 0 := by
  obtain ⟨W, fd, uW, hW⟩ := ex_W σ (ℂ ∙ u)
  have hu := uW (Submodule.mem_span_singleton_self _)
  obtain ⟨a, -, h⟩ := rz σ lam W
  simp only [← h _ (hW _ _ _ hu), ← h _ (hW.compact_stable σ Y hY _ hu)]
  simpa [kV] using (hasDerivAt_const (0 : ℝ) a.1).inner ℂ (hasDerivAt_lieAction σ Y u)
structure Eig (lam : KFiniteVectorSpace σ →ₗ[ℂ] ℂ) (μ : Fin n → ℂ) (θ : (Fin n → unitary 𝕜) →* ℂ) : Prop where
  ne : lam ≠ 0
  nn : ∀ i j c y, i < j → lam (DL σ (single i j c) y) = 0
  aa : ∀ a y, lam (DL σ (DiagonalMatrixUnit 𝕜 a) y) = μ a * lam y
  mm : ∀ z y, lam (kV σ (dK_mem_KU z) y) = θ z * lam y
theorem ex_lam : ∃ lam μ θ, Eig σ lam μ θ := by
  obtain ⟨U0, fd, h0⟩ := fin_cl σ (· ⊔ nV σ) (fun _ => le_sup_left) (fun U U' h => sup_le h le_sup_right)
    fun U _ i j c ij y _ => Submodule.mem_sup_right (Submodule.subset_span ⟨i, j, c, y, ij, rfl⟩)
  let Λ := (nV σ).dualAnnihilator
  have : FiniteDimensional ℂ Λ := Module.Finite.of_injective (U0.dualRestrict ∘ₗ Λ.subtype)
    ((injective_iff_map_eq_zero _).2 fun φ e => Subtype.ext (LinearMap.ker_eq_top.1 (eq_top_iff.2 (h0.ge.trans
      (sup_le (fun x hx => by have := LinearMap.congr_fun e ⟨x, hx⟩; exact this) fun x hx => (Submodule.mem_dualAnnihilator _).1 φ.2 x hx)))))
  let T : Fin n ⊕ (Fin n → unitary 𝕜) → KFiniteEnd σ := Sum.elim (fun a => DL σ (DiagonalMatrixUnit 𝕜 a)) fun z => kL σ (dK_mem_KU z)
  have kk : ∀ z z' y, kV σ (dK_mem_KU z) (kV σ (dK_mem_KU z') y) = kV σ (dK_mem_KU (z * z')) y := fun z z' y =>
    Subtype.ext (by simp only [kV, map_mul]; rfl)
  have ak : ∀ a z y, kV σ (dK_mem_KU z) (DL σ (DiagonalMatrixUnit 𝕜 a) y) = DL σ (DiagonalMatrixUnit 𝕜 a) (kV σ (dK_mem_KU z) y) := fun a z y => by
    rw [D_K, DiagonalMatrixUnit, Ad_dK_single, mul_one, (z a).2.2]
  have cm : ∀ i j y, T i (T j y) = T j (T i y) := by
    rintro (a | z) (b | z') y
    · show DL σ _ (DL σ _ y) = DL σ _ (DL σ _ y)
      rw [lieAction_comm_bracket, show DiagonalMatrixUnit 𝕜 a * DiagonalMatrixUnit 𝕜 b - DiagonalMatrixUnit 𝕜 b * DiagonalMatrixUnit 𝕜 a = 0 by simp [HH_eq_hD_single, hD, diagonal_mul_diagonal, mul_comm], map_zero,
        LinearMap.zero_apply, zero_add]
    · exact (ak a z' y).symm
    · exact ak b z y
    · exact (kk z z' y).trans (mul_comm z z' ▸ (kk z' z y).symm)
  have g : ∀ i j c y, i < j → DL σ (single i j c) y ∈ nV σ := fun i j c y ij => Submodule.subset_span ⟨i, j, c, y, ij, rfl⟩
  have st : ∀ i, nV σ ≤ (nV σ).comap (T i) := fun l => Submodule.span_le.2 (by
    rintro _ ⟨i, j, c, y, ij, rfl⟩
    rcases l with a | z
    · show DL σ _ (DL σ _ y) ∈ nV σ
      rw [lieAction_comm_bracket, show DiagonalMatrixUnit 𝕜 a * single i j c - single i j c * DiagonalMatrixUnit 𝕜 a =
        single i j ((if a = i then c else 0) - if a = j then c else 0) from ?_]
      · exact add_mem (g _ _ _ _ ij) (g _ _ _ _ ij)
      · ext p q
        simp only [HH_eq_hD_single, hD, Matrix.sub_apply, diagonal_mul, mul_diagonal, single_apply, Pi.single_apply]
        by_cases e : i = p ∧ j = q
        · obtain ⟨rfl, rfl⟩ := e
          by_cases x : i = a <;> by_cases y : j = a <;> simp [x, y, eq_comm]
        · simp [e]
    · show kV σ (dK_mem_KU z) (DL σ _ y) ∈ nV σ
      rw [D_K, Ad_dK_single]; exact g _ _ _ _ ij)
  obtain ⟨f, f0, f1⟩ := (nV σ).exists_le_ker_of_lt_top (nV_ne_top σ).lt_top
  obtain ⟨lam, l1, l0, l2⟩ := common_eig (fun i => (T i).dualMap) (fun i j => LinearMap.ext fun φ => LinearMap.ext fun y =>
    congrArg φ (cm j i y)) Λ ((Submodule.ne_bot_iff _).2 ⟨f, (Submodule.mem_dualAnnihilator _).2 f1, f0⟩)
    fun i φ h => (Submodule.mem_dualAnnihilator _).2 fun y hy => (Submodule.mem_dualAnnihilator _).1 h _ (st i hy)
  choose c hc using l2
  have hc' : ∀ i y, lam (T i y) = c i * lam y := fun i => DFunLike.congr_fun (hc i)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 l0
  refine ⟨lam, fun a => c (.inl a), ⟨⟨fun z => c (.inr z), mul_right_cancel₀ hy ?_⟩, fun z z' => mul_right_cancel₀ hy ?_⟩,
    l0, fun i j c y ij => (Submodule.mem_dualAnnihilator _).1 l1 _ (g _ _ _ _ ij), fun a => hc' (.inl a), fun z => hc' (.inr z)⟩
  · rw [← hc', one_mul]; congr 1
    exact Subtype.ext (by simp [T, kL, kV])
  · rw [← hc', mul_comm (c _) (c _), mul_assoc, ← hc', ← hc']
    exact congrArg lam ((kk z z' y).symm.trans (cm (.inr z) (.inr z') y))
theorem Eig.diff {lam μ θ} (h : Eig σ lam μ θ) (a) (w : 𝕜) (hw : star w = -w) (γ : ℝ → unitary 𝕜)
    (hγ : ∀ t, (γ t : 𝕜) = NormedSpace.exp ((t : 𝕜) * w)) : DifferentiableAt ℝ (fun t => θ (Pi.mulSingle a (γ t))) 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h.ne
  have hY : (diagonal (Pi.single a w) : Mx 𝕜 n)ᴴ = -diagonal (Pi.single a w) := by
    rw [diagonal_conjTranspose, diagonal_neg]; congr 1; funext b
    by_cases e : b = a <;> simp [e, hw, -RCLike.star_def]
  refine ((lam_d σ lam hY y).differentiableAt.mul_const (lam y)⁻¹).congr_of_eventuallyEq (.of_forall fun t => ?_)
  have e : matrixExpGL (diagonal (Pi.single a w) : Mx 𝕜 n) t = dK (Pi.mulSingle a (γ t)) := Units.ext (by
    rw [expG_diagonal_val]; refine congrArg diagonal (funext fun b => ?_)
    by_cases e : b = a <;> simp [e, hγ])
  refine (eq_mul_inv_iff_mul_eq₀ hy).2 ((h.mm _ y).symm.trans (congrArg lam (Subtype.ext ?_)))
  simp only [kV, e]
end LocalHarmonicAnalysis.Lr.C
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.C
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
open AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem riesz (ψ : KFiniteVectorSpace σ →ₗ[ℂ] ℂ) (T : Submodule ℂ (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ)) [FiniteDimensional ℂ T]
    (h : ∀ y, (fun k : UnitaryMaximalCompact 𝕜 (Fin n) => ψ (kV σ (inv_mem k.2) y)) ∈ T) : ∃ v : KFiniteVectorSpace σ, ∀ u : KFiniteVectorSpace σ, ⟪v.1, u.1⟫_ℂ = ψ u := by
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ 𝕜 n) σ T
  have := fd_comap σ W
  have key : ∀ U : Submodule ℂ (KFiniteVectorSpace σ), FiniteDimensional ℂ U → Ks σ U →
      ∃ a ∈ W.comap (KFiniteVectorSpace σ).subtype, ∀ w ∈ U, ⟪a.1, w.1⟫_ℂ = ψ w := fun U _ hU => by
    obtain ⟨a, a1, a2⟩ := rz σ ψ U
    refine ⟨a, hW _ fun y => ?_, a2⟩
    obtain ⟨z, z1, z2⟩ := (U.map (KFiniteVectorSpace σ).subtype).starProjection_apply_mem y
    convert h z using 2 with k
    have := (U.map (KFiniteVectorSpace σ).subtype).sub_starProjection_mem_orthogonal y _ ⟨_, hU _ k.2 _ a1, rfl⟩
    rw [inner_sub_right, sub_eq_zero, ← z2] at this
    exact this.trans ((in_inv σ _ _ _).trans (a2 _ (hU _ (inv_mem k.2) _ z1)))
  obtain ⟨U, f, le, hU⟩ := ex_W σ (W.comap (KFiniteVectorSpace σ).subtype)
  obtain ⟨a, a1, a2⟩ := key U f hU
  refine ⟨a, fun u => ?_⟩
  obtain ⟨U', f', le', hU'⟩ := ex_W σ (U ⊔ ℂ ∙ u)
  obtain ⟨b, b1, b2⟩ := key U' f' hU'
  have m := sub_mem (le a1) (le b1)
  have : a.1 - b.1 = 0 := inner_self_eq_zero.1 ((inner_sub_left _ _ _).trans (sub_eq_zero.2
    ((a2 _ m).trans (b2 _ (le' (Submodule.mem_sup_left m))).symm)))
  rw [sub_eq_zero.1 this]
  exact b2 _ (le' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
theorem continuous_of_smoothG₂ {f : GL (Fin n) 𝕜 → ℂ} (h : SmoothG f) : Continuous f :=
  smoothG_continuous_comp h fun a b => Units.continuous_val.matrix_elem a b
theorem integrable_maximalCompact_of_continuous {F : MaximalCompactGL 𝕜 n → ℂ} (h : Continuous F) : Integrable F (hm _) :=
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  h.integrable_of_hasCompactSupport (.of_compactSpace _)
theorem inv_lie (hI : Inv 𝕜) {F : GL (Fin n) 𝕜 → ℂ} (h : SmoothG F) (e : EqD F) (X) :
    ∫ k : MaximalCompactGL 𝕜 n, lD X F k ∂hm _ = 0 := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have c : ∀ {F : GL (Fin n) 𝕜 → ℂ}, SmoothG F → Continuous fun p : ℝ × MaximalCompactGL 𝕜 n => F (p.2 * matrixExpGL X p.1) := fun h =>
    (continuous_of_smoothG₂ h).comp ((continuous_subtype_val.comp continuous_snd).mul ((continuous_expG X).comp continuous_fst))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn
    (c (smoothG_lieDerivative h X)).continuousOn
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := hm (MaximalCompactGL 𝕜 n)) (bound := fun _ => C)
    (F := fun t k => F (k * matrixExpGL X t)) (F' := fun t k => lD X F (k * matrixExpGL X t)) (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    (.of_forall fun t => (integrable_maximalCompact_of_continuous ((c h).comp (.prodMk_right t))).1) (integrable_maximalCompact_of_continuous ((c h).comp (.prodMk_right 0)))
    (integrable_maximalCompact_of_continuous ((c (smoothG_lieDerivative h X)).comp (.prodMk_right 0))).1 (.of_forall fun k t ht => hC (t, k) ⟨ht, trivial⟩)
    (integrable_const _) (.of_forall fun k s _ => by
      have a := hasDerivAt_lD_of_smoothG h X (k * matrixExpGL X s)
      rw [← sub_self s] at a
      refine (a.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp only [mul_assoc, ← expG_add, add_sub_cancel])).2
  simp only [hI n F (continuous_of_smoothG₂ h) e, expG_zero, mul_one] at d
  exact d.unique (hasDerivAt_const _ _)
variable {σ} {lam : KFiniteVectorSpace σ →ₗ[ℂ] ℂ} {μ : Fin n → ℂ} {θ : (Fin n → unitary 𝕜) →* ℂ} {χ : Fin n → 𝕜 → ℂ}
theorem Eig.ex_S (h : Eig σ lam μ θ) (hE : Ext 𝕜) (q : ∀ a, IsQuasiCharacter₂ (χ a)) (e : ∀ a z, χ a z.1 = θ (Pi.mulSingle a z)) (u : KFiniteVectorSpace σ) :
    ∃ f ∈ PrincipalSeriesSubmodule₂ χ, ∀ k hk, f k = lam (kV σ (k := k) hk u) := by
  obtain ⟨a, ha⟩ := ex_a σ lam u
  have F : ∀ k hk, ⟪a, σ.ρ k u.1⟫_ℂ = lam (kV σ (k := k) hk u) := fun k hk => ha (kV σ hk u) (kSpan_invariant σ _ k hk _ (mem_kSpan_self σ _))
  obtain ⟨f, -, f1, -, f2⟩ := (hE n).2.2 χ (fun g => ⟪a, σ.ρ g u.1⟫_ℂ) q fun t ht ht' k hk => by
    obtain ⟨z, rfl⟩ := exists_eq_dK_of_blockTriangular ht ht'
    have : ∏ a, χ a ((dK z).val a a) = θ z := by
      conv_rhs => rw [← Finset.univ_prod_mulSingle z, map_prod]
      exact Finset.prod_congr rfl fun a _ => (congrArg (χ a) (diagonal_apply_eq _ a)).trans (e a _)
    rw [F _ (mul_mem ht hk), F _ hk, this, ← h.mm]
    exact congrArg lam (Subtype.ext ((ur σ).mul _ _ _))
  refine ⟨f, f2 (coef_smooth σ u.2 a) ?_, fun k hk => (f1 k hk).trans (F k hk)⟩
  have : FiniteDimensional ℂ (sp σ u.1) := u.2
  refine Submodule.finiteDimensional_of_le (S₂ := (sp σ u.1).map (LinearMap.pi fun x : MaximalCompactGL 𝕜 n =>
    (innerSL ℂ a).toLinearMap ∘ₗ (rL σ x.1).toLinearMap)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, kSpan_invariant σ _ k k.2 _ (mem_kSpan_self σ _), funext fun x => congrArg (⟪a, ·⟫_ℂ) ((ur σ).mul _ _ _).symm⟩
theorem Eig.lie (h : Eig σ lam μ θ) (q : ∀ a, χ a 1 = 1)
    (e : ∀ a (t : ℝ), χ a (Real.exp t : ℝ) = Complex.exp (t * (μ a - dk 𝕜 * rhoB n a))) {u : KFiniteVectorSpace σ} {f} (hf : f ∈ PrincipalSeriesSubmodule₂ χ)
    (f1 : ∀ k hk, f k = lam (kV σ (k := k) hk u)) (X k) (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : lD X f k = lam (kV σ hk (DL σ X u)) := by
  have key : ∀ Z z, HasDerivAt (fun t => f (matrixExpGL Z t * k)) z 0 → lD (Ad k⁻¹ Z) f k = z := fun Z z d => lD_eq_of_hasDerivAt (by
    convert d using 3 with t
    show k * matrixExpGL ((k⁻¹).val * Z * (k⁻¹⁻¹).val) t = _
    rw [expG_conj]; group)
  let P : Submodule ℝ (Mx 𝕜 n) := LinearMap.eqLocus (LinearMap.proj k ∘ₗ lX hf.1 ∘ₗ Ad k⁻¹)
    (lam.restrictScalars ℝ ∘ₗ (DL σ).flip (kV σ hk u))
  have mP : ∀ Z, Z ∈ P ↔ lD (Ad k⁻¹ Z) f k = lam (DL σ Z (kV σ hk u)) := fun Z => Iff.rfl
  have all : ∀ Z, Z ∈ P := fun Z => by
    rw [← sub_add_cancel Z (prA Z)]
    refine add_mem (sub_prA_mem_of_skew_of_single P (fun Y hY => (mP _).2 (key _ _ ?_)) (fun i j c ij => (mP _).2 (key _ _ ?_)) Z)
      (P.sum_mem fun a _ => P.smul_mem _ ((mP _).2 (key _ _ ?_)))
    · refine (lam_d σ lam hY (kV σ hk u)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      exact (f1 _ (mul_mem (sk_K hY t) hk)).trans (congrArg lam (Subtype.ext ((ur σ).mul _ _ _)))
    · rw [h.nn _ _ _ _ ij]
      refine (hasDerivAt_const (0 : ℝ) (f k)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      beta_reduce
      rw [hf.2.2 _ _ (by
        rw [exp_n ij.ne]; exact blockTriangular_one.add (blockTriangular_single (b := id) ij.le _)), exp_n ij.ne]
      have : ∀ a, (1 + single i j ((t : 𝕜) * c) : Mx 𝕜 n) a a = 1 := fun a => by
        rw [Matrix.add_apply, single_apply, if_neg (by omega)]; simp
      simp [this, q]
    · rw [h.aa, ← f1 k hk]
      have d : HasDerivAt (fun t : ℝ => Complex.exp (t * μ a) * f k) (μ a * f k) 0 := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (μ a)).cexp).mul_const (f k)
      refine d.congr_of_eventuallyEq (.of_forall fun t => ?_)
      beta_reduce
      rw [hf.2.2 _ _ (by rw [HH_eq_hD_single, expG_hD_val]; exact blockTriangular_diagonal _), HH_eq_hD_single, expG_hD_val]
      congr 1
      rw [Finset.prod_eq_single a (fun b _ x => by simp [hD, x, q]) (by simp)]
      simp only [hD, diagonal_apply_eq, Pi.single_eq_same, mul_one, e, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _),
        ofReal_cpow_eq_exp_log (Real.exp_pos _), Real.log_exp, ← Complex.exp_add]
      congr 1; simp only [dk]; ring
  have := (mP _).1 (all (Ad k X))
  rwa [show Ad k⁻¹ (Ad k X) = X by simp [Ad, mul_assoc], ← D_K] at this
end LocalHarmonicAnalysis.Lr.C
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.C
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
open AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem eqD {χ χ' : Fin n → 𝕜 → ℂ} (e : ∀ a x, x ≠ 0 → conj (χ a x) * χ' a x = 1) {f f'} (h : f ∈ PrincipalSeriesSubmodule₂ χ) (h' : f' ∈ PrincipalSeriesSubmodule₂ χ') :
    EqD (star f * f') := fun b g hb => by
  simp only [Pi.mul_apply, Pi.star_apply, h.2.2 b g hb, h'.2.2 b g hb, star_mul', RCLike.star_def, map_prod]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have p := norm_pos_iff.2 (tri_ne hb a)
  rw [map_mul, mul_mul_mul_comm, e a _ (tri_ne hb a), one_mul]
  simp only [ofReal_cpow_eq_exp_log p, ← Complex.exp_conj, ← Complex.exp_add, rhoB, dk]
  congr 1
  simp only [map_mul, map_sub, map_div₀, map_natCast, Complex.conj_ofReal, map_one, map_ofNat]; ring
theorem fdT {W V K : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup V] [Module ℂ V]
    (B : W →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (w : K → W) :
    ∃ T : Submodule ℂ (K → ℂ), FiniteDimensional ℂ T ∧ ∀ y, (fun k => B (w k) y) ∈ T := by
  let b := Module.finBasis ℂ W
  let T := Submodule.span ℂ (range fun j k => conj (b.repr (w k) j))
  refine ⟨T, FiniteDimensional.span_of_finite _ (finite_range _), fun y => ?_⟩
  convert T.sum_mem (t := Finset.univ) fun j _ => T.smul_mem (B (b j) y) (Submodule.subset_span ⟨j, rfl⟩) using 1
  funext k
  conv_lhs => rw [← b.sum_repr (w k)]
  simp [map_sum, mul_comm, -Module.Basis.sum_repr]
set_option maxHeartbeats 600000 in
theorem casselman_exists_maps_principalSeries (hE : Ext 𝕜) (hI : Inv 𝕜) {I : Type} (ch : I → 𝕜 → ℂ)
    (hf : ∀ (θ : unitary 𝕜 →* ℂ) (s : ℂ), (∀ w : 𝕜, star w = -w → ∀ γ : ℝ → unitary 𝕜,
      (∀ t, (γ t : 𝕜) = NormedSpace.exp ((t : 𝕜) * w)) → DifferentiableAt ℝ (fun t => θ (γ t)) 0) →
      ∃ i i', IsQuasiCharacter₂ (ch i) ∧ IsQuasiCharacter₂ (ch i') ∧ (∀ z : unitary 𝕜, ch i z = θ z) ∧ (∀ z : unitary 𝕜, ch i' z = θ z) ∧
        (∀ t : ℝ, ch i' (Real.exp t : ℝ) = Complex.exp (t * s)) ∧ ∀ x, x ≠ 0 → conj (ch i x) * ch i' x = 1)
    {a : σ.E} (ha : a ≠ 0) : ∃ i : Fin n → I, Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun b => ch (i b)) (MatrixCoefficientModule σ a) := by
  obtain ⟨lam, μ, θ, h⟩ := ex_lam σ
  choose i i' q q' e e' e2 e3 using fun b => hf (θ.comp (MonoidHom.mulSingle (fun _ => unitary 𝕜) b)) (μ b - dk 𝕜 * rhoB n b) (h.diff σ b)
  refine ⟨i, ?_⟩
  set P := PrincipalSeriesSubmodule₂ fun b => ch (i b)
  choose S S1 S2 using h.ex_S (χ := fun b => ch (i' b)) hE q' e'
  have c : ∀ (f : P) (u : KFiniteVectorSpace σ), Integrable (fun k : MaximalCompactGL 𝕜 n => conj (f.1 k) * lam (kV σ k.2 u)) (hm _) := fun f u => by
    simp only [← S2]
    exact integrable_maximalCompact_of_continuous ((continuous_of_smoothG₂ (smoothG_mul (smoothG_star f.2.1) (S1 u).1)).comp continuous_subtype_val)
  let B : P →ₛₗ[starRingEnd ℂ] KFiniteVectorSpace σ →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ (RingHom.id ℂ)
    (fun f u => ∫ k : MaximalCompactGL 𝕜 n, conj (f.1 k) * lam (kV σ k.2 u) ∂hm _)
    (fun f g u => by rw [← integral_add (c f u) (c g u)]; simp [add_mul])
    (fun z f u => by rw [smul_eq_mul, ← integral_const_mul]; simp [mul_assoc])
    (fun f u v => by
      rw [← integral_add (c f u) (c f v)]; exact integral_congr_ae (.of_forall fun k => by
        simp only [← mul_add, ← map_add]; exact congrArg (fun x => _ * lam x) (map_add (kL σ k.2) u v)))
    (fun z f u => by
      rw [smul_eq_mul, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun k => by
        simp only [show kV σ k.2 (z • u) = z • kV σ k.2 u from map_smul (kL σ k.2) z u]; simp [mul_left_comm]))
  have Ba : ∀ f u, B f u = ∫ k : MaximalCompactGL 𝕜 n, conj (f.1 k) * lam (kV σ k.2 u) ∂hm _ := fun _ _ => rfl
  have BK : ∀ (f : P) k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) u, B ⟨_, rightTranslate_mem_principalSeriesKFinite f.2 hk⟩ u = B f (kV σ (inv_mem hk) u) := fun f k hk u => by
    have := hI n _ (continuous_of_smoothG₂ (smoothG_mul (smoothG_star f.2.1) (S1 (kV σ (inv_mem hk) u)).1)) (eqD e3 f.2 (S1 _)) k
    simp only [Ba, ← S2]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) this
    simp only [Pi.mul_apply, S2 _ _ (mul_mem x.2 hk), S2 _ _ x.2]
    exact congrArg₂ (· * ·) rfl (congrArg lam (Subtype.ext (by simp only [kV, ← (ur σ).mul, mul_inv_cancel_right])))
  have BD : ∀ (f : P) X u, B ⟨_, lie_lD_mem_prin f.2 X⟩ u = -B f (DL σ X u) := fun f X u => by
    rw [eq_neg_iff_add_eq_zero, Ba, Ba, ← integral_add (c _ _) (c _ _),
      ← inv_lie hI (smoothG_mul (smoothG_star f.2.1) (S1 u).1) (eqD e3 f.2 (S1 _)) X]
    refine integral_congr_ae (.of_forall fun k => (lD_eq_of_hasDerivAt ?_).symm)
    have := (hasDerivAt_lD_of_smoothG f.2.1 X k).star.fun_mul (hasDerivAt_lD_of_smoothG (S1 u).1 X k)
    rw [h.lie (fun b => (q' b).one) e2 (S1 u) (S2 u) X k k.2] at this
    simpa [expG_zero, S2 _ _ k.2] using this
  have ex : ∀ f : P, ∃ v : KFiniteVectorSpace σ, ∀ u : KFiniteVectorSpace σ, ⟪v.1, u.1⟫_ℂ = B f u := fun f => by
    let W := Submodule.span ℂ ((fun k => rt k f.1) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _))
    have : FiniteDimensional ℂ W := f.2.2.1
    have le : W ≤ P := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact rightTranslate_mem_principalSeriesKFinite f.2 hk)
    obtain ⟨T, fd, hT⟩ := fdT (B.comp (Submodule.inclusion le)) fun k : UnitaryMaximalCompact 𝕜 (Fin n) => ⟨_, rightTranslate_mem_span_translates f.1 k.2⟩
    refine riesz σ _ T fun y => ?_
    rw [← funext fun k : UnitaryMaximalCompact 𝕜 (Fin n) => BK f k k.2 y]
    exact hT y
  choose T0 hT using ex
  have ext : ∀ {v v' : KFiniteVectorSpace σ}, (∀ u : KFiniteVectorSpace σ, ⟪v.1, u.1⟫_ℂ = ⟪v'.1, u.1⟫_ℂ) → v = v' := fun h => ext_inner_right ℂ h
  let T1 : P →ₗ[ℂ] KFiniteVectorSpace σ :=
    { toFun := T0
      map_add' := fun f g => ext fun u => by simp [hT, inner_add_left]
      map_smul' := fun z f => ext fun u => by simp [hT, inner_smul_left, mul_comm] }
  obtain ⟨T, hT'⟩ := LinearMap.exists_extend (cf σ 1 a ∘ₗ T1)
  have Ta : ∀ f (hf : f ∈ P), T f = cf σ 1 a (T0 ⟨f, hf⟩) := fun f hf => DFunLike.congr_fun hT' ⟨f, hf⟩
  have c1 : Ch (1 : GL (Fin n) 𝕜 → ℂ) := ⟨smoothG_const 1, by simp, by simp⟩
  refine ⟨T, fun f hf => ⟨⟨_, (Ta f hf).symm⟩, fun k hk => ?_, fun X g => ?_⟩, ?_⟩
  · rw [Ta _ (rightTranslate_mem_principalSeriesKFinite hf hk), Ta _ hf]
    refine Eq.trans (congrArg _ (ext fun u => ?_)) (rt_cf_eq_cf_kV σ c1 a hk _).symm
    rw [hT, BK ⟨f, hf⟩ k hk, ← hT]; exact (in_inv σ _ _ _).symm
  · have : T (lD X f) = lD X (T f) := by
      rw [Ta _ (lie_lD_mem_prin hf X), Ta _ hf, lD_cf_eq_cf_DL_add σ c1, show lD X (1 : GL (Fin n) 𝕜 → ℂ) 1 = 0 from lD_eq_of_hasDerivAt (hasDerivAt_const _ _),
        zero_smul, add_zero]
      refine congrArg _ (ext fun u => ?_)
      rw [hT, BD ⟨f, hf⟩, ← hT]; exact (D_skew σ X u _).symm
    rw [show lieDerivativeAlong _ X f = lD X f from rfl, this, Ta _ hf]
    exact hasDerivAt_lD_of_smoothG (smoothG_mul c1.sm (coef_smooth σ (T0 ⟨f, hf⟩).2 a)) X g
  · obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h.ne
    obtain ⟨f, hf, f1⟩ := h.ex_S (χ := fun b => ch (i b)) hE q e y
    refine ⟨f, hf, fun z => ?_⟩
    have z0 := matrixCoefficient_injective σ c1 ha (((Ta f hf).symm.trans z).trans (map_zero _).symm)
    have := hT ⟨f, hf⟩ y
    rw [z0, Ba] at this
    simp only [← f1, RCLike.conj_mul, Submodule.coe_zero, inner_zero_left] at this
    have hh := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
    have p := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := hm (MaximalCompactGL 𝕜 n)) (f := fun k => ‖f k.1‖ ^ 2) (x := 1)
      (((continuous_of_smoothG₂ hf.1).comp continuous_subtype_val).norm.pow 2) (.of_compactSpace _) (fun _ => sq_nonneg _)
      (pow_ne_zero _ (norm_ne_zero_iff.2 (by
        show f 1 ≠ 0
        rw [f1 _ (one_mem _), show kV σ (one_mem _) y = y from Subtype.ext ((ur σ).one _)]; exact hy)))
    refine p.ne' (Complex.ofReal_injective ?_)
    rw [← integral_complex_ofReal]
    simpa using this.symm
end LocalHarmonicAnalysis.Lr.C
end
end
section
noncomputable section
namespace LocalHarmonicAnalysis.Lr
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def AdjacentCharacterExchangeComplex : Prop := ∀ (n : ℕ) (M : Submodule ℂ (G ℂ n → ℂ)) (k : Fin n → ℤ) (u : Fin n → ℂ) (i j : Fin n),
  i.val + 1 = j.val → (u i).re = (u j).re → Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun a => chC (k a) (u a)) M →
    Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun a => chC (k (Equiv.swap i j a)) (u (Equiv.swap i j a))) M
def UnitaryPrincipalSeriesIrreducible : Prop := ∀ (n : ℕ) (χ : Fin n → ℂ → ℂ), (∀ a, IsQuasiCharacter₂ (χ a)) → (∀ a x, x ≠ 0 → ‖χ a x‖ = 1) →
  ∀ f₀ f : G ℂ n → ℂ, Continuous f₀ → Continuous f → Eqv χ f₀ → Eqv χ f → pr f₀ f = 0 → f₀ = 0 ∨ f = 0
def TemperedParameterInjectiveComplex : Prop := ∀ (n : ℕ) (σ σ' : URep (G ℂ n)) (a : σ.E) (a' : σ'.E) (φ : Multiset (ℤ × ℂ)), a ≠ 0 → a' ≠ 0 →
  (∀ x ∈ φ, x.2.re = 0) → HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule σ a) φ → HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule σ' a') φ →
    Maps (MonoidHom.id _) (MatrixCoefficientModule σ a) (MatrixCoefficientModule σ' a')
end LocalHarmonicAnalysis.Lr
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.F
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section riesz
variable {K V E : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem map_mem_span_orbit {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : K →* Module.End ℂ V) (v : V) (k : K) :
    ∀ x ∈ Submodule.span ℂ (range fun k => ρ k v), ρ k x ∈ Submodule.span ℂ (range fun k => ρ k v) :=
  (Submodule.span_le (p := (Submodule.span ℂ (range fun k => ρ k v)).comap (ρ k))).2 (by
    rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨k * a, by simp⟩)
theorem st_hull (ρ : K →* Module.End ℂ V) (fin : ∀ v, FiniteDimensional ℂ (Submodule.span ℂ (range fun k => ρ k v)))
    (Z : Submodule ℂ V) [FiniteDimensional ℂ Z] : ∃ N : Submodule ℂ V, FiniteDimensional ℂ N ∧ Z ≤ N ∧ ∀ k, ∀ x ∈ N, ρ k x ∈ N := by
  let b := Module.finBasis ℂ Z
  refine ⟨⨆ i, Submodule.span ℂ (range fun k => ρ k (b i).1), inferInstance, fun u hu => ?_, fun k => ?_⟩
  · rw [show u = ∑ i, b.repr ⟨u, hu⟩ i • (b i).1 from
      (congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)).symm.trans (by simp only [Submodule.coe_sum, Submodule.coe_smul])]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i
      (Submodule.subset_span ⟨1, by simp⟩))
  · exact fun x hx => Submodule.mem_comap.1 (iSup_le (a := Submodule.comap (ρ k) _) (fun i x hx =>
      Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i (map_mem_span_orbit ρ _ k x hx))) hx)
theorem riesz (ρ : K →* Module.End ℂ V) (τ : K →* Module.End ℂ E)
    (ρu : ∀ k a b, ⟪ρ k a, b⟫_ℂ = ⟪a, ρ k⁻¹ b⟫_ℂ) (τu : ∀ k a b, ⟪τ k a, b⟫_ℂ = ⟪a, τ k⁻¹ b⟫_ℂ)
    (fin : ∀ v, FiniteDimensional ℂ (Submodule.span ℂ (range fun k => ρ k v))) (ev : V →ₗ[ℂ] ℂ)
    (hev : ∀ v, (∀ k, ev (ρ k v) = 0) → v = 0) (T : V →ₗ[ℂ] E) (hT : ∀ k v, T (ρ k v) = τ k (T v)) (u : E)
    (hu : FiniteDimensional ℂ (Submodule.span ℂ (range fun k => τ k u))) : ∃ f₀, ∀ f, ⟪u, T f⟫_ℂ = ⟪f₀, f⟫_ℂ := by
  set U := Submodule.span ℂ (range fun k => τ k u)
  let o : K → U := fun k => ⟨τ k u, Submodule.subset_span ⟨k, rfl⟩⟩
  let W : Submodule ℂ (K → ℂ) := LinearMap.range (LinearMap.pi fun k => (Module.Dual.eval ℂ U (o k)))
  let r : V →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun k => ev ∘ₗ ρ k
  have ri : Injective r := (injective_iff_map_eq_zero _).2 fun v h => hev v (congrFun h)
  let Z := W.comap r
  have : FiniteDimensional ℂ Z := Module.Finite.of_injective (r.restrict (p := Z) (q := W) fun x h => h) fun a b e =>
    Subtype.ext (ri (congrArg Subtype.val e))
  have key : ∀ N : Submodule ℂ V, FiniteDimensional ℂ N → (∀ k, ∀ x ∈ N, ρ k x ∈ N) →
      ∃ h ∈ Z, ∀ x ∈ N, ⟪u, T x⟫_ℂ = ⟪h, x⟫_ℂ := fun N _ hN => by
    let H := LinearMap.adjoint (U.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ N.subtype)
    have hH : ∀ (y : U) (x : N), ⟪(H y).1, x.1⟫_ℂ = ⟪y.1, T x.1⟫_ℂ := fun y x =>
      (LinearMap.adjoint_inner_left _ x y).trans (by simp)
    have e : ∀ k, ρ k (H (o 1)).1 = (H (o k)).1 := fun k => congrArg Subtype.val (ext_inner_right ℂ
      (x := (⟨_, hN k _ (H (o 1)).2⟩ : N)) fun x => by
        show ⟪ρ k _, x.1⟫_ℂ = ⟪(H _).1, x.1⟫_ℂ
        rw [ρu, hH _ ⟨_, hN k⁻¹ _ x.2⟩, hH, hT]
        simp [o, τu])
    exact ⟨H (o 1), ⟨ev ∘ₗ N.subtype ∘ₗ H, funext fun k => congrArg ev (e k).symm⟩, fun x hx => by
      rw [hH _ ⟨x, hx⟩]; simp [o]⟩
  obtain ⟨N, n1, n2, n3⟩ := st_hull ρ fin Z
  obtain ⟨h, h1, h2⟩ := key N n1 n3
  refine ⟨h, fun f => ?_⟩
  obtain ⟨N', m1, m2, m3⟩ := st_hull ρ fin (N ⊔ Submodule.span ℂ {f})
  obtain ⟨h', h1', h2'⟩ := key N' m1 m3
  have m := n2 (sub_mem h1 h1')
  have : h - h' = 0 := inner_self_eq_zero (𝕜 := ℂ).1 (by
    rw [inner_sub_left, ← h2 _ m, ← h2' _ (m2 (Submodule.mem_sup_left m)), sub_self])
  rw [sub_eq_zero.1 this]
  exact h2' _ (m2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)))
end riesz
theorem eq_zero_near_of_factorial_bound {f : ℕ → ℝ → ℂ} (hd : ∀ m t, HasDerivAt (f m) (f (m + 1) t) t) {C R : ℝ} (hR : 0 < R)
    (hb : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, ‖f m t‖ ≤ C * R ^ m * m !) {s : ℝ} (h0 : ∀ m, f m s = 0) {t} (s0 : 0 ≤ s) (t1 : t ≤ 1)
    (h1 : s ≤ t) (h2 : t ≤ s + 1 / (4 * R)) (m) : f m t = 0 := by
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0 0 (by simp))
  have k : ∀ k m, ∀ x ∈ Icc s t, ‖f m x‖ ≤ C * R ^ (m + k) * (m + k)! / k ! * (x - s) ^ k := fun k => by
    induction k with
    | zero => exact fun m x h => by simpa using hb m x ⟨s0.trans h.1, h.2.trans t1⟩
    | succ k ih =>
      intro m
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := f (m + 1))
        (B' := fun x => C * R ^ (m + 1 + k) * (m + 1 + k)! / k ! * (x - s) ^ k)
        (fun x _ => (hd m x).continuousAt.continuousWithinAt) (fun x _ => (hd m x).hasDerivWithinAt) (by simp [h0])
        (fun x => ?_) fun x hx => ih (m + 1) x (Ico_subset_Icc_self hx)
      refine (((hasDerivAt_id x).sub_const s).fun_pow (k + 1)).const_mul _ |>.congr_deriv ?_
      rw [Nat.factorial_succ k, show m + (k + 1) = m + 1 + k by ring]
      simp only [id]; push_cast; field_simp
  have lim : Tendsto (fun k : ℕ => C * (2 * R) ^ m * m ! * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      (C * (2 * R) ^ m * m !)
  refine norm_le_zero_iff.1 (ge_of_tendsto' lim fun j => (k j m t ⟨h1, le_rfl⟩).trans ?_)
  have a : ((m + j)! : ℝ) / j ! ≤ 2 ^ (m + j) * m ! := by
    rw [div_le_iff₀ (by positivity), ← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
    gcongr
    exact_mod_cast Nat.choose_le_two_pow _ _
  have b : (t - s) ^ j ≤ (1 / (4 * R)) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) _
  calc _ ≤ C * R ^ (m + j) * (2 ^ (m + j) * m !) * (1 / (4 * R)) ^ j := by
        rw [mul_div_assoc]; gcongr
    _ = C * (2 * R) ^ m * m ! * (2 * R * (1 / (4 * R))) ^ j := by rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
    _ = _ := by congr 2; field_simp; norm_num
theorem eq_zero_of_deriv_factorial_bound {f : ℕ → ℝ → ℂ} (hd : ∀ m t, HasDerivAt (f m) (f (m + 1) t) t) {C R : ℝ} (hR : 0 < R)
    (hb : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, ‖f m t‖ ≤ C * R ^ m * m !) (h0 : ∀ m, f m 0 = 0) : f 0 1 = 0 := by
  have : ∀ j : ℕ, ∀ t, 0 ≤ t → t ≤ 1 → t ≤ j * (1 / (4 * R)) → ∀ m, f m t = 0 := fun j => by
    induction j with
    | zero => exact fun t a _ b m => by rw [le_antisymm (by simpa using b) a, h0]
    | succ j ih =>
      intro t a a1 b
      by_cases c : t ≤ j * (1 / (4 * R))
      · exact ih t a a1 c
      · exact eq_zero_near_of_factorial_bound hd hR hb (ih _ (by positivity) ((not_le.1 c).le.trans a1) le_rfl) (by positivity) a1
          (not_le.1 c).le (by push_cast at b; linarith)
  obtain ⟨j, hj⟩ := exists_nat_ge (4 * R)
  exact this j 1 zero_le_one le_rfl (by rwa [mul_one_div, one_le_div (by positivity)]) 0
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (D : Mx 𝕜 n →ₗ[ℝ] V →ₗ[ℂ] V)
theorem fd_bd' (S : Submodule ℂ V) [FiniteDimensional ℂ S] :
    ∃ C, 0 ≤ C ∧ ∀ (X : Mx 𝕜 n), ∀ w ∈ S, ‖D X w‖ ≤ C * ‖X‖ * ‖w‖ := by
  obtain ⟨C, h0, h⟩ := lin_bd (R := ℝ) (V := Mx 𝕜 n) (W := S →L[ℂ] V)
    { toFun := fun X => LinearMap.toContinuousLinearMap (D X ∘ₗ S.subtype)
      map_add' := fun X Y => by ext; simp
      map_smul' := fun c X => by ext; simp }
  exact ⟨C, h0, fun X w hw => ((LinearMap.toContinuousLinearMap (D X ∘ₗ S.subtype)).le_opNorm ⟨w, hw⟩).trans
    (mul_le_mul_of_nonneg_right (h X) (norm_nonneg _))⟩
def Gr' (N : ℝ) (w : V) : Prop := ∀ i, ∃ C, ∀ m, ‖(D (yy i) ^ m) w‖ ≤ C * N ^ m
theorem growth (br : ∀ i X u, D (yy i) (D X u) = D (yy i * X - X * yy i) u + D X (D (yy i) u))
    (sk : ∀ i u v, ⟪D (yy i) v, u⟫_ℂ = -⟪v, D (yy i) u⟫_ℂ)
    (fin : ∀ u, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ u ∈ S ∧ ∀ i, ∀ w ∈ S, D (yy i) w ∈ S) (X)
    (bd : ∃ R : ℝ, 0 < R ∧ ∀ N, 0 < N → ∀ u, Gr' D N u → ‖D X u‖ ≤ R * (1 + N) * ‖u‖) (u : V) :
    ∃ R, 0 < R ∧ ∀ m, ‖(D X ^ m) u‖ ≤ ‖u‖ * R ^ m * m ! := by
  obtain ⟨N, hN, hu⟩ : ∃ N, 0 < N ∧ Gr' D N u := by
    obtain ⟨S, _, s1, s2⟩ := fin u
    obtain ⟨C, C0, h⟩ := fd_bd' D S
    obtain ⟨B, hB⟩ := (finite_range fun i : MatrixRealBasisIndex 𝕜 n => ‖yy i‖).bddAbove
    refine ⟨C * |B| + 1, by positivity, fun i => ⟨‖u‖, fun m => ?_⟩⟩
    have : ((D (yy i) ^ m) u) ∈ S ∧ ‖(D (yy i) ^ m) u‖ ≤ ‖u‖ * (C * |B| + 1) ^ m := by
      induction m with
      | zero => exact ⟨s1, by simp⟩
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply]
        refine ⟨s2 i _ ih.1, (h _ _ ih.1).trans ?_⟩
        have := (hB ⟨i, rfl⟩).trans (le_abs_self B)
        calc _ ≤ (C * |B| + 1) * (‖u‖ * (C * |B| + 1) ^ m) := by gcongr; exacts [by nlinarith, ih.2]
          _ = _ := by ring
    exact this.2
  obtain ⟨c0, c00, hc⟩ : ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ N, 0 < N → ∀ u, Gr' D N u → ∀ X, Gr' D (N + c0) (D X u) := by
    choose ad ad0 ad1 using fun i : MatrixRealBasisIndex 𝕜 n => lin_bd (LinearMap.mulLeft ℝ (yy i) - LinearMap.mulRight ℝ (yy i))
    obtain ⟨B, hB⟩ := (finite_range ad).bddAbove
    refine ⟨|B|, abs_nonneg _, fun N hN u hu X i => ?_⟩
    obtain ⟨S, _, s1, s2⟩ := fin u
    obtain ⟨C, C0, h⟩ := fd_bd' D S
    have k : ∀ m X, ∀ w ∈ S, (∃ C, ∀ m, ‖(D (yy i) ^ m) w‖ ≤ C * N ^ m) →
        ‖(D (yy i) ^ m) (D X w)‖ ≤ C * ‖X‖ * ‖w‖ * (N + |B|) ^ m := fun m => by
      induction m with
      | zero => exact fun X w a _ => by simpa using h X w a
      | succ m ih =>
        rintro X w a ⟨C', b⟩
        have b1 := skew_bd _ (sk i) hN b
        have b2 : ‖yy i * X - X * yy i‖ ≤ |B| * ‖X‖ := (ad1 i X).trans
          (mul_le_mul_of_nonneg_right ((hB ⟨i, rfl⟩).trans (le_abs_self B)) (norm_nonneg _))
        rw [pow_succ, Module.End.mul_apply, br, map_add]
        refine (norm_add_le _ _).trans ((add_le_add (ih _ w a ⟨C', b⟩) (ih X _ (s2 i _ a)
          ⟨C' * N, fun m => by simpa [pow_succ, mul_assoc, mul_comm N] using b (m + 1)⟩)).trans ?_)
        calc _ ≤ C * (|B| * ‖X‖) * ‖w‖ * (N + |B|) ^ m + C * ‖X‖ * (N * ‖w‖) * (N + |B|) ^ m := by gcongr
          _ = _ := by ring
    exact ⟨_, fun m => k m X u s1 (hu i)⟩
  obtain ⟨R, hR, hb⟩ := bd
  have k : ∀ m : ℕ, Gr' D (N + m * c0) ((D X ^ m) u) ∧ ‖(D X ^ m) u‖ ≤ ‖u‖ * (R * (1 + N + c0)) ^ m * m ! := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hu, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨by simpa [add_mul, add_assoc] using hc _ (by positivity) _ ih.1 X, (hb _ (by positivity) _ ih.1).trans ?_⟩
      have : 1 + (N + m * c0) ≤ (1 + N + c0) * (m + 1) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc _ ≤ R * ((1 + N + c0) * (m + 1)) * (‖u‖ * (R * (1 + N + c0)) ^ m * m !) := by gcongr; exact ih.2
        _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  exact ⟨_, by positivity, fun m => (k m).2⟩
theorem growth_σ (σ : URep (GL (Fin n) 𝕜)) (X) (u : KFiniteVectorSpace σ) : ∃ R, 0 < R ∧ ∀ m, ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * R ^ m * m ! :=
  growth (DL σ) (fun _ _ _ => lieAction_comm_bracket σ _ _ _) (fun _ => D_skew σ _) (fun u => by
    have : FiniteDimensional ℂ (sp σ u.1) := u.2
    exact ⟨(sp σ u.1).comap (KFiniteVectorSpace σ).subtype, Module.Finite.of_injective ((KFiniteVectorSpace σ).subtype.restrict (q := sp σ u.1) fun x hx => hx)
      fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : sp σ u.1 => x.1) e)), mem_kSpan_self σ _,
      fun i w hw => DL_yy_mem_sp σ i _ w hw⟩) X (gr_bd σ X) u
end LocalHarmonicAnalysis.Lr.F
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.F
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section basic
open Finset
theorem iwasawaDiag_pos (g : G 𝕜 n) (a) : 0 < dI g a := norm_pos_iff.2 (tri_ne (iwasawa_decomposition₂ g).choose_spec.choose_spec.2.1 a)
theorem tri_diag {b c : Matrix (Fin n) (Fin n) 𝕜} (hb : b.BlockTriangular id) (hc : c.BlockTriangular id) (a) :
    (b * c) a a = b a a * c a a := by
  rw [mul_apply, Finset.sum_eq_single a _ (by simp)]
  intro x _ h
  rcases lt_or_gt_of_ne h with h | h
  · rw [hb h, zero_mul]
  · rw [hc h, mul_zero]
theorem zero_lt_sphericalFunction (ν) (g : G 𝕜 n) : 0 < ph ν g := prod_pos fun a _ => Real.rpow_pos_of_pos (iwasawaDiag_pos g a) _
theorem continuous_of_smooth_on_generalLinear {f : G 𝕜 n → ℂ} (h : SmoothG f) : Continuous f :=
  smoothG_continuous_comp h (γ := id) fun a b => by fun_prop
variable (hE : Ext 𝕜)
include hE
theorem dI_triangular_mul_eq {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (g a) : dI (b * g) a = ‖b.val a a‖ * dI g a := by
  obtain ⟨c, k, hk, hc, rfl⟩ := iwasawa_decomposition₂ g
  rw [← mul_assoc, (hE n).2.1 _ _ (hb.mul hc) hk, (hE n).2.1 _ _ hc hk, Units.val_mul, tri_diag hb hc, norm_mul]
theorem dI_mul_of_mem_maximalCompact (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) (a) : dI (g * k) a = dI g a := by
  obtain ⟨c, l, hl, hc, rfl⟩ := iwasawa_decomposition₂ g
  rw [mul_assoc, (hE n).2.1 _ _ hc (mul_mem hl hk), (hE n).2.1 _ _ hc hl]
theorem iwasawaDiag_one_eq_one (a : Fin n) : dI (1 : G 𝕜 n) a = 1 := by
  simpa using (hE n).2.1 1 1 blockTriangular_one (one_mem _) a
theorem continuous_dI_apply (a : Fin n) : Continuous fun g : G 𝕜 n => dI g a := by
  exact Complex.continuous_re.comp (continuous_of_smooth_on_generalLinear ((hE n).1 a))
theorem continuous_ph_fun (ν) : Continuous (ph (𝕜 := 𝕜) (n := n) ν) :=
  continuous_finsetProd _ fun a _ => (continuous_dI_apply hE a).rpow_const fun g => .inl (iwasawaDiag_pos g a).ne'
theorem continuous_rowExteriorNorm_fun (i) : Continuous (RowExteriorNorm (𝕜 := 𝕜) (n := n) i) := continuous_finsetProd _ fun a _ => continuous_dI_apply hE a
theorem ph_mul_of_mem_maximalCompact (ν) (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : ph ν (g * k) = ph ν g := by simp only [ph, dI_mul_of_mem_maximalCompact hE g hk]
theorem ph_triangular_mul_eq (ν) {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (g) :
    ph ν (b * g) = (∏ a, ‖b.val a a‖ ^ (dk 𝕜 * (ν a + (rhoB n a).re))) * ph ν g := by
  rw [ph, ph, ← prod_mul_distrib]
  exact prod_congr rfl fun a _ => by rw [dI_triangular_mul_eq hE hb, Real.mul_rpow (norm_nonneg _) (iwasawaDiag_pos _ _).le]
theorem sphericalFunction_one_eq_one (ν) : ph ν (1 : G 𝕜 n) = 1 := by simp [ph, iwasawaDiag_one_eq_one hE]
end basic
instance iSC : SecondCountableTopology (G 𝕜 n) := val_emb.secondCountableTopology
instance iH (S : Subgroup (G 𝕜 n)) [CompactSpace S] : (hm S).IsHaarMeasure := hm_isHaarMeasure S
instance iP (S : Subgroup (G 𝕜 n)) [CompactSpace S] : IsProbabilityMeasure (hm S) := isProbabilityMeasure_hm S
theorem integrable_of_continuous_of_finiteMeasure {E Y : Type} [NormedAddCommGroup E] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)
variable {f : G 𝕜 n → ℂ}
theorem lD_lD_eq_commutator_add (h : SmoothG f) (X Y : Mx 𝕜 n) : lD Y (lD X f) = lD (Y * X - X * Y) f + lD X (lD Y f) := by
  obtain ⟨F, h, e⟩ := h
  have h' := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_invertibleMatrixSet).1 h).2
  have two : ∀ (X Y : Mx 𝕜 n) g, lD Y (lD X f) g = fderiv ℝ (fderiv ℝ F) (ent g) (fun a b => (g.val * Y) a b)
      (fun a b => (g.val * X) a b) + fderiv ℝ F (ent g) (fun a b => (g.val * (Y * X)) a b) := fun X Y g => by
    have d1 := ((h'.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))).differentiableAt (by simp)).hasFDerivAt
    have d0 := ent_deriv g Y
    have d2 : HasDerivAt (fun t => fun a b => ((g * matrixExpGL Y t).val * X) a b) (fun a b => (g.val * (Y * X)) a b) 0 :=
      hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
        rw [← Matrix.mul_assoc]
        simp only [mul_apply (M := _) (N := X)]
        exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_pi.1 (hasDerivAt_pi.1 d0 a) c).mul_const _
    have := (d1.comp_hasDerivAt_of_eq 0 d0 (by simp [expG_zero])).clm_apply d2
    simp only [Function.comp, expG_zero, mul_one] at this
    exact lD_eq_of_hasDerivAt (this.congr_of_eventuallyEq (.of_forall fun t => lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e X _)))
  funext g
  have s := ((h.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem g))).isSymmSndFDerivAt (by simp)).eq
    (fun a b => (g.val * Y) a b) (fun a b => (g.val * X) a b)
  rw [Pi.add_apply, two, two, s, lD_eq_of_hasDerivAt (hasDerivAt_mul_expG_fderiv h e _ g), Matrix.mul_sub]
  have := (fderiv ℝ F (ent g)).map_sub (fun a b => (g.val * (Y * X)) a b) (fun a b => (g.val * (X * Y)) a b)
  exact eq_add_of_sub_eq ((this.trans (by ring)).symm)
theorem hasDerivAt_mul_expG (h : SmoothG f) (X g t) : HasDerivAt (fun t => f (g * matrixExpGL X t)) (lD X f (g * matrixExpGL X t)) t := by
  have h1 := hasDerivAt_lD_of_smoothG h X (g * matrixExpGL X t)
  rw [← sub_self t] at h1
  refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => congrArg f ?_)
  simp only [mul_assoc, ← expG_add, add_sub_cancel]
theorem hasDerivAt_pr_mul_expG {v : G 𝕜 n → ℂ} (hv : Continuous v) (h : SmoothG f) (X g t) :
    HasDerivAt (fun t => pr v f (g * matrixExpGL X t)) (pr v (lD X f) (g * matrixExpGL X t)) t := by
  have c3 := continuous_expG X
  have ct : ∀ {f : G 𝕜 n → ℂ}, SmoothG f → Continuous fun p : ℝ × MaximalCompactGL 𝕜 n => conj (v p.2) * f (p.2 * (g * matrixExpGL X p.1)) :=
    fun s => by have := continuous_of_smooth_on_generalLinear s; fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn (ct (smoothG_lieDerivative h X)).continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := hm (MaximalCompactGL 𝕜 n)) (bound := fun _ => B)
    (F := fun t k => conj (v k) * f (k * (g * matrixExpGL X t))) (F' := fun t k => conj (v k) * lD X f (k * (g * matrixExpGL X t)))
    (Metric.closedBall_mem_nhds t one_pos) (.of_forall fun t => (integrable_of_continuous_of_finiteMeasure _ ((ct h).comp (.prodMk_right t))).1)
    (integrable_of_continuous_of_finiteMeasure _ ((ct h).comp (.prodMk_right t))) (integrable_of_continuous_of_finiteMeasure _ ((ct (smoothG_lieDerivative h X)).comp (.prodMk_right t))).1
    (.of_forall fun k s hs => hB (s, k) ⟨hs, trivial⟩) (integrable_const _)
    (.of_forall fun k s _ => by simpa only [mul_assoc] using (hasDerivAt_mul_expG h X (k * g) s).const_mul _)).2
theorem pr_rt_one_eq_pr_inv (v f : G 𝕜 n → ℂ) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : pr (rt k v) f 1 = pr v f k⁻¹ := by
  rw [pr, pr, ← integral_mul_right_eq_self _ (⟨k, hk⟩ : MaximalCompactGL 𝕜 n)⁻¹]
  simp [rt]
theorem conj_pr_one (v f : G 𝕜 n → ℂ) : conj (pr v f 1) = pr f v 1 := by
  simp [pr, ← integral_conj, mul_comm]
structure Gd (χ : Fin n → 𝕜 → ℂ) (P : Submodule ℂ (G 𝕜 n → ℂ)) : Prop where
  le : P ≤ PrincipalSeriesSubmodule₂ χ
  gk : IsGK P
variable {χ : Fin n → 𝕜 → ℂ} {P : Submodule ℂ (G 𝕜 n → ℂ)}
def PrincipalSubmoduleCarrier (h : Gd χ P) : Type := P
variable (h : Gd χ P)
instance : AddCommGroup (PrincipalSubmoduleCarrier h) := inferInstanceAs (AddCommGroup P)
instance : Module ℂ (PrincipalSubmoduleCarrier h) := inferInstanceAs (Module ℂ P)
def vl : PrincipalSubmoduleCarrier h →ₗ[ℂ] (G 𝕜 n → ℂ) := P.subtype
variable {h} in
theorem sm (f : PrincipalSubmoduleCarrier h) : SmoothG (vl h f) := (h.gk _ f.2).1
def rs : PrincipalSubmoduleCarrier h →ₗ[ℂ] C(MaximalCompactGL 𝕜 n, ℂ) where
  toFun f := ⟨fun k => vl h f k, (continuous_of_smooth_on_generalLinear (sm f)).comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem zero_K (f : PrincipalSubmoduleCarrier h) (e : ∀ k ∈ MaximalCompactGL 𝕜 n, vl h f k = 0) : f = 0 := Subtype.ext (funext fun g => by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  exact ((h.le f.2).2.2 b k hb).trans (mul_eq_zero_of_right _ (e k hk)))
abbrev compactToLTwo : C(MaximalCompactGL 𝕜 n, ℂ) →L[ℂ] Lp ℂ 2 (hm (MaximalCompactGL 𝕜 n)) := ContinuousMap.toLp 2 _ ℂ
def io : PrincipalSubmoduleCarrier h →ₗ[ℂ] Lp ℂ 2 (hm (MaximalCompactGL 𝕜 n)) := compactToLTwo.toLinearMap ∘ₗ rs h
theorem io_injective₂ : Injective (io h) := (ContinuousMap.toLp_injective (𝕜 := ℂ) _).comp
  ((injective_iff_map_eq_zero (rs h)).2 fun f e => zero_K h f fun k hk => DFunLike.congr_fun e ⟨k, hk⟩)
instance : NormedAddCommGroup (PrincipalSubmoduleCarrier h) := NormedAddCommGroup.induced _ _ (io h) (io_injective₂ h)
instance : InnerProductSpace ℂ (PrincipalSubmoduleCarrier h) := InnerProductSpace.induced (io h)
theorem inner_eq_pr_vl (a b : PrincipalSubmoduleCarrier h) : ⟪a, b⟫_ℂ = pr (vl h a) (vl h b) 1 :=
  (ContinuousMap.inner_toLp _ (rs h a) (rs h b)).trans (by simp only [pr, mul_one, mul_comm (conj _)]; rfl)
theorem norm_tL_mul_le (c f : C(MaximalCompactGL 𝕜 n, ℂ)) : ‖compactToLTwo (c * f)‖ ≤ ‖c‖ * ‖compactToLTwo f‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
  filter_upwards [(c * f).coeFn_toLp (p := 2) (𝕜 := ℂ) (hm _), f.coeFn_toLp (p := 2) (𝕜 := ℂ) (hm _)] with x a b
  rw [a, b, ContinuousMap.mul_apply, norm_mul]; gcongr; exact c.norm_coe_le_norm x)
def rK : MaximalCompactGL 𝕜 n →* Module.End ℂ (PrincipalSubmoduleCarrier h) where
  toFun k := opM h.gk (.inl k)
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_one g))
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_assoc g a b).symm)
theorem rK_u (k a b) : ⟪rK h k a, b⟫_ℂ = ⟪a, rK h k⁻¹ b⟫_ℂ := by
  rw [inner_eq_pr_vl, inner_eq_pr_vl]
  refine (pr_rt_one_eq_pr_inv _ _ k.2).trans ?_
  simp only [pr, mul_one]; rfl
theorem rK_fin (f : PrincipalSubmoduleCarrier h) : FiniteDimensional ℂ (Submodule.span ℂ (range fun k => rK h k f)) := by
  have : FiniteDimensional ℂ _ := (h.gk _ f.2).2.1
  have le : Submodule.span ℂ (range fun k => rK h k f) ≤
      (Submodule.span ℂ ((fun k => rt k f.1) '' UnitaryMaximalCompact 𝕜 (Fin n))).comap (vl h) :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact rightTranslate_mem_span_translates _ k.2)
  refine Module.Finite.of_injective ((vl h).restrict (q := Submodule.span ℂ ((fun k => rt k f.1) '' UnitaryMaximalCompact 𝕜 (Fin n))) le) ?_
  intro a b e
  have := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext this)
def LieAlgebraActionOnModule : Mx 𝕜 n →ₗ[ℝ] PrincipalSubmoduleCarrier h →ₗ[ℂ] PrincipalSubmoduleCarrier h where
  toFun X := opM h.gk (.inr X)
  map_add' X Y := LinearMap.ext fun f => Subtype.ext ((lX (h.gk _ f.2).1).map_add X Y)
  map_smul' c X := LinearMap.ext fun f => Subtype.ext ((lX (h.gk _ f.2).1).map_smul c X)
theorem DP_v (X f) : vl h (LieAlgebraActionOnModule h X f) = lD X (vl h f) := rfl
variable {Y : Mx 𝕜 n} (hY : ∀ t, matrixExpGL Y t ∈ MaximalCompactGL 𝕜 n)
theorem in_d (a b : PrincipalSubmoduleCarrier h) : HasDerivAt (fun t => ⟪a, rK h ⟨_, hY t⟩ b⟫_ℂ) ⟪a, LieAlgebraActionOnModule h Y b⟫_ℂ 0 := by
  have := hasDerivAt_pr_mul_expG (continuous_of_smooth_on_generalLinear (sm a)) (sm b) Y 1 0
  simp only [expG_zero, one_mul] at this
  simp only [inner_eq_pr_vl]
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [pr, mul_one]; rfl
include hY in
theorem DP_sk' (u v : PrincipalSubmoduleCarrier h) : ⟪LieAlgebraActionOnModule h Y v, u⟫_ℂ = -⟪v, LieAlgebraActionOnModule h Y u⟫_ℂ := by
  have h1 := (in_d h hY u v).star
  have h2 := in_d h hY v u
  rw [← neg_zero] at h2
  have := h1.unique ((h2.scomp 0 (hasDerivAt_neg 0)).congr_of_eventuallyEq (.of_forall fun t => by
    show conj _ = ⟪v, rK h ⟨_, hY (-t)⟩ u⟫_ℂ
    rw [inner_conj_symm, rK_u]; congr 3; exact Subtype.ext (expG_neg _ _).symm))
  simpa using this
include hY in
theorem DP_st (u : PrincipalSubmoduleCarrier h) : ∀ w ∈ Submodule.span ℂ (range fun k => rK h k u),
    LieAlgebraActionOnModule h Y w ∈ Submodule.span ℂ (range fun k => rK h k u) := fun w hw => by
  have := rK_fin h u
  set S := Submodule.span ℂ (range fun k => rK h k u)
  have : LieAlgebraActionOnModule h Y w ∈ Sᗮᗮ := (Submodule.mem_orthogonal _ _).2 fun a ha =>
    (in_d h hY a w).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun t =>
      inner_eq_zero_symm.1 (ha _ (map_mem_span_orbit _ _ _ w hw))))
  rwa [Submodule.orthogonal_orthogonal] at this
theorem DP_sk (i) (u v : PrincipalSubmoduleCarrier h) : ⟪LieAlgebraActionOnModule h (yy i) v, u⟫_ℂ = -⟪v, LieAlgebraActionOnModule h (yy i) u⟫_ℂ := DP_sk' h (expG_yy_mem_KU i) u v
theorem DP_fin (u : PrincipalSubmoduleCarrier h) : ∃ S : Submodule ℂ (PrincipalSubmoduleCarrier h), FiniteDimensional ℂ S ∧ u ∈ S ∧ ∀ i, ∀ w ∈ S, LieAlgebraActionOnModule h (yy i) w ∈ S :=
  ⟨_, rK_fin h u, Submodule.subset_span ⟨1, by simp⟩, fun i => DP_st h (expG_yy_mem_KU i) u⟩
end LocalHarmonicAnalysis.Lr.F
end
end
section
open Matrix MeasureTheory
open scoped InnerProductSpace
namespace LocalHarmonicAnalysis.Lr
def MackeyRow (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (m : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (τ : G 𝕜 m →* (H ≃ₗᵢ[ℂ] H)), (∀ u, Continuous fun g => τ g u) →
  ∀ e : Fin m → 𝕜, (e ≠ 0 ∨ m = 0) →
  (∀ u₀ u : H, (∀ p : G 𝕜 m, p.val *ᵥ e = e → ⟪u₀, τ p u⟫_ℂ = 0) → u = 0 ∨ u₀ = 0) →
  ∀ μ : Measure (Fin m → 𝕜), μ.IsAddHaarMeasure → ∀ F₀ F : (Fin m → 𝕜) → H, MemLp F₀ 2 μ → MemLp F 2 μ →
  (∀ (Y : Fin m → 𝕜) (g : G 𝕜 m), ∫ X, ⟪F₀ X, τ g (F ((X + Y) ᵥ* g.val))⟫_ℂ ∂μ = 0) → F =ᵐ[μ] 0 ∨ F₀ =ᵐ[μ] 0
def MackeyCol (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (m : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (τ : G 𝕜 m →* (H ≃ₗᵢ[ℂ] H)), (∀ u, Continuous fun g => τ g u) →
  ∀ e : Fin m → 𝕜, (e ≠ 0 ∨ m = 0) →
  (∀ u₀ u : H, (∀ p : G 𝕜 m, e ᵥ* p.val = e → ⟪u₀, τ p u⟫_ℂ = 0) → u = 0 ∨ u₀ = 0) →
  ∀ μ : Measure (Fin m → 𝕜), μ.IsAddHaarMeasure → ∀ F₀ F : (Fin m → 𝕜) → H, MemLp F₀ 2 μ → MemLp F 2 μ →
  (∀ (Y : Fin m → 𝕜) (g : G 𝕜 m), ∫ X, ⟪F₀ X, τ g (F ((g⁻¹).val *ᵥ (X + Y)))⟫_ℂ ∂μ = 0) → F =ᵐ[μ] 0 ∨ F₀ =ᵐ[μ] 0
end LocalHarmonicAnalysis.Lr
end
section
open Matrix MeasureTheory
noncomputable section
namespace LocalHarmonicAnalysis.Lr
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
def Cyc (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ), (∀ a, IsQuasiCharacter₂ (χ a)) →
  (∀ a x, x ≠ 0 → ‖χ a x‖ = ‖x‖ ^ (dk 𝕜 * ν a)) → StrictAnti ν → ∀ f₀ ∈ PrincipalSeriesSubmodule₂ χ, f₀ 1 ≠ 0 →
    ∃ f ∈ PrincipalSeriesSubmodule₂ χ, ∀ v, Continuous v → Eqv (fun a x => (χ a x)⁻¹) v →
      (∀ g, ∫ k : MaximalCompactGL 𝕜 n, f k * v (k * g) ∂hm _ = 0) → v = 0
def RealInducedIrreducibleQuotient : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) → ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ Maps (MonoidHom.id _) (realStandardModule β a ε) M
def ComplexPrincipalSeriesQuotient : Prop := ∀ (n : ℕ) (k : Fin n → ℤ) (u : Fin n → ℂ),
  ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ fun i => chC (k i) (u i)) M
end LocalHarmonicAnalysis.Lr
end
end
