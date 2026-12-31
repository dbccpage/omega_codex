import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.BlockDegree
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.LeviDecomposition
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
section
open Set
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FiniteDifferences₂
def dl (τ : ℝ) (g : ℝ → ℂ) (σ : ℝ) : ℂ := g σ - g (σ + τ)
theorem norm_dl_le_mul {g : ℝ → ℂ} {τ M : ℝ} (hτ : 0 ≤ τ) (hg : Differentiable ℝ g) (hb : ∀ σ, ‖deriv g σ‖ ≤ M) (σ : ℝ) :
    ‖dl τ g σ‖ ≤ τ * M := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := univ) (fun x _ => hg x) (fun x _ => hb x)
    convex_univ (mem_univ (σ + τ)) (mem_univ σ)
  have e : ‖σ - (σ + τ)‖ = τ := by
    rw [show σ - (σ + τ) = -τ by ring, norm_neg, Real.norm_of_nonneg hτ]
  rw [e] at h
  rw [dl, mul_comm]
  exact h
theorem contDiff_finiteDifference {g : ℝ → ℂ} (τ : ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (dl τ g) :=
  hg.sub (hg.comp (contDiff_id.add contDiff_const))
theorem iteratedDeriv_finiteDifference {g : ℝ → ℂ} (τ : ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (r : ℕ) (σ : ℝ) :
    iteratedDeriv r (dl τ g) σ = dl τ (iteratedDeriv r g) σ := by
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun s => g (s + τ)) := hg.comp (contDiff_id.add contDiff_const)
  have e : dl τ g = g - fun s => g (s + τ) := rfl
  have hr : ((r : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [e, iteratedDeriv_sub ((hg.of_le hr).contDiffAt) ((h2.of_le hr).contDiffAt), iteratedDeriv_comp_add_const, dl]
theorem iter_bound (r : ℕ) : ∀ {g : ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ {τ M : ℝ}, 0 ≤ τ → (∀ σ, ‖iteratedDeriv r g σ‖ ≤ M) →
    ∀ σ, ‖(dl τ)^[r] g σ‖ ≤ τ ^ r * M := by
  induction r with
  | zero =>
    intro g _ τ M _ h σ
    simpa using h σ
  | succ r ih =>
    intro g hg τ M hτ h σ
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    refine ih (contDiff_finiteDifference τ hg) hτ (fun s => ?_) σ
    rw [iteratedDeriv_finiteDifference τ hg]
    refine norm_dl_le_mul hτ ?_ (fun s => ?_) s
    · exact hg.differentiable_iteratedDeriv r (by exact_mod_cast WithTop.coe_lt_top _)
    · rw [← iteratedDeriv_succ]; exact h s
end FiniteDifferences₂
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂)
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm
section gen
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
def IsIntegralAdelicMultiple (D : ℕ) (z : ι → FiniteAdeles₄ K) : Prop := ∀ i, ∃ o ∈ IntegralFiniteAdeles₃ K, z i = (D : FiniteAdeles₄ K) * o
variable (K ι) in
def AffinePoissonEstimate : Prop := ∃ r₀ D₀ : ℕ, 0 < D₀ ∧ ∀ r ≥ r₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ArchimedeanRowVector K ι → ℂ) (b : (ι → FiniteAdeles₄ K) → ℂ) (g : GA K ι)
  (s : AdelicRowVector K ι) (D : ℕ) (lam A : ℝ), 0 < D → 0 < lam → 0 ≤ A → Continuous a → HasCompactSupport a → FiniteSchwartzBruhat b →
  (∀ y z, IsIntegralAdelicMultiple D z → b (y + z) = b y) → (∀ y : ArchimedeanRowVector K ι, lam ≤ ‖y‖ → ‖ArchimedeanFourierTransform₂ a y‖ ≤ A * ‖y‖⁻¹ ^ r) →
  (∀ ξ : ι → K, ξ ≠ 0 → Lev (D * D₀) (act (rv ξ) (iT g)) → lam ≤ ‖inf (act (rv ξ) (iT g))‖) →
  ‖(∑' ξ : ι → K, pureTensor₃ a b (s + act (rv ξ) g)) - ∫ x, pureTensor₃ a b (s + act x g) ∂μV K ι‖ ≤
    (ad g)⁻¹ * C * A * lam⁻¹ ^ r * ∫ y, ‖b y‖ ∂μf K ι
structure Loc (r : ℕ) (c W ρ : ℝ) (F : (ι → ℂ) → ℂ) : Prop where
  cont : Continuous F
  bd : ∀ x, ‖F x‖ ≤ W
  sup : ∀ x, F x ≠ 0 → ‖x‖ ≤ ρ
  line : ∀ (x : ι → ℂ) (i : ι) (u : ℂ), ‖u‖ = 1 → ContDiff ℝ (⊤ : ℕ∞) (fun σ : ℝ => F (x + (σ * u) • Pi.single i 1)) ∧
    ∀ σ : ℝ, ‖iteratedDeriv r (fun σ : ℝ => F (x + (σ * u) • Pi.single i 1)) σ‖ ≤ c ^ r * W
def aP (F : CP K → (ι → ℂ) → ℂ) (x : ArchimedeanRowVector K ι) : ℂ := ∏ w, F w fun i => (x i).2 w
variable (K ι) in
def ProductFourierDecay : Prop := IsEmpty (RP K) → ∃ e : ℕ, ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : CP K → (ι → ℂ) → ℂ) (c W ρ : ℝ), 1 ≤ ρ → 1 ≤ c → 0 ≤ W →
  (∀ w, Loc r c W ρ (F w)) → (Continuous (aP F) ∧ HasCompactSupport (aP F)) ∧ ∀ y : ArchimedeanRowVector K ι, 1 ≤ ‖y‖ →
    ‖ArchimedeanFourierTransform₂ (aP F) y‖ ≤ C * ρ ^ e * c ^ r * W ^ Fintype.card (CP K) * ‖y‖⁻¹ ^ r
end gen
variable {N : ℕ} {I I' : Finset ℕ}
def ComplexLocalFunctionBound (N : ℕ) (I I' : Finset ℕ) : Prop := I ⊆ I' → ∃ C : ℝ, ∀ (r : ℕ) (R B : ℝ) (φ : GC N → ℂ) (y : GC N), 1 ≤ R → 0 ≤ B → IsSmoothAlongLevi I φ → HasBoundedLeviDerivs I r φ B →
  (∀ z : GC N, inM I (z : Matrix (Fin N) (Fin N) ℂ) → φ z ≠ 0 → memExpEntryBall R z) → inM I' (y : Matrix (Fin N) (Fin N) ℂ) →
  Loc r (Real.exp (C * R)) B (Real.exp (C * R)) fun x => φ (y * unipotentOfCoordinates I I' x)
def FiniteFunctionLevelPieces (K : Type) [Field K] [NumberField K] (N : ℕ) (I I' : Finset ℕ) : Prop := I ⊆ I' → ∀ (J : Subgroup (GL (Fin N) (FiniteAdeles₄ K))), IsOpen (J : Set (GL (Fin N) (FiniteAdeles₄ K))) →
  ∃ C : ℝ, ∀ (R B : ℝ) (f : GL (Fin N) (FiniteAdeles₄ K) → ℂ) (y : GL (Fin N) (FiniteAdeles₄ K)), 1 ≤ R → 0 ≤ B →
  (∀ j ∈ J, isBlockDiagonalFor I j.val → ∀ z : GL (Fin N) (FiniteAdeles₄ K), isBlockDiagonalFor I z.val → f (z * j) = f z) →
  (∃ Q : Set (GL (Fin N) (FiniteAdeles₄ K)), IsCompact Q ∧ ∀ z, isBlockDiagonalFor I z.val → f z ≠ 0 → z ∈ Q) → (∀ z, isBlockDiagonalFor I z.val → ‖f z‖ ≤ B) →
  (∀ z : GL (Fin N) (FiniteAdeles₄ K), isBlockDiagonalFor I z.val → f z ≠ 0 →
    lip (((1, 1), z) : AdelicGeneralLinear K N) ≤ R ∧ lip (((1, 1), z) : AdelicGeneralLinear K N)⁻¹ ≤ R) → isBlockDiagonalFor I' y.val →
  ∃ (n : ℕ) (b : Fin n → (RelativeUnipotentIndex N I I' → FiniteAdeles₄ K) → ℂ), (∀ x, f (y * unipotentOfCoordinates I I' x) = ∑ c, b c x) ∧
    (∀ c, FiniteSchwartzBruhat (b c) ∧ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp (C * R) ∧ ∀ u z, IsIntegralAdelicMultiple D z → b c (u + z) = b c u) ∧
    ∑ c, ∫ u, ‖b c u‖ ∂μf K (RelativeUnipotentIndex N I I') ≤ B * Real.exp (C * R)
section ad
variable {E : Type} [Field E] [NumberField E]
def LL {R : Type} [CommRing R] (I I' : Finset ℕ) (A B : Matrix (Fin N) (Fin N) R) : Matrix (RelativeUnipotentIndex N I I') (RelativeUnipotentIndex N I I') R :=
  of fun p q => A q.1.1 p.1.1 * B p.1.2 q.1.2
def gL (I I' : Finset ℕ) (A B : AdelicGeneralLinear E N) : GA E (RelativeUnipotentIndex N I I') :=
  open Classical in if h : IsUnit (LL I I' (adelicMatrixHom₂ A) (adelicMatrixHom₂ B)) then tG h.unit else 1
def AdelicUnipotentPoint (I I' : Finset ℕ) (x : AdelicRowVector E (RelativeUnipotentIndex N I I')) : AdelicGeneralLinear E N := tG (unipotentOfCoordinates I I' x)
end ad
section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def FrequencyLargeAtComplexPlace (N : ℕ) (I I' : Finset ℕ) (i : ℕ) : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott) (E : Type) [Field E] [NumberField E] [IsCMField E], Step N I I' i →
  ∀ (m n₁ n₂ : AdelicGeneralLinear E N) (g : ℝ) (D : ℕ) (ξ : RelativeUnipotentIndex N I I' → E), 0 < D → n₁ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I → n₂ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I → m ∈ AdelicLevi₂ E (N := N) I' →
  standardFlagPolygonIndicator h2 I' m = 1 → g ≤ (adelicDegreeFunction h2 m).gap i → g ≤ (adelicDegreeFunction h2 m).gap (N - i) → ξ ≠ 0 →
  Lev D (act (rv ξ) (iT (gL I I' (m⁻¹ * n₂) (n₁ * m)))) →
  g / N - Module.finrank ℚ E * Real.log D ≤
    2 * Fintype.card (CP E) * Real.log (N * (1 + ‖inf (act (rv ξ) (iT (gL I I' (m⁻¹ * n₂) (n₁ * m))))‖))
def UnipotentHaarIdentification (N : ℕ) (I I' : Finset ℕ) (i : ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)],
  Step N I I' i → ∀ ν : Measure (AdelicRelativeUnipotent E N I I'), ν.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧
    ∀ f : AdelicGeneralLinear E N → ℂ, c * ∫ u : AdelicRelativeUnipotent E N I I', f u.1 ∂ν = ∫ x, f (AdelicUnipotentPoint I I' x) ∂μV E (RelativeUnipotentIndex N I I')
def KernelArgumentIdentity (N : ℕ) (I I' : Finset ℕ) (i : ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Step N I I' i →
  ∀ (n m : AdelicGeneralLinear E N) (δ : GL (Fin N) E) (k : ℤ), n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I → m ∈ AdelicLevi₂ E (N := N) I' → δ ∈ RationalLevi E (N := N) I' →
  ∃ (n₂ : AdelicGeneralLinear E N) (s : AdelicRowVector E (RelativeUnipotentIndex N I I')), n₂ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I ∧ ∀ x,
    (thJ (n * m))⁻¹ * rationalToAdelicGL₄ E _ δ * AdelicUnipotentPoint I I' x * sc2 E k * (n * m) =
      ((thJ m)⁻¹ * rationalToAdelicGL₄ E _ δ * sc2 E k * m) * AdelicUnipotentPoint I I' (s + act x (gL I I' (m⁻¹ * n₂) (n * m)))
def RationalUnipotentCoordinates (N : ℕ) (I I' : Finset ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E], ∃ e : (RelativeUnipotentIndex N I I' → E) ≃ ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I),
  ∀ ξ, rationalToAdelicGL₄ E _ (e ξ).1 = AdelicUnipotentPoint I I' (rv ξ)
def MOD (N : ℕ) (I I' : Finset ℕ) (i : ℕ) : Prop := UnipotentUnimodularModulus → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)],
  Step N I I' i → ∃ C : ℝ, ∀ (h2 : DegreeSupermodularNorthcott) (m n₁ n₂ : AdelicGeneralLinear E N) (S : ℝ), 0 ≤ S → n₁ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I → n₂ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I → m ∈ AdelicLevi₂ E (N := N) I' →
    standardFlagPolygonIndicator h2 I' m = 1 → (∀ j, j ≤ N → pol h2 m j ≤ S) → (ad (gL I I' (m⁻¹ * n₂) (n₁ * m)))⁻¹ ≤ Real.exp (C * (S + 1))
end cm
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ jG_tG_eq_self)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {R : Type} [CommRing R]
def HasRelativeParabolicPattern (I I' : Finset ℕ) (A : Matrix (Fin N) (Fin N) R) : Prop := ∀ a b, A a b ≠ 0 → bk I a = bk I b ∧ bk I' a ≤ bk I' b
theorem SQ_one : HasRelativeParabolicPattern I I' (1 : Matrix (Fin N) (Fin N) R) := fun a b h => by
  have : a = b := by
    by_contra e
    exact h (Matrix.one_apply_ne e)
  subst this; exact ⟨rfl, le_rfl⟩
theorem SQ_mul {A B : Matrix (Fin N) (Fin N) R} (hA : HasRelativeParabolicPattern I I' A) (hB : HasRelativeParabolicPattern I I' B) : HasRelativeParabolicPattern I I' (A * B) := fun a b h => by
  obtain ⟨c, h1, h2⟩ := ex_mul h
  exact ⟨(hA _ _ h1).1.trans (hB _ _ h2).1, (hA _ _ h1).2.trans (hB _ _ h2).2⟩
theorem sA_SQ {A X B : Matrix (Fin N) (Fin N) R} (hA : HasRelativeParabolicPattern I I' A) (hX : sA I I' X) (hB : HasRelativeParabolicPattern I I' B) : sA I I' (A * X * B) := fun a b h => by
  obtain ⟨c, h1, h2⟩ := ex_mul h
  obtain ⟨d, h3, h4⟩ := ex_mul h1
  have a1 := hA _ _ h3
  have a2 := hX _ _ h4
  have a3 := hB _ _ h2
  exact ⟨a1.1.trans (a2.1.trans a3.1), lt_of_le_of_lt a1.2 (lt_of_lt_of_le a2.2 a3.2)⟩
theorem sum_eq_sum_relativeUnipotentIndex₂ {M : Type} [AddCommMonoid M] (f : Fin N × Fin N → M)
    (h : ∀ p, ¬ (bk I p.1 = bk I p.2 ∧ bk I' p.1 < bk I' p.2) → f p = 0) :
    ∑ p, f p = ∑ p : RelativeUnipotentIndex N I I', f p.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N => bk I p.1 = bk I p.2 ∧ bk I' p.1 < bk I' p.2) (by simp) f]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => h p (by simpa using hp)).symm
theorem vecMul_LL (A B : Matrix (Fin N) (Fin N) R) (x : RelativeUnipotentIndex N I I' → R) : x ᵥ* LL I I' A B = cV I I' (A * sV I I' x * B) := by
  funext q
  simp only [vecMul, dotProduct, LL, of_apply, cV, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := fun a b => A q.1.1 a * sV I I' x a b * B b q.1.2)]
  rw [sum_eq_sum_relativeUnipotentIndex₂ (I := I) (I' := I')]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have : sV I I' x p.1.1 p.1.2 = x p := by
      have h := p.2
      simp [sV, h.1, h.2]
    simp only [this]; ring
  · intro p hp
    have : sV I I' x p.1 p.2 = 0 := by simp only [sV, of_apply, dif_neg hp]
    simp [this]
theorem coordinate_bimultiplication_mul {A B A' B' : Matrix (Fin N) (Fin N) R} (hA : HasRelativeParabolicPattern I I' A) (hB : HasRelativeParabolicPattern I I' B) :
    LL I I' A B * LL I I' A' B' = LL I I' (A' * A) (B * B') := by
  have key : ∀ x : RelativeUnipotentIndex N I I' → R, x ᵥ* (LL I I' A B * LL I I' A' B') = x ᵥ* LL I I' (A' * A) (B * B') := fun x => by
    rw [← vecMul_vecMul, vecMul_LL, vecMul_LL, vecMul_LL, coordMatrix_unipotentCoords (sA_SQ hA (relativeNilpotent_coordinateMatrix x) hB)]
    congr 1; simp only [mul_assoc]
  ext p q
  have := congrFun (key (Pi.single p 1)) q
  simpa using this
theorem LL_one_one : LL I I' (1 : Matrix (Fin N) (Fin N) R) 1 = 1 := by
  have key : ∀ x : RelativeUnipotentIndex N I I' → R, x ᵥ* LL I I' (1 : Matrix (Fin N) (Fin N) R) 1 = x ᵥ* 1 := fun x => by
    rw [vecMul_LL, one_mul, mul_one, unipotentCoords_coordMatrix, vecMul_one]
  ext p q
  have := congrFun (key (Pi.single p 1)) q
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
variable {E : Type} [Field E] [NumberField E]
theorem relativeParabolicPattern_adelicMatrix {x : AdelicGeneralLinear E N} (h : x ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) : HasRelativeParabolicPattern I I' (adelicMatrixHom₂ x) := fun a b e => by
  have h1 := FundamentalDomainFolding.mem_adelicParabolic.1 h.1
  have h2 := FundamentalDomainFolding.mem_adelicLevi.1 h.2
  have hc : ((adelicMatrixHom₂ x) a b).1.1 ≠ 0 ∨ ((adelicMatrixHom₂ x) a b).1.2 ≠ 0 ∨ ((adelicMatrixHom₂ x) a b).2 ≠ 0 := by
    by_contra q
    push Not at q
    exact e (Prod.ext (Prod.ext q.1 q.2.1) q.2.2)
  rcases hc with c | c | c
  · obtain ⟨w, hw⟩ := Function.ne_iff.1 c
    exact ⟨by_contra fun q => hw (h2.1 w a b q), not_lt.1 fun q => hw (h1.1 w a b q)⟩
  · obtain ⟨w, hw⟩ := Function.ne_iff.1 c
    exact ⟨by_contra fun q => hw (h2.2.1 w a b q), not_lt.1 fun q => hw (h1.2.1 w a b q)⟩
  · exact ⟨by_contra fun q => c (h2.2.2 a b q), not_lt.1 fun q => c (h1.2.2 a b q)⟩
theorem mem_P_of_N {x : AdelicGeneralLinear E N} (h : x ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) : x ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  refine ⟨?_, h2⟩
  have := WeightedUnfolding.mem_adelicUnipotentRadical₂.1 h1
  exact FundamentalDomainFolding.mem_adelicParabolic.2 ⟨fun w => (this.1 w).1, fun w => (this.2.1 w).1, this.2.2.1⟩
theorem mem_P_of_M (hI : I ⊆ I') {x : AdelicGeneralLinear E N} (h : x ∈ AdelicLevi₂ E (N := N) I') : x ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I := by
  have := FundamentalDomainFolding.mem_adelicLevi.1 h
  refine ⟨FundamentalDomainFolding.mem_adelicParabolic.2 ⟨fun w a b e => this.1 w a b e.ne', fun w a b e => this.2.1 w a b e.ne', fun a b e => this.2.2 a b e.ne'⟩,
    FundamentalDomainFolding.mem_adelicLevi.2 ⟨fun w => blockDiagonal_mono₂ hI (this.1 w), fun w => blockDiagonal_mono₂ hI (this.2.1 w), blockDiagonal_mono₂ hI this.2.2⟩⟩
section
variable {A B A' B' : AdelicGeneralLinear E N}
theorem parabolic_linearMap_unit (hA : A ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) : IsUnit (LL I I' (adelicMatrixHom₂ A) (adelicMatrixHom₂ B)) := by
  have a' := inv_mem hA
  have b' := inv_mem hB
  refine ⟨⟨LL I I' (adelicMatrixHom₂ A) (adelicMatrixHom₂ B), LL I I' (adelicMatrixHom₂ A⁻¹) (adelicMatrixHom₂ B⁻¹), ?_, ?_⟩, rfl⟩
  · rw [coordinate_bimultiplication_mul (relativeParabolicPattern_adelicMatrix hA) (relativeParabolicPattern_adelicMatrix hB), ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, LL_one_one]
  · rw [coordinate_bimultiplication_mul (relativeParabolicPattern_adelicMatrix a') (relativeParabolicPattern_adelicMatrix b'), ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, LL_one_one]
theorem parabolic_linearMap_adelicMatrix (hA : A ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) :
    adelicMatrixHom₂ (gL I I' A B) = LL I I' (adelicMatrixHom₂ A) (adelicMatrixHom₂ B) := by
  rw [gL, dif_pos (parabolic_linearMap_unit hA hB)]
  exact congrArg Units.val (jG_tG_eq_self (parabolic_linearMap_unit hA hB).unit) |>.trans (parabolic_linearMap_unit hA hB).unit_spec
theorem gL_act (hA : A ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (x : AdelicRowVector E (RelativeUnipotentIndex N I I')) :
    act x (gL I I' A B) = cV I I' (adelicMatrixHom₂ A * sV I I' x * adelicMatrixHom₂ B) := by
  rw [act, parabolic_linearMap_adelicMatrix hA hB, vecMul_LL]
theorem gL_mul (hA : A ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I)
    (hA' : A' ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB' : B' ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) :
    gL I I' A B * gL I I' A' B' = gL I I' (A' * A) (B * B') := by
  apply vG_injective
  rw [map_mul, parabolic_linearMap_adelicMatrix hA hB, parabolic_linearMap_adelicMatrix hA' hB', parabolic_linearMap_adelicMatrix (mul_mem hA' hA) (mul_mem hB hB'), coordinate_bimultiplication_mul (relativeParabolicPattern_adelicMatrix hA) (relativeParabolicPattern_adelicMatrix hB), map_mul, map_mul]
theorem gL_one : gL I I' (1 : AdelicGeneralLinear E N) 1 = 1 := by
  apply vG_injective
  rw [parabolic_linearMap_adelicMatrix (one_mem _) (one_mem _), map_one, map_one, LL_one_one]
theorem gL_inv (hA : A ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) :
    (gL I I' A B)⁻¹ = gL I I' A⁻¹ B⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, gL_mul hA hB (inv_mem hA) (inv_mem hB), inv_mul_cancel, mul_inv_cancel, gL_one]
end
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
open RankinSelbergTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ jG_tG_eq_self φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FrequencyHeightBound
open RelativeConstantTerm AdelicUnipotentCoordinates
variable {N : ℕ} {R : Type} [CommRing R]
section mat
variable {J : Finset ℕ}
theorem tri_congr {m' Y Y' m : Matrix (Fin N) (Fin N) R} (h1 : isBlockDiagonalFor J m') (h2 : isBlockDiagonalFor J m) {a b : Fin N}
    (h : ∀ d c, bk J d = bk J b → bk J c = bk J a → Y d c = Y' d c) : (m' * Y * m) b a = (m' * Y' * m) b a := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases e1 : bk J b = bk J d
  · by_cases e2 : bk J c = bk J a
    · rw [h d c e1.symm e2]
    · simp [h2 c a e2]
  · simp [h1 b d e1]
theorem nn_block {n1 n2 X : Matrix (Fin N) (Fin N) R} {s t : ℕ} (h1 : isBlockUnipotentFor J n1) (h2 : isBlockUnipotentFor J n2)
    (hX : ∀ d c, X d c ≠ 0 → bk J d + s ≤ bk J c + t) {d c : Fin N} (hd : bk J d = t) (hc : bk J c = s) :
    (n1 * X * n2) d c = X d c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [h2.2 c c rfl, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single d]
    · rw [h1.2 d d rfl, if_pos rfl, one_mul]
    · intro e _ hne
      by_cases q : bk J e = bk J d
      · rw [h1.2 d e q.symm, if_neg hne.symm, zero_mul]
      · by_cases q2 : bk J e < bk J d
        · rw [h1.1 d e q2, zero_mul]
        · have : X e c = 0 := by_contra fun z => by have := hX e c z; omega
          rw [this, mul_zero]
    · simp
  · intro e _ hne
    by_cases q : bk J e = bk J c
    · rw [h2.2 e c q, if_neg hne, mul_zero]
    · by_cases q2 : bk J c < bk J e
      · rw [h2.1 e c q2, mul_zero]
      · have : (n1 * X) d e = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun f _ => ?_
          by_cases q3 : bk J f < bk J d
          · rw [h1.1 d f q3, zero_mul]
          · have : X f e = 0 := by_contra fun z => by have := hX f e z; omega
            rw [this, mul_zero]
        rw [this, zero_mul]
  · simp
def selectBlock (J : Finset ℕ) (s t : ℕ) (X : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  of fun d c => if bk J d = t ∧ bk J c = s then X d c else 0
theorem selectBlock_ne {s t : ℕ} {X : Matrix (Fin N) (Fin N) R} {d c : Fin N} (h : selectBlock J s t X d c ≠ 0) :
    bk J d = t ∧ bk J c = s ∧ X d c ≠ 0 := by
  by_cases q : bk J d = t ∧ bk J c = s
  · refine ⟨q.1, q.2, ?_⟩
    simpa [selectBlock, q] using h
  · exact absurd (by simp [selectBlock, q]) h
theorem selectBlock_sq {s t : ℕ} (hst : s ≠ t) (X : Matrix (Fin N) (Fin N) R) : selectBlock J s t X * selectBlock J s t X = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_contra q
  have h1 := selectBlock_ne (left_ne_zero_of_mul q)
  have h2 := selectBlock_ne (right_ne_zero_of_mul q)
  omega
theorem selectBlock_map {S : Type} [CommRing S] (φ : R →+* S) (s t : ℕ) (X : Matrix (Fin N) (Fin N) R) :
    (selectBlock J s t X).map φ = selectBlock J s t (X.map φ) := by
  ext a b
  by_cases q : bk J a = t ∧ bk J b = s <;> simp [selectBlock, q]
end mat
theorem transpose_coordinate_bimultiplication {I I' : Finset ℕ} (A B : Matrix (Fin N) (Fin N) R) : (LL I I' A B)ᵀ = LL I I' Aᵀ Bᵀ := by
  ext p q; simp [AdelicUnipotentCoordinates.LL]
theorem sV_comp_ringHom {S : Type} [CommRing S] {I I' : Finset ℕ} (φ : R →+* S) (x : RelativeUnipotentIndex N I I' → R) :
    sV I I' (fun p => φ (x p)) = (sV I I' x).map φ := by
  ext a b
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b <;> simp [sV, q]
section ad
variable {E : Type} [Field E] [NumberField E] {I I' J : Finset ℕ}
theorem blockDiagonal_of_mem_adelicLevi {x : AdelicGeneralLinear E N} (h : x ∈ AdelicLevi₂ E (N := N) J) : isBlockDiagonalFor J (adelicMatrixHom₂ x) := fun a b e => by
  have h2 := FundamentalDomainFolding.mem_adelicLevi.1 h
  exact Prod.ext (Prod.ext (funext fun w => h2.1 w a b e) (funext fun w => h2.2.1 w a b e)) (h2.2.2 a b e)
theorem blockUnipotent_of_mem_adelicUnipotentRadical {x : AdelicGeneralLinear E N} (h : x ∈ AdelicUnipotentRadical₂ E (N := N) J) : isBlockUnipotentFor J (adelicMatrixHom₂ x) := by
  have h2 := WeightedUnfolding.mem_adelicUnipotentRadical₂.1 h
  refine ⟨fun a b e => Prod.ext (Prod.ext (funext fun w => (h2.1 w).1 a b e) (funext fun w => (h2.2.1 w).1 a b e)) (h2.2.2.1 a b e), fun a b e => ?_⟩
  by_cases q : a = b
  · subst q
    rw [if_pos rfl]
    exact Prod.ext (Prod.ext (funext fun w => ((h2.1 w).2 a a rfl).trans (if_pos rfl)) (funext fun w => ((h2.2.1 w).2 a a rfl).trans (if_pos rfl)))
      ((h2.2.2.2 a a rfl).trans (if_pos rfl))
  · rw [if_neg q]
    exact Prod.ext (Prod.ext (funext fun w => ((h2.1 w).2 a b e).trans (if_neg q)) (funext fun w => ((h2.2.1 w).2 a b e).trans (if_neg q)))
      ((h2.2.2.2 a b e).trans (if_neg q))
theorem zeta_eq {A B : AdelicGeneralLinear E N} (hA : A ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I)
    (x : AdelicRowVector E (RelativeUnipotentIndex N I I')) (p : RelativeUnipotentIndex N I I') :
    act x (iT (gL I I' A B)) p = (adelicMatrixHom₂ B⁻¹ * (sV I I' x)ᵀ * adelicMatrixHom₂ A⁻¹) p.1.2 p.1.1 := by
  have e : (adelicMatrixHom₂ A⁻¹)ᵀ * sV I I' x * (adelicMatrixHom₂ B⁻¹)ᵀ = (adelicMatrixHom₂ B⁻¹ * (sV I I' x)ᵀ * adelicMatrixHom₂ A⁻¹)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [act, vG_iT_eq_transpose, gL_inv hA hB, parabolic_linearMap_adelicMatrix (inv_mem hA) (inv_mem hB), transpose_coordinate_bimultiplication, vecMul_LL, e]
  rfl
end ad
end FrequencyHeightBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI archimedeanTrace_add)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FiniteDifferences₂
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem continuous_archimedean_trace : Continuous (trI : ArchimedeanCompletionProduct K → ℝ) := by
  unfold trI
  fun_prop
theorem continuous_exp_trace_dotProduct (y : ArchimedeanRowVector K ι) : Continuous fun x : ArchimedeanRowVector K ι => ((Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) : Circle) : ℂ) := by
  have h : Continuous fun x : ArchimedeanRowVector K ι => x ⬝ᵥ y := by
    unfold dotProduct
    fun_prop
  have c : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  exact c.comp (Circle.exp.continuous.comp (continuous_const.mul (continuous_archimedean_trace.comp h)))
def ShiftDifference (v : ArchimedeanRowVector K ι) (a : ArchimedeanRowVector K ι → ℂ) (x : ArchimedeanRowVector K ι) : ℂ := a x - a (x + v)
variable {v : ArchimedeanRowVector K ι} {a : ArchimedeanRowVector K ι → ℂ}
theorem continuous_Dv (ha : Continuous a) : Continuous (ShiftDifference v a) := ha.sub (ha.comp (continuous_id.add continuous_const))
theorem hasCompactSupport_Dv (ha : HasCompactSupport a) : HasCompactSupport (ShiftDifference v a) :=
  HasCompactSupport.sub ha (ha.comp_homeomorph (Homeomorph.addRight v))
theorem FI_Dv_eq_two_mul {y : ArchimedeanRowVector K ι} (hc : Continuous a) (hs : HasCompactSupport a)
    (hv : ((Circle.exp (2 * Real.pi * trI (v ⬝ᵥ y)) : Circle) : ℂ) = -1) : ArchimedeanFourierTransform₂ (ShiftDifference v a) y = 2 * ArchimedeanFourierTransform₂ a y := by
  have hp := continuous_exp_trace_dotProduct y
  have i1 : Integrable (fun x => a x * ((Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) : Circle) : ℂ)) (μI K ι) :=
    (hc.mul hp).integrable_of_hasCompactSupport hs.mul_right
  have i2 : Integrable (fun x => a (x + v) * ((Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) : Circle) : ℂ)) (μI K ι) :=
    ((hc.comp (continuous_id.add continuous_const)).mul hp).integrable_of_hasCompactSupport
      (hs.comp_homeomorph (Homeomorph.addRight v)).mul_right
  have sh : ∀ x : ArchimedeanRowVector K ι, ((Circle.exp (2 * Real.pi * trI ((x + v) ⬝ᵥ y)) : Circle) : ℂ) =
      -((Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) : Circle) : ℂ) := fun x => by
    rw [add_dotProduct, archimedeanTrace_add, mul_add, Circle.exp_add, Circle.coe_mul, hv]
    ring
  have e := integral_add_right_eq_self (μ := μI K ι) (fun x => a x * ((Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) : Circle) : ℂ)) v
  simp only [sh] at e
  have e2 : ∫ x, a (x + v) * ((Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) : Circle) : ℂ) ∂μI K ι = - ArchimedeanFourierTransform₂ a y := by
    rw [ArchimedeanFourierTransform₂, ← e, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by simp)
  have e3 : ArchimedeanFourierTransform₂ (ShiftDifference v a) y = ArchimedeanFourierTransform₂ a y - ∫ x, a (x + v) * ((Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) : Circle) : ℂ) ∂μI K ι := by
    rw [ArchimedeanFourierTransform₂, ArchimedeanFourierTransform₂, ← integral_sub i1 i2]
    exact integral_congr_ae (.of_forall fun x => by simp only [ShiftDifference]; ring)
  rw [e3, e2]; ring
theorem iter_props (hc : Continuous a) (hs : HasCompactSupport a) (k : ℕ) :
    Continuous ((ShiftDifference v)^[k] a) ∧ HasCompactSupport ((ShiftDifference v)^[k] a) := by
  induction k with
  | zero => exact ⟨hc, hs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨continuous_Dv ih.1, hasCompactSupport_Dv ih.2⟩
theorem FI_iterate_Dv_eq_two_pow_mul {y : ArchimedeanRowVector K ι} (hc : Continuous a) (hs : HasCompactSupport a)
    (hv : ((Circle.exp (2 * Real.pi * trI (v ⬝ᵥ y)) : Circle) : ℂ) = -1) (k : ℕ) : ArchimedeanFourierTransform₂ ((ShiftDifference v)^[k] a) y = 2 ^ k * ArchimedeanFourierTransform₂ a y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', FI_Dv_eq_two_mul (iter_props hc hs k).1 (iter_props hc hs k).2 hv, ih]
    ring
theorem iter_sup {ρ : ℝ} (ha : ∀ x, a x ≠ 0 → ‖x‖ ≤ ρ) (k : ℕ) : ∀ x, (ShiftDifference v)^[k] a x ≠ 0 → ‖x‖ ≤ ρ + k * ‖v‖ := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    by_cases h : (ShiftDifference v)^[k] a x = 0
    · have h2 : (ShiftDifference v)^[k] a (x + v) ≠ 0 := fun q => hx (by rw [ShiftDifference, h, q, sub_zero])
      have h3 := ih _ h2
      have h4 : ‖x‖ ≤ ‖x + v‖ + ‖v‖ := by
        simpa using norm_sub_le (x + v) v
      push_cast; linarith
    · have h3 := ih _ h
      have := norm_nonneg v
      push_cast; nlinarith
theorem iter_line (τ : ℝ) (x v₀ : ArchimedeanRowVector K ι) (hv : v = τ • v₀) (k : ℕ) : ∀ σ : ℝ,
    (ShiftDifference v)^[k] a (x + σ • v₀) = (dl τ)^[k] (fun s : ℝ => a (x + s • v₀)) σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro σ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ShiftDifference, dl, ← ih σ, ← ih (σ + τ), hv, add_smul, add_assoc]
theorem two_pow_mul_norm_FI_le {r : ℕ} {y v₀ : ArchimedeanRowVector K ι} {τ ρ M : ℝ} (hτ : 0 ≤ τ) (hc : Continuous a) (hs : HasCompactSupport a)
    (ha : ∀ x, a x ≠ 0 → ‖x‖ ≤ ρ) (hn : ‖τ • v₀‖ ≤ 1)
    (hl : ∀ x : ArchimedeanRowVector K ι, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => a (x + s • v₀)) ∧
      ∀ σ : ℝ, ‖iteratedDeriv r (fun s : ℝ => a (x + s • v₀)) σ‖ ≤ M)
    (hv : ((Circle.exp (2 * Real.pi * trI ((τ • v₀) ⬝ᵥ y)) : Circle) : ℂ) = -1) :
    2 ^ r * ‖ArchimedeanFourierTransform₂ a y‖ ≤ τ ^ r * M * (μI K ι).real (Metric.closedBall 0 (ρ + r)) := by
  have e := FI_iterate_Dv_eq_two_pow_mul (v := τ • v₀) hc hs hv r
  have e2 : 2 ^ r * ‖ArchimedeanFourierTransform₂ a y‖ = ‖ArchimedeanFourierTransform₂ ((ShiftDifference (τ • v₀))^[r] a) y‖ := by
    rw [e]; simp
  rw [e2]
  have hb : ∀ x, ‖(ShiftDifference (τ • v₀))^[r] a x‖ ≤ τ ^ r * M := fun x => by
    have := iter_bound r (hl x).1 hτ (hl x).2 0
    rw [← iter_line τ x v₀ rfl r 0] at this
    simpa using this
  have hsup : ∀ x, x ∉ Metric.closedBall (0 : ArchimedeanRowVector K ι) (ρ + r) → (ShiftDifference (τ • v₀))^[r] a x = 0 := fun x hx => by
    by_contra h
    refine hx (mem_closedBall_zero_iff.2 ((iter_sup ha r x h).trans ?_))
    have : (r : ℝ) * ‖τ • v₀‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg r)
    linarith
  have hM : 0 ≤ τ ^ r * M := (norm_nonneg _).trans (hb 0)
  have hfin : (μI K ι) (Metric.closedBall 0 (ρ + r)) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  rw [ArchimedeanFourierTransform₂, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : ArchimedeanRowVector K ι) (ρ + r)) fun x hx => by
    rw [hsup x hx, zero_mul]]
  refine norm_setIntegral_le_of_norm_le_const hfin fun x _ => ?_
  rw [norm_mul, Circle.norm_coe, mul_one]
  exact hb x
end FiniteDifferences₂
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Module
open RankinSelbergTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (trI archimedeanTrace_add)
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FiniteDifferences₂
open AdelicUnipotentCoordinates (aP Loc ProductFourierDecay)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem norm_le_of_forall_complexPlace_norm_le (hE : IsEmpty (RP K)) {x : ArchimedeanRowVector K ι} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ w, ‖fun j => (x j).2 w‖ ≤ ρ) : ‖x‖ ≤ ρ := by
  refine (pi_norm_le_iff_of_nonneg hρ).2 fun j => ?_
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg hρ).2 fun b => (hE.false b).elim
  · exact (pi_norm_le_iff_of_nonneg hρ).2 fun w => (norm_le_pi_norm (fun j => (x j).2 w) j).trans (h w)
theorem ex_place (hE : IsEmpty (RP K)) {y : ArchimedeanRowVector K ι} (hy : 0 < ‖y‖) : ∃ i w, ‖(y i).2 w‖ = ‖y‖ := by
  by_contra h
  push Not at h
  have hl : ∀ i w, ‖(y i).2 w‖ < ‖y‖ := fun i w =>
    lt_of_le_of_ne ((norm_le_pi_norm _ w).trans ((norm_snd_le _).trans (norm_le_pi_norm y i))) (h i w)
  refine lt_irrefl _ ((pi_norm_lt_iff hy).2 fun i => ?_)
  rw [Prod.norm_def]
  exact max_lt ((pi_norm_lt_iff hy).2 fun b => (hE.false b).elim) ((pi_norm_lt_iff hy).2 (hl i))
def v0 (i : ι) (w : CP K) (u : ℂ) : ArchimedeanRowVector K ι := Pi.single i (0, Pi.single w u)
theorem v0_norm (i : ι) (w : CP K) (u : ℂ) : ‖v0 i w u‖ ≤ ‖u‖ := by
  have hu := norm_nonneg u
  refine (pi_norm_le_iff_of_nonneg hu).2 fun j => ?_
  by_cases h : j = i
  · subst h
    simp only [v0, Pi.single_eq_same]
    rw [Prod.norm_def]
    refine max_le (by simp) ((pi_norm_le_iff_of_nonneg hu).2 fun w' => ?_)
    by_cases h' : w' = w
    · subst h'; simp
    · simp [h']
  · simp [v0, h]
theorem complexPlaceProduct_add_smul_single (F : CP K → (ι → ℂ) → ℂ) (x : ArchimedeanRowVector K ι) (i : ι) (w : CP K) (u : ℂ) (s : ℝ) :
    aP F (x + s • v0 i w u) = (∏ w' ∈ Finset.univ.erase w, F w' fun j => (x j).2 w') *
      F w ((fun j => (x j).2 w) + ((s : ℂ) * u) • Pi.single i 1) := by
  rw [aP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun w' hw' => ?_
    congr 1; funext j
    have hne : w' ≠ w := Finset.ne_of_mem_erase hw'
    by_cases h : j = i
    · subst h; simp [v0, hne]
    · simp [v0, h]
  · congr 1; funext j
    by_cases h : j = i
    · subst h; simp [v0]
    · simp [v0, h]
theorem tr_line (τ : ℝ) (y : ArchimedeanRowVector K ι) (i : ι) (w : CP K) (u : ℂ) :
    trI ((τ • v0 i w u) ⬝ᵥ y) = 2 * τ * (u * (y i).2 w).re := by
  have e1 : (τ • v0 i w u) ⬝ᵥ y = ((0, Pi.single w ((τ : ℂ) * u * (y i).2 w)) : ArchimedeanCompletionProduct K) := by
    rw [dotProduct, Finset.sum_eq_single i (fun j _ h => by simp [v0, h]) (by simp)]
    refine Prod.ext ?_ (funext fun w' => ?_)
    · funext b; simp [v0]
    · by_cases h : w' = w
      · subst h; simp [v0]
      · simp [v0, h]
  rw [e1, trI]
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single w (fun b _ h => by simp [h]) (by simp)]
  simp only [Pi.single_eq_same, mul_assoc, Complex.re_ofReal_mul]
theorem complexPlaceProduct_continuous_hasCompactSupport {F : CP K → (ι → ℂ) → ℂ} {ρ : ℝ} (hE : IsEmpty (RP K)) (hρ : 0 ≤ ρ) (hc : ∀ w, Continuous (F w))
    (hs : ∀ w x, F w x ≠ 0 → ‖x‖ ≤ ρ) :
    Continuous (aP F) ∧ HasCompactSupport (aP F) ∧ ∀ x : ArchimedeanRowVector K ι, aP F x ≠ 0 → ‖x‖ ≤ ρ := by
  have hsup : ∀ x : ArchimedeanRowVector K ι, aP F x ≠ 0 → ‖x‖ ≤ ρ := fun x hx =>
    norm_le_of_forall_complexPlace_norm_le hE hρ fun w => hs w _ ((Finset.prod_ne_zero_iff.1 hx) w (Finset.mem_univ w))
  refine ⟨?_, HasCompactSupport.intro (isCompact_closedBall (0 : ArchimedeanRowVector K ι) ρ) fun x hx => ?_, hsup⟩
  · refine continuous_finsetProd _ fun w _ => (hc w).comp ?_
    fun_prop
  · by_contra h
    exact hx (mem_closedBall_zero_iff.2 (hsup x h))
end FiniteDifferences₂
namespace AdelicUnipotentCoordinates
open FiniteDifferences₂
theorem fid (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] : ProductFourierDecay K ι := by
  intro hE
  refine ⟨finrank ℝ (ArchimedeanRowVector K ι), fun r => ?_⟩
  have hV : 0 ≤ (μI K ι).real (Metric.closedBall 0 1) := measureReal_nonneg
  refine ⟨(μI K ι).real (Metric.closedBall 0 1) * (1 + r) ^ finrank ℝ (ArchimedeanRowVector K ι), by positivity, ?_⟩
  intro F c W ρ hρ hc hW hL
  obtain ⟨h1, h2, h3⟩ := complexPlaceProduct_continuous_hasCompactSupport (ι := ι) hE (zero_le_one.trans hρ) (fun w => (hL w).cont) (fun w x h => (hL w).sup x h)
  refine ⟨⟨h1, h2⟩, fun y hy => ?_⟩
  have hn : 0 < ‖y‖ := zero_lt_one.trans_le hy
  obtain ⟨i, w, hi⟩ := ex_place hE hn
  have hnc : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = conj ((y i).2 w) / (‖y‖ : ℝ) := ⟨_, rfl⟩
  have hY : u * (y i).2 w = (‖y‖ : ℝ) := by
    rw [hu, div_mul_eq_mul_div, Complex.conj_mul', hi, div_eq_iff hnc]
    ring
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, RCLike.norm_conj, hi, Complex.norm_real, norm_norm, div_self hn.ne']
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ‖y‖⁻¹ / 4 := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ ‖y‖⁻¹ := by rw [hτ]; have := inv_nonneg.2 hn.le; linarith
  have hτ2 : τ ≤ 1 := hτ1.trans (inv_le_one_of_one_le₀ hy)
  have hm : 0 < Fintype.card (CP K) := Fintype.card_pos_iff.2 ⟨w⟩
  have hP : ∀ x : ArchimedeanRowVector K ι, ‖∏ w' ∈ Finset.univ.erase w, F w' fun j => (x j).2 w'‖ ≤ W ^ (Fintype.card (CP K) - 1) := fun x => by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w' _ => (hL w').bd _).trans ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  have hline : ∀ x : ArchimedeanRowVector K ι, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => aP F (x + s • v0 i w u)) ∧
      ∀ σ : ℝ, ‖iteratedDeriv r (fun s : ℝ => aP F (x + s • v0 i w u)) σ‖ ≤ W ^ (Fintype.card (CP K) - 1) * (c ^ r * W) := fun x => by
    obtain ⟨l1, l2⟩ := (hL w).line (fun j => (x j).2 w) i u hun
    simp only [complexPlaceProduct_add_smul_single]
    refine ⟨contDiff_const.mul l1, fun σ => ?_⟩
    have hr : ((r : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    rw [iteratedDeriv_const_mul _ (l1.of_le hr).contDiffAt, norm_mul]
    exact mul_le_mul (hP x) (l2 σ) (norm_nonneg _) (pow_nonneg hW _)
  have hph : ((Circle.exp (2 * Real.pi * trI ((τ • v0 i w u) ⬝ᵥ y)) : Circle) : ℂ) = -1 := by
    rw [tr_line, hY, Complex.ofReal_re, hτ, Circle.coe_exp]
    have : 2 * Real.pi * (2 * (‖y‖⁻¹ / 4) * ‖y‖) = Real.pi := by
      field_simp
      ring
    rw [this, Complex.exp_pi_mul_I]
  have hnv : ‖τ • v0 i w u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hτ0]
    have := v0_norm (K := K) i w u
    rw [hun] at this
    exact mul_le_one₀ hτ2 (norm_nonneg _) this
  have key := two_pow_mul_norm_FI_le hτ0 h1 h2 h3 hnv hline hph
  have hvol : (μI K ι).real (Metric.closedBall 0 (ρ + r)) ≤ (1 + r) ^ finrank ℝ (ArchimedeanRowVector K ι) * ρ ^ finrank ℝ (ArchimedeanRowVector K ι) * (μI K ι).real (Metric.closedBall 0 1) := by
    rw [Measure.addHaar_real_closedBall' _ _ (by positivity), ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hV
    have : (r : ℝ) ≤ r * ρ := le_mul_of_one_le_right (Nat.cast_nonneg r) hρ
    nlinarith
  have hcW : W ^ (Fintype.card (CP K) - 1) * (c ^ r * W) = c ^ r * W ^ Fintype.card (CP K) := by
    conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    ring
  rw [hcW] at key
  have h2r : ‖ArchimedeanFourierTransform₂ (aP F) y‖ ≤ 2 ^ r * ‖ArchimedeanFourierTransform₂ (aP F) y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
  have hB : 0 ≤ c ^ r * W ^ Fintype.card (CP K) := by positivity
  calc ‖ArchimedeanFourierTransform₂ (aP F) y‖ ≤ τ ^ r * (c ^ r * W ^ Fintype.card (CP K)) * (μI K ι).real (Metric.closedBall 0 (ρ + r)) := h2r.trans key
    _ ≤ ‖y‖⁻¹ ^ r * (c ^ r * W ^ Fintype.card (CP K)) * ((1 + r) ^ finrank ℝ (ArchimedeanRowVector K ι) * ρ ^ finrank ℝ (ArchimedeanRowVector K ι) * (μI K ι).real (Metric.closedBall 0 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ0 hτ1 _) hB) hvol measureReal_nonneg (by positivity)
    _ = _ := by ring
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
theorem pack {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (r : ℕ) (hr : finrank ℝ F < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} (v : α → F),
    (∀ a b, a ≠ b → 1 ≤ ‖v a - v b‖) → (∀ a, 1 ≤ ‖v a‖) → Summable (fun a => ‖v a‖⁻¹ ^ r) ∧ ∑' a, ‖v a‖⁻¹ ^ r ≤ C := by
  have hi : Integrable (fun x : F => (1 + ‖x‖) ^ (-(r : ℝ))) μ := integrable_one_add_norm (by exact_mod_cast hr)
  set h : F → ℝ := fun x => (1 + ‖x‖) ^ (-(r : ℝ)) with hh
  have h0 : ∀ x, 0 ≤ h x := fun x => by positivity
  set V : ℝ := μ.real (Metric.ball (0 : F) (1 / 2)) with hV
  have V0 : 0 < V := by
    refine ENNReal.toReal_pos (Metric.measure_ball_pos μ _ (by norm_num)).ne' measure_ball_lt_top.ne
  refine ⟨3 ^ r * (∫ x, h x ∂μ) / V, by have : 0 ≤ ∫ x, h x ∂μ := (integral_nonneg (fun x => h0 x)); positivity, fun {α} v s1 s2 => ?_⟩
  have fin : ∀ u : Finset α, ∑ a ∈ u, ‖v a‖⁻¹ ^ r ≤ 3 ^ r * (∫ x, h x ∂μ) / V := fun u => by
    classical
    have disj : Set.Pairwise (u : Set α) (Function.onFun Disjoint fun a => Metric.ball (v a) (1 / 2)) := fun a _ b _ ab => by
      refine Set.disjoint_left.2 fun x h1 h2 => ?_
      have := s1 a b ab
      have d : ‖v a - v b‖ ≤ dist x (v a) + dist x (v b) := by
        rw [← dist_eq_norm, dist_comm x]; exact dist_triangle _ _ _
      have e1 := Metric.mem_ball.1 h1
      have e2 := Metric.mem_ball.1 h2
      linarith
    have e := integral_biUnion_finset (μ := μ) (f := h) u (fun a _ => Metric.isOpen_ball.measurableSet) disj fun a _ => hi.integrableOn
    have le := setIntegral_le_integral (μ := μ) (s := ⋃ a ∈ u, Metric.ball (v a) (1 / 2)) hi (.of_forall h0)
    have lo : ∀ a ∈ u, (3 ^ r)⁻¹ * ‖v a‖⁻¹ ^ r * V ≤ ∫ x in Metric.ball (v a) (1 / 2), h x ∂μ := fun a _ => by
      have vol : μ.real (Metric.ball (v a) (1 / 2)) = V := by
        simp only [hV, Measure.real, Measure.addHaar_ball_center]
      have fv : μ (Metric.ball (v a) (1 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
      have c : ∫ x in Metric.ball (v a) (1 / 2), (3 ^ r)⁻¹ * ‖v a‖⁻¹ ^ r ∂μ = (3 ^ r)⁻¹ * ‖v a‖⁻¹ ^ r * V := by
        rw [setIntegral_const, vol, smul_eq_mul, mul_comm]
      rw [← c]
      refine setIntegral_mono_on (integrableOn_const fv) hi.integrableOn Metric.isOpen_ball.measurableSet fun x hx => ?_
      have hx' : ‖x‖ ≤ ‖v a‖ + 1 / 2 := by
        have := Metric.mem_ball.1 hx
        rw [dist_eq_norm] at this
        have := norm_sub_norm_le x (v a)
        linarith
      have b1 : 1 + ‖x‖ ≤ 3 * ‖v a‖ := by linarith [s2 a]
      have p : 0 < ‖v a‖ := by linarith [s2 a]
      show _ ≤ (1 + ‖x‖) ^ (-(r : ℝ))
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, ← inv_pow, ← mul_pow, ← mul_inv]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) b1) _
    have sum : (3 ^ r)⁻¹ * (∑ a ∈ u, ‖v a‖⁻¹ ^ r) * V ≤ ∫ x, h x ∂μ := by
      refine le_trans ?_ le
      rw [e, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum lo
    rw [le_div_iff₀ V0]
    have t3 : (0 : ℝ) < 3 ^ r := by positivity
    calc _ = 3 ^ r * ((3 ^ r)⁻¹ * (∑ a ∈ u, ‖v a‖⁻¹ ^ r) * V) := by field_simp
      _ ≤ _ := by gcongr
  have sm : Summable fun a => ‖v a‖⁻¹ ^ r := summable_of_sum_le (fun a => by positivity) fin
  exact ⟨sm, sm.tsum_le_of_sum_le fin⟩
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem psf_eq_one_of_Ff_ne_zero {b : (ι → FiniteAdeles₄ K) → ℂ} {y z : ι → FiniteAdeles₄ K} (hb : ∀ x, b (x + z) = b x) (h : Ff b y ≠ 0) :
    ((finiteAdeleAddChar (z ⬝ᵥ y) : Circle) : ℂ) = 1 := by
  have e := integral_add_right_eq_self (μ := μf K ι) (fun x => b x * ((finiteAdeleAddChar (x ⬝ᵥ y) : Circle) : ℂ)) z
  have : ∫ x, b (x + z) * ((finiteAdeleAddChar ((x + z) ⬝ᵥ y) : Circle) : ℂ) ∂μf K ι = Ff b y * ((finiteAdeleAddChar (z ⬝ᵥ y) : Circle) : ℂ) := by
    rw [Ff, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hb, add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  rw [this] at e
  exact mul_left_cancel₀ h (e.trans (mul_one _).symm)
open scoped Classical in
theorem lev_of_dual : ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ y : ι → FiniteAdeles₄ K, (∀ o : ι → FiniteAdeles₄ K, (∀ i, o i ∈ IntegralFiniteAdeles₃ K) → ((finiteAdeleAddChar (o ⬝ᵥ y) : Circle) : ℂ) = 1) →
    HasFiniteAdelicLevel D₀ y := by
  obtain ⟨M, β, hM, -, hb⟩ := (oneF (K := K) (ι := ι)).ft.lev
  refine ⟨M, hM, fun y h => (hb y).2 ?_⟩
  have ms : MeasurableSet {x : ι → FiniteAdeles₄ K | HasFiniteAdelicLevel 1 x} := (isCompact_hasFiniteAdelicLevel (K := K) (ι := ι) one_pos).measurableSet
  have : Ff (fun y : ι → FiniteAdeles₄ K => if HasFiniteAdelicLevel 1 y then (1 : ℂ) else 0) y = 1 := by
    have e : ∀ x : ι → FiniteAdeles₄ K, (if HasFiniteAdelicLevel 1 x then (1 : ℂ) else 0) * ((finiteAdeleAddChar (x ⬝ᵥ y) : Circle) : ℂ) =
        Set.indicator {x | HasFiniteAdelicLevel 1 x} (fun _ => (1 : ℂ)) x := fun x => by
      by_cases c : HasFiniteAdelicLevel 1 x
      · rw [if_pos c, Set.indicator_of_mem (show x ∈ {x | HasFiniteAdelicLevel 1 x} from c), one_mul]
        exact h x fun i => by simpa using c i
      · rw [if_neg c, Set.indicator_of_notMem (show x ∉ {x | HasFiniteAdelicLevel 1 x} from c), zero_mul]
    simp only [Ff, e]
    rw [integral_indicator_const _ ms, Measure.real, O_vol]
    simp
  rw [this]; exact one_ne_zero
theorem levF_mul_of_Ff_ne_zero {b : (ι → FiniteAdeles₄ K) → ℂ} {y : ι → FiniteAdeles₄ K} {D D₀ : ℕ} (hb : ∀ y z, IsIntegralAdelicMultiple D z → b (y + z) = b y)
    (h₀ : ∀ y : ι → FiniteAdeles₄ K, (∀ o : ι → FiniteAdeles₄ K, (∀ i, o i ∈ IntegralFiniteAdeles₃ K) → ((finiteAdeleAddChar (o ⬝ᵥ y) : Circle) : ℂ) = 1) → HasFiniteAdelicLevel D₀ y)
    (h : Ff b y ≠ 0) : HasFiniteAdelicLevel (D * D₀) y := by
  have := h₀ (fun i => (D : FiniteAdeles₄ K) * y i) fun o ho => by
    have e : o ⬝ᵥ (fun i => (D : FiniteAdeles₄ K) * y i) = (fun i => (D : FiniteAdeles₄ K) * o i) ⬝ᵥ y := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact psf_eq_one_of_Ff_ne_zero (fun x => hb x _ fun i => ⟨o i, ho i, rfl⟩) h
  intro i
  have c := this i
  have e : ((D * D₀ : ℕ) : FiniteAdeles₄ K) * y i = (D₀ : FiniteAdeles₄ K) * ((D : FiniteAdeles₄ K) * y i) := by push_cast; ring
  rw [e]; exact c
theorem norm_Ff_le_integral_norm (b : (ι → FiniteAdeles₄ K) → ℂ) (y : ι → FiniteAdeles₄ K) : ‖Ff b y‖ ≤ ∫ x, ‖b x‖ ∂μf K ι :=
  (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x => by simp only [norm_mul, Circle.norm_coe, mul_one]))
open scoped Classical in
theorem pl : AffinePoissonEstimate K ι := by
  obtain ⟨D₀, hD₀, dual⟩ := lev_of_dual (K := K) (ι := ι)
  refine ⟨finrank ℝ (ArchimedeanRowVector K ι) + 1, D₀, hD₀, fun r hr => ?_⟩
  obtain ⟨C, C0, hC⟩ := pack (μI K ι) r (by omega)
  refine ⟨C, C0, fun a b g s D lam A hD hl hA ac as bs binv fa ht => ?_⟩
  obtain ⟨Nb, β, hNb, β0, hb⟩ := bs.lev
  set k : ℝ := nd K ι + 1 with hk
  have k0 : 0 ≤ k := by have := zero_le_nd (K := K) (ι := ι); linarith
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, ∀ y, ‖a y‖ ≤ A₁ * (1 + ‖y‖) ^ (-k) := by
    have c1 : Continuous fun y => a y * (((1 + ‖y‖) ^ k : ℝ) : ℂ) := ac.mul (Complex.continuous_ofReal.comp
      (Continuous.rpow_const (by fun_prop) fun y => Or.inl (by positivity)))
    obtain ⟨c, hc⟩ := c1.bounded_above_of_compact_support (as.mul_right)
    refine ⟨c, fun y => ?_⟩
    have p : 0 < (1 + ‖y‖) ^ k := by positivity
    have := hc y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le] at this
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ p]
    exact this
  have bd := bd_pure_tensor hA₁ hb
  obtain ⟨N', C', hN', hB⟩ := bd.tr hNb k0 s g
  have hc : Continuous fun x => pureTensor₃ a b (s + act x g) :=
    (continuous_pureTensor ac bs.1.continuous).comp (continuous_const.add (act_cont continuous_id continuous_const))
  set Φ : AdelicRowVector K ι → ℂ := fun x => pureTensor₃ a b (s + act x g) with hΦ
  have adp := ad_pos g
  have hFT : ∀ y, ‖RankinSelbergTheory.FT Φ y‖ = (ad g)⁻¹ * (‖ArchimedeanFourierTransform₂ a (inf (act y (iT g)))‖ * ‖Ff b (fin (act y (iT g)))‖) := fun y => by
    have e1 := fourier_comp_act (fun z => pureTensor₃ a b (s + z)) g y
    have e2 := fourier_translate_mul_char (pureTensor₃ a b) s 0 (act y (iT g))
    simp only [dotProduct_zero, AddChar.map_zero_eq_one, mul_one, add_zero] at e2
    have e3 : RankinSelbergTheory.FT Φ y = _ := e1
    rw [e3, e2, norm_mul, norm_mul, fourier_pure_tensor, psK.nrm, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg adp.le]
    simp [pureTensor₃, norm_mul]
  have hz : ∀ η : ι → K, ¬ Lev (D * D₀) (act (rv η) (iT g)) → RankinSelbergTheory.FT Φ (rv η) = 0 := fun η h => by
    rw [← norm_eq_zero, hFT]
    have : Ff b (fin (act (rv η) (iT g))) = 0 := by
      by_contra c
      exact h (levF_mul_of_Ff_ne_zero binv dual c)
    simp [this]
  set T : (ι → K) → ArchimedeanRowVector K ι := fun η => inf (act (rv η) (iT g)) with hT
  have Tsub : ∀ p q, T (p - q) = T p - T q := fun p q => by
    have : act (rv p) (iT g) = act (rv (p - q)) (iT g) + act (rv q) (iT g) := by
      rw [← act_add, ← rationalVector_add₃, sub_add_cancel]
    simp only [hT, this]
    funext i; simp [inf]
  have Lsub : ∀ p q, Lev (D * D₀) (act (rv p) (iT g)) → Lev (D * D₀) (act (rv q) (iT g)) → Lev (D * D₀) (act (rv (p - q)) (iT g)) := fun p q h1 h2 => by
    have : act (rv (p - q)) (iT g) = act (rv p) (iT g) - act (rv q) (iT g) := by
      rw [eq_sub_iff_add_eq, ← act_add, ← rationalVector_add₃, sub_add_cancel]
    rw [this]; exact h1.sub h2
  let α := {η : ι → K // Lev (D * D₀) (act (rv η) (iT g)) ∧ η ≠ 0}
  let v : α → ArchimedeanRowVector K ι := fun a => lam⁻¹ • T a.1
  have li : 0 < lam⁻¹ := inv_pos.2 hl
  have s2 : ∀ a : α, 1 ≤ ‖v a‖ := fun a => by
    have := ht a.1 a.2.2 a.2.1
    simp only [v, norm_smul, Real.norm_of_nonneg li.le]
    rw [inv_mul_eq_div, one_le_div hl]; exact this
  have s1 : ∀ a b : α, a ≠ b → 1 ≤ ‖v a - v b‖ := fun a b ab => by
    have n0 : a.1 - b.1 ≠ 0 := sub_ne_zero.2 fun e => ab (Subtype.ext e)
    have := ht _ n0 (Lsub _ _ a.2.1 b.2.1)
    have e : v a - v b = lam⁻¹ • T (a.1 - b.1) := by simp only [v, Tsub, smul_sub]
    rw [e, norm_smul, Real.norm_of_nonneg li.le, inv_mul_eq_div, one_le_div hl]; exact this
  obtain ⟨p1, p2⟩ := hC v s1 s2
  set W : ℝ := ∫ x, ‖b x‖ ∂μf K ι with hW
  have W0 : 0 ≤ W := integral_nonneg fun x => norm_nonneg _
  set c : ℝ := (ad g)⁻¹ * A * lam⁻¹ ^ r * W with hc'
  have c0 : 0 ≤ c := by positivity
  have hbd : ∀ a : α, ‖RankinSelbergTheory.FT Φ (rv a.1)‖ ≤ c * ‖v a‖⁻¹ ^ r := fun a => by
    have t1 := ht a.1 a.2.2 a.2.1
    have e : ‖v a‖⁻¹ = lam * ‖T a.1‖⁻¹ := by
      simp only [v, norm_smul, Real.norm_of_nonneg li.le, mul_inv, inv_inv]
    have t2 := fa _ t1
    have t3 := norm_Ff_le_integral_norm b (fin (act (rv a.1) (iT g)))
    rw [hFT, e, mul_pow]
    have t4 : lam⁻¹ ^ r * lam ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hl.ne', one_pow]
    calc _ ≤ (ad g)⁻¹ * ((A * ‖T a.1‖⁻¹ ^ r) * W) := by gcongr
      _ = (ad g)⁻¹ * A * (lam⁻¹ ^ r * lam ^ r) * W * ‖T a.1‖⁻¹ ^ r := by rw [t4]; ring
      _ = _ := by simp only [hc']; ring
  have sf : Summable fun a : α => RankinSelbergTheory.FT Φ (rv a.1) := Summable.of_norm_bounded (p1.mul_left c) hbd
  let g₂ : (ι → K) → ℂ := fun η => if η = 0 then 0 else RankinSelbergTheory.FT Φ (rv η)
  have inj : Function.Injective (Subtype.val : α → (ι → K)) := Subtype.val_injective
  have sup : ∀ η ∉ Set.range (Subtype.val : α → (ι → K)), g₂ η = 0 := fun η h => by
    by_cases e : η = 0
    · simp [g₂, e]
    · simp only [g₂, if_neg e]
      exact hz η fun l => h ⟨⟨η, l, e⟩, rfl⟩
  have comp : g₂ ∘ (Subtype.val : α → (ι → K)) = fun a => RankinSelbergTheory.FT Φ (rv a.1) := by
    funext a; simp [g₂, a.2.2]
  have s3 : Summable g₂ := (inj.summable_iff sup).1 (comp ▸ sf)
  have t3 : ∑' η, g₂ η = ∑' a : α, RankinSelbergTheory.FT Φ (rv a.1) := by
    rw [← inj.tsum_eq (fun η h => by
      by_contra c
      exact (show g₂ η ≠ 0 from h) (sup η c))]
    exact tsum_congr fun a => by simp [g₂, a.2.2]
  have hs := s3.hasSum.add (hasSum_ite_eq (0 : ι → K) (RankinSelbergTheory.FT Φ (rv 0)))
  have hf : (fun η => g₂ η + if η = 0 then RankinSelbergTheory.FT Φ (rv 0) else 0) = fun η => RankinSelbergTheory.FT Φ (rv η) := by
    funext η
    by_cases e : η = 0
    · simp [g₂, e]
    · simp [g₂, e]
  rw [hf] at hs
  have ps := poisson0 hc hB hN' (by rw [hk]; linarith : nd K ι < k) hs.summable
  have f0 : RankinSelbergTheory.FT Φ (rv 0) = ∫ x, Φ x ∂μV K ι := by
    simp [RankinSelbergTheory.FT, rationalVector_zero₂]
  have eq : (∑' ξ, Φ (rv ξ)) - ∫ x, Φ x ∂μV K ι = ∑' a : α, RankinSelbergTheory.FT Φ (rv a.1) := by
    rw [ps, hs.tsum_eq, t3, f0, add_sub_cancel_right]
  rw [eq]
  refine (tsum_of_norm_bounded (p1.hasSum.mul_left c) hbd).trans ?_
  calc c * _ ≤ c * C := by gcongr
    _ = _ := by simp only [hc']; ring
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ eC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm
section gen
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem tensor_summable_and_integrable {a : ArchimedeanRowVector K ι → ℂ} {b : (ι → FiniteAdeles₄ K) → ℂ} (g : GA K ι) (s : AdelicRowVector K ι) (ac : Continuous a) (as : HasCompactSupport a) (bs : FiniteSchwartzBruhat b) :
    Summable (fun ξ : ι → K => pureTensor₃ a b (s + act (rv ξ) g)) ∧ Integrable (fun x => pureTensor₃ a b (s + act x g)) (μV K ι) := by
  obtain ⟨Nb, β, hNb, β0, hb⟩ := bs.lev
  set k : ℝ := nd K ι + 1 with hk
  have k0 : 0 ≤ k := by have := zero_le_nd (K := K) (ι := ι); linarith
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, ∀ y, ‖a y‖ ≤ A₁ * (1 + ‖y‖) ^ (-k) := by
    have c1 : Continuous fun y => a y * (((1 + ‖y‖) ^ k : ℝ) : ℂ) := ac.mul (Complex.continuous_ofReal.comp
      (Continuous.rpow_const (by fun_prop) fun y => Or.inl (by positivity)))
    obtain ⟨c, hc⟩ := c1.bounded_above_of_compact_support (as.mul_right)
    refine ⟨c, fun y => ?_⟩
    have p : 0 < (1 + ‖y‖) ^ k := by positivity
    have := hc y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le] at this
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ p]
    exact this
  obtain ⟨N', C', hN', hB⟩ := (bd_pure_tensor hA₁ hb).tr hNb k0 s g
  have hc : Continuous fun x => pureTensor₃ a b (s + act x g) :=
    (continuous_pureTensor ac bs.1.continuous).comp (continuous_const.add (act_cont continuous_id continuous_const))
  have kk : nd K ι < k := by rw [hk]; linarith
  exact ⟨hB.sum hN' kk, hB.int hN' kk hc.aestronglyMeasurable⟩
end gen
theorem Loc.mono {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {c c' W ρ ρ' : ℝ} {F : (ι → ℂ) → ℂ} (h : Loc r c W ρ F) (hc0 : 0 ≤ c) (hc : c ≤ c') (hW : 0 ≤ W) (hρ : ρ ≤ ρ') :
    Loc r c' W ρ' F where
  cont := h.cont
  bd := h.bd
  sup x e := (h.sup x e).trans hρ
  line x i u hu := ⟨(h.line x i u hu).1, fun σ => ((h.line x i u hu).2 σ).trans (by gcongr)⟩
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
theorem map_unipotentOfCoordinates₂ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : RelativeUnipotentIndex N I I' → R) :
    GeneralLinearGroup.map f (unipotentOfCoordinates I I' u) = unipotentOfCoordinates I I' (f ∘ u) := by
  refine Units.ext ?_
  ext a b
  show f ((1 + sV I I' u) a b) = (1 + sV I I' (f ∘ u)) a b
  rw [Matrix.add_apply, Matrix.add_apply, map_add]
  congr 1
  · by_cases e : a = b
    · subst e; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e, map_zero]
  · by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
    · simp [sV, q.1, q.2]
    · simp only [sV, of_apply, dif_neg q, map_zero]
theorem Ps_C (w : CP E) (z : AdelicRowVector E (RelativeUnipotentIndex N I I')) : (AdelicUnipotentPoint I I' z : AdelicGeneralLinear E N).1.2 w = unipotentOfCoordinates I I' fun i => (z i).1.2 w :=
  map_unipotentOfCoordinates₂ (eC w) z
theorem Ps_F (z : AdelicRowVector E (RelativeUnipotentIndex N I I')) : (AdelicUnipotentPoint I I' z : AdelicGeneralLinear E N).2 = unipotentOfCoordinates I I' (fin z) :=
  map_unipotentOfCoordinates₂ (RingHom.snd (ArchimedeanCompletionProduct E) (FiniteAdeles₄ E)) z
theorem testFunction_unipotent_eq_tensor (t : ProductTestFunction₄ E N) (y : AdelicGeneralLinear E N) (z : AdelicRowVector E (RelativeUnipotentIndex N I I')) :
    t.fn (y * AdelicUnipotentPoint I I' z) = pureTensor₃ (aP fun w x => t.fi w (y.1.2 w * unipotentOfCoordinates I I' x)) (fun x => t.ff (y.2 * unipotentOfCoordinates I I' x)) z := by
  simp only [ProductTestFunction₄.fn, pureTensor₃, aP]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    show t.fi w (y.1.2 w * (AdelicUnipotentPoint I I' z : AdelicGeneralLinear E N).1.2 w) = _
    rw [Ps_C]; rfl
  · show t.ff (y.2 * (AdelicUnipotentPoint I I' z : AdelicGeneralLinear E N).2) = _
    rw [Ps_F]
theorem lam_bd {Nr d₁ fr Lg g x u : ℝ} (hN : 1 ≤ Nr) (hd : 1 ≤ d₁) (x0 : 0 ≤ x) (hu : u = g / (8 * Nr * d₁))
    {d : ℝ} (d0 : 0 ≤ d) (dd : d ≤ d₁) (h : g / Nr - Lg ≤ 2 * d * Real.log (Nr * (1 + x)))
    (hL : Lg ≤ g / (2 * Nr)) (h2 : Real.log (2 * Nr) ≤ u) : Real.exp u ≤ x := by
  have l0 : 0 ≤ Real.log (Nr * (1 + x)) := Real.log_nonneg (by nlinarith)
  have b1 : g / (2 * Nr) ≤ 2 * d₁ * Real.log (Nr * (1 + x)) := by
    have e : g / Nr = g / (2 * Nr) + g / (2 * Nr) := by field_simp; ring
    have : 2 * d * Real.log (Nr * (1 + x)) ≤ 2 * d₁ * Real.log (Nr * (1 + x)) := by gcongr
    linarith
  have b2 : 2 * u ≤ Real.log (Nr * (1 + x)) := by
    have e : 2 * u * (2 * d₁) = g / (2 * Nr) := by rw [hu]; field_simp; ring
    have p : 0 < 2 * d₁ := by linarith
    refine le_of_mul_le_mul_left ?_ p
    rw [mul_comm (2 * d₁) (2 * u), e]; exact b1
  have p1 : 0 < Nr * (1 + x) := by nlinarith
  have b3 : Real.exp (2 * u) ≤ Nr * (1 + x) := (Real.le_log_iff_exp_le p1).1 b2
  have b4 : 2 * Nr ≤ Real.exp u := (Real.log_le_iff_le_exp (by linarith)).1 h2
  have e2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have pu := Real.exp_pos u
  have b5 : 2 * Nr * Real.exp u ≤ Nr * (1 + x) := by
    rw [e2] at b3; nlinarith
  have b6 : 2 * Real.exp u ≤ 1 + x := by
    have : Nr * (2 * Real.exp u) ≤ Nr * (1 + x) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  linarith
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ jG_tG_eq_self φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FrequencyHeightBound
variable {N : ℕ} {E : Type} [Field E] [NumberField E]
theorem max_zero_log_le_log {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) : max 0 (Real.log x) ≤ Real.log y := by
  refine max_le (Real.log_nonneg hy) ?_
  rcases hx.eq_or_lt with e | e
  · rw [← e, Real.log_zero]; exact Real.log_nonneg hy
  · exact Real.log_le_log e hxy
theorem sum_fin_log [IsEmpty (AutomorphicRepresentationsGL.RP E)] {D : ℕ} (hD : 0 < D) :
    ∑ᶠ v : Pl E, -Real.log ‖toV v (D : E)‖ = finrank ℚ E * Real.log D := by
  have hd : (D : E) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have h := MinorNorms.prodF (D : E) hd
  have hr := InfinitePlace.card_add_two_mul_card_eq_rank E
  have e1 : InfinitePlace.nrRealPlaces E = 0 := by
    have : IsEmpty {w : InfinitePlace E // w.IsReal} := inferInstanceAs (IsEmpty (AutomorphicRepresentationsGL.RP E))
    simp only [InfinitePlace.nrRealPlaces, Fintype.card_eq_nat_card]
    exact Nat.card_of_isEmpty
  have e2 : InfinitePlace.nrComplexPlaces E = Fintype.card (AutomorphicRepresentationsGL.CP E) := by
    simp only [InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card]
  rw [e1, zero_add, e2] at hr
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
  simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  simp only [map_natCast]
  rw [finsum_neg_distrib, ← hr]
  push_cast
  linarith
theorem lip_bd [IsEmpty (AutomorphicRepresentationsGL.RP E)] (hN : 1 ≤ N) {z : AdelicGeneralLinear E N} {Z : Matrix (Fin N) (Fin N) (AdeleRingProduct E)} (hZ : adelicMatrixHom₂ z⁻¹ = 1 + Z)
    {c : ℝ} (hc : 0 ≤ c) {D : ℕ} (hD : 0 < D) (h1 : ∀ a b w, ‖(Z a b).1.2 w‖ ≤ c)
    (h2 : ∀ a b, (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (Z a b).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) :
    lip z ≤ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) * Real.log (N * (1 + c)) + finrank ℚ E * Real.log D := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (D : E) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hy : (1 : ℝ) ≤ N * (1 + c) := by nlinarith
  have hC : ∀ (w : AutomorphicRepresentationsGL.CP E) a b, ‖((z.1.2 w)⁻¹).val a b‖ ≤ 1 + c := fun w a b => by
    have e : ((z.1.2 w)⁻¹).val a b = (adelicMatrixHom₂ z⁻¹ a b).1.2 w := rfl
    have e3 : ‖((1 : Matrix (Fin N) (Fin N) (AdeleRingProduct E)) a b).1.2 w‖ ≤ 1 := by
      by_cases q : a = b
      · subst q; rw [Matrix.one_apply_eq]; simp
      · rw [Matrix.one_apply_ne q]; simp
    rw [e, hZ, Matrix.add_apply]
    exact (norm_add_le (((1 : Matrix (Fin N) (Fin N) (AdeleRingProduct E)) a b).1.2 w) ((Z a b).1.2 w)).trans (add_le_add e3 (h1 a b w))
  have hF : ∀ (v : Pl E) a b, ‖toV v (D : E)‖ * ‖AutomorphicRepresentationsGL.ev v ((z.2⁻¹).val a b)‖ ≤ 1 := fun v a b => by
    have e : (z.2⁻¹).val a b = (adelicMatrixHom₂ z⁻¹ a b).2 := rfl
    have m : (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (adelicMatrixHom₂ z⁻¹ a b).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
      rw [hZ, Matrix.add_apply]
      show (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (((1 : Matrix (Fin N) (Fin N) (AdeleRingProduct E)) a b).2 + (Z a b).2) ∈ _
      rw [mul_add]
      refine add_mem ?_ (h2 a b)
      by_cases q : a = b
      · subst q; rw [Matrix.one_apply_eq]
        show (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * 1 ∈ _
        rw [mul_one]; exact natCast_mem _ D
      · rw [Matrix.one_apply_ne q]
        show (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * 0 ∈ _
        rw [mul_zero]; exact zero_mem _
    have := m v
    rw [map_mul, norm_mul, map_natCast] at this
    rw [map_natCast, e]; exact this
  have hT : ∀ v : Pl E, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val)) ≤ -Real.log ‖toV v (D : E)‖ := fun v => by
    have hp : 0 < ‖toV v (D : E)‖ := norm_pos_iff.2 ((map_ne_zero _).2 hd)
    have hp1 : ‖toV v (D : E)‖ ≤ 1 := by
      have := natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) D v
      rw [map_natCast] at this
      rw [map_natCast]; exact this
    have hm : mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val ≤ ‖toV v (D : E)‖⁻¹ := MatrixEntryBounds₄.maxEntryNorm_le₃ (inv_nonneg.2 hp.le) fun a b => by
      rw [← map_inv]
      show ‖AutomorphicRepresentationsGL.ev v ((z.2⁻¹).val a b)‖ ≤ _
      exact ((le_div_iff₀ hp).2 (by rw [mul_comm]; exact hF v a b)).trans_eq (one_div _)
    rw [← Real.log_inv]
    exact max_zero_log_le_log (MinorNorms.maxEntryNorm_nonneg₂ _) hm ((one_le_inv₀ hp).2 hp1)
  have hs : (Function.support fun v : Pl E => -Real.log ‖toV v (D : E)‖).Finite :=
    (MinorNorms.finite_support_log_norm_toV _ hd).subset fun v hv h => hv (by
      have h' : Real.log ‖toV v (D : E)‖ = 0 := h
      show -Real.log ‖toV v (D : E)‖ = 0
      rw [h', neg_zero])
  have hf := MinorNorms.fs_le (MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv z.2) hs (h := fun _ => 0) (by simp) 0 (fun v => by simpa using hT v)
  unfold lip
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  refine add_le_add ?_ (by rw [← sum_fin_log hD]; simpa using hf)
  calc ∑ w : AutomorphicRepresentationsGL.CP E, 2 * max 0 (Real.log (N * mxE ((z.1.2 w)⁻¹).val)) ≤ ∑ w : AutomorphicRepresentationsGL.CP E, 2 * Real.log (N * (1 + c)) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (max_zero_log_le_log (mul_nonneg (by positivity) (MinorNorms.maxEntryNorm_nonneg₂ _))
          (mul_le_mul_of_nonneg_left (MatrixEntryBounds₄.maxEntryNorm_le₃ (by positivity) (hC w)) (by positivity)) hy) zero_le_two
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end FrequencyHeightBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
section mat
variable {N j : ℕ} {R : Type} [CommRing R] {I : Finset ℕ}
theorem bk_ne_of_lt_of_not_lt (hj : j ∈ I) {a b : Fin N} (ha : (a : ℕ) < j) (hb : ¬ (b : ℕ) < j) : bk I a ≠ bk I b := by
  have hlt : bk I a < bk I b := by
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
    · have := h (Finset.mem_filter.2 ⟨hj, by omega⟩ : j ∈ I.filter (· ≤ (b : ℕ)))
      have := (Finset.mem_filter.1 this).2
      omega
  exact hlt.ne
theorem blk_lo (hj : j ∈ I) {x : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I x) {a b : Fin N} (ha : (a : ℕ) < j)
    (hb : ¬ (b : ℕ) < j) : x a b = 0 := hx a b (bk_ne_of_lt_of_not_lt hj ha hb)
theorem blk_hi (hj : j ∈ I) {x : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I x) {a b : Fin N} (ha : ¬ (a : ℕ) < j)
    (hb : (b : ℕ) < j) : x a b = 0 := hx a b (bk_ne_of_lt_of_not_lt hj hb ha).symm
theorem blk_hi' (hj : j ∈ I) {x : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I x) {a : Fin N} {b : Fin N} (ha : ¬ (a : ℕ) < j)
    (hb : (b : ℕ) < j) : x a b = 0 := blk_hi hj hx ha hb
theorem cut_row (hj : j ∈ I) {x : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I x) {a : Fin N} (ha : (a : ℕ) < j) (b : Fin N) :
    leadingBlockCut j x a b = x a b := by
  by_cases hb : (b : ℕ) < j
  · simp [leadingBlockCut, ha, hb]
  · have : a ≠ b := fun e => hb (e ▸ ha)
    simp [leadingBlockCut, hb, this, blk_lo hj hx ha hb]
theorem cut_out (x : Matrix (Fin N) (Fin N) R) {a : Fin N} (ha : ¬ (a : ℕ) < j) (b : Fin N) :
    leadingBlockCut j x a b = (1 : Matrix (Fin N) (Fin N) R) a b := by
  simp [leadingBlockCut, ha, Matrix.one_apply]
theorem cut_one : leadingBlockCut j (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  ext a b
  by_cases h : (a : ℕ) < j ∧ (b : ℕ) < j <;> simp [leadingBlockCut, Matrix.one_apply]
theorem cut_mul (hj : j ∈ I) {g h : Matrix (Fin N) (Fin N) R} (hg : isBlockDiagonalFor I g) (hh : isBlockDiagonalFor I h) :
    leadingBlockCut j (g * h) = leadingBlockCut j g * leadingBlockCut j h := by
  ext a b
  by_cases ha : (a : ℕ) < j
  · rw [cut_row hj (FundamentalDomainFolding.blockDiagonal_mul₄ hg hh) ha, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cut_row hj hg ha]
    by_cases hc : (c : ℕ) < j
    · rw [cut_row hj hh hc]
    · rw [blk_lo hj hg ha hc, zero_mul, zero_mul]
  · rw [cut_out _ ha, mul_apply]
    simp only [cut_out g ha, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [cut_out h ha, Matrix.one_apply]
theorem cut_map {S : Type} [CommRing S] (φ : R →+* S) (x : Matrix (Fin N) (Fin N) R) :
    (leadingBlockCut j x).map φ = leadingBlockCut j (x.map φ) := by
  ext a b
  simp only [leadingBlockCut, map_apply, of_apply]
  split_ifs <;> simp
def leadingBlockCutGL (hj : j ∈ I) (g : GL (Fin N) R) (hg : isBlockDiagonalFor I g.val) : GL (Fin N) R where
  val := leadingBlockCut j g.val
  inv := leadingBlockCut j (g⁻¹).val
  val_inv := by rw [← cut_mul hj hg (FundamentalDomainFolding.blockDiagonal_inv₂ hg), Units.mul_inv, cut_one]
  inv_val := by rw [← cut_mul hj (FundamentalDomainFolding.blockDiagonal_inv₂ hg) hg, Units.inv_mul, cut_one]
end mat
section std
variable {N j : ℕ} {I : Finset ℕ}
def stM (R : Type) [Zero R] [One R] (hN : j ≤ N) : Matrix (Fin N) (Fin j) R :=
  of fun a c => if a = Fin.castLE hN c then 1 else 0
theorem stM_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (hN : j ≤ N) : (stM R hN).map φ = stM S hN := by
  ext a c
  by_cases q : a = Fin.castLE hN c <;> simp [stM, q]
theorem mul_stM {R : Type} [CommRing R] (hj : j ∈ I) (hN : j ≤ N) {h : Matrix (Fin N) (Fin N) R} (hh : isBlockDiagonalFor I h) :
    h * stM R hN = stM R hN * h.submatrix (Fin.castLE hN) (Fin.castLE hN) := by
  ext a c
  have l : (h * stM R hN) a c = h a (Fin.castLE hN c) := by simp [mul_apply, stM]
  rw [l, mul_apply]
  by_cases ha : (a : ℕ) < j
  · rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin j)]
    · have : a = Fin.castLE hN ⟨a, ha⟩ := Fin.ext rfl
      simp [stM, ← this]
    · intro d _ hd
      have : a ≠ Fin.castLE hN d := fun e => hd (Fin.ext (show (d : ℕ) = (a : ℕ) by rw [e]; rfl))
      simp [stM, this]
    · simp
  · rw [blk_hi' hj hh ha c.2]
    refine (Finset.sum_eq_zero fun d _ => ?_).symm
    have : a ≠ Fin.castLE hN d := fun e => ha (by rw [e]; exact d.2)
    simp [stM, this]
theorem det_cut {R : Type} [CommRing R] (hN : j ≤ N) (x : Matrix (Fin N) (Fin N) R) :
    (leadingBlockCut j x).det = (x.submatrix (Fin.castLE hN) (Fin.castLE hN)).det := by
  have hz : ∀ a : Fin N, ¬ (a : ℕ) < j → ∀ b : Fin N, (b : ℕ) < j → leadingBlockCut j x a b = 0 := fun a ha b hb => by
    have : a ≠ b := fun e => ha (e ▸ hb)
    rw [cut_out x ha, Matrix.one_apply, if_neg this]
  rw [Matrix.twoBlockTriangular_det (leadingBlockCut j x) (fun a => (a : ℕ) < j) hz]
  have h2 : toSquareBlockProp (leadingBlockCut j x) (fun a => ¬ (a : ℕ) < j) = 1 := by
    ext a b
    show leadingBlockCut j x a.1 b.1 = _
    rw [cut_out x a.2, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  rw [h2, det_one, mul_one]
  let e' : Fin j ≃ {a : Fin N // (a : ℕ) < j} :=
    { toFun := fun c => ⟨Fin.castLE hN c, c.2⟩, invFun := fun a => ⟨a.1, a.2⟩, left_inv := fun c => rfl, right_inv := fun a => rfl }
  rw [← det_submatrix_equiv_self e' (toSquareBlockProp (leadingBlockCut j x) fun a => (a : ℕ) < j)]
  congr 1
  ext c d
  simp [toSquareBlockProp, leadingBlockCut, e']
theorem grm_stM_eq_one {𝕜 : Type} [RCLike 𝕜] (hN : j ≤ N) : MinorNorms.auxiliaryConstruction₅ (stM 𝕜 hN) = 1 := by
  have := MinorNorms.gram_eq (stM 𝕜 hN)
  have e : (stM 𝕜 hN)ᴴ * stM 𝕜 hN = 1 := by
    ext c d
    rw [mul_apply]
    simp only [conjTranspose_apply, stM, of_apply]
    rw [Finset.sum_eq_single (Fin.castLE hN d)]
    · by_cases q : c = d
      · subst q
        simp
      · have q' : Fin.castLE hN d ≠ Fin.castLE hN c := fun e => q (Fin.castLE_injective hN e).symm
        simp [q', Matrix.one_apply_ne q]
    · intro b _ hb
      simp [hb]
    · simp
  rw [e, det_one] at this
  exact_mod_cast this.symm
theorem minorNorm_standardMatrix_eq_one {F : Type} [NormedField F] [IsUltrametricDist F] (hN : j ≤ N) : MinorNorms.muF (stM F hN) = 1 := by
  refine le_antisymm (MinorNorms.maxMinorNorm_le _ _ zero_le_one fun s => ?_) ?_
  · by_cases hs : ∀ a, (s a : ℕ) < j
    · have e : (stM F hN).submatrix s id = (1 : Matrix (Fin j) (Fin j) F).submatrix (fun a => ⟨s a, hs a⟩) id := by
        ext a c
        simp [stM, Matrix.one_apply, Fin.ext_iff]
      rw [e]
      have := MinorNorms.norm_minor_le_maxMinorNorm (1 : Matrix (Fin j) (Fin j) F) (fun a => ⟨s a, hs a⟩)
      rwa [MinorNorms.maxMinorNorm_one] at this
    · simp only [not_forall, not_lt] at hs
      obtain ⟨a, ha⟩ := hs
      rw [det_eq_zero_of_row_eq_zero a fun c => ?_]
      · simp
      · have : s a ≠ Fin.castLE hN c := fun e => by
          have := c.2
          rw [e] at ha
          exact absurd ha (by simp)
        simp [stM, this]
  · have := MinorNorms.norm_minor_le_maxMinorNorm (stM F hN) (Fin.castLE hN)
    have e : (stM F hN).submatrix (Fin.castLE hN) id = 1 := by
      ext a c
      simp [stM, Matrix.one_apply, Fin.ext_iff]
    rwa [e, det_one, norm_one] at this
theorem grm_mul_stM_eq_grm_cutM {𝕜 : Type} [RCLike 𝕜] (hj : j ∈ I) (hN : j ≤ N) {h : Matrix (Fin N) (Fin N) 𝕜} (hh : isBlockDiagonalFor I h) :
    MinorNorms.auxiliaryConstruction₅ (h * stM 𝕜 hN) = MinorNorms.auxiliaryConstruction₅ (leadingBlockCut j h) := by
  rw [mul_stM hj hN hh, MinorNorms.gramDet_mul_right, grm_stM_eq_one, MinorNorms.gramDet_eq_norm_det_sq, det_cut hN, mul_one]
theorem minorNorm_mul_standardMatrix_eq_leadingBlockCut {F : Type} [NormedField F] [IsUltrametricDist F] (hj : j ∈ I) (hN : j ≤ N) {h : Matrix (Fin N) (Fin N) F}
    (hh : isBlockDiagonalFor I h) : MinorNorms.muF (h * stM F hN) = MinorNorms.muF (leadingBlockCut j h) := by
  rw [mul_stM hj hN hh, MinorNorms.maxMinorNorm_mul_right, minorNorm_standardMatrix_eq_one, MinorNorms.maxMinorNorm_eq_norm_det, det_cut hN, mul_one]
end std
section glob
variable {E : Type} [Field E] [NumberField E] {N j : ℕ} {I : Finset ℕ}
def adelicLeadingBlockCut (hj : j ∈ I) (x : AdelicGeneralLinear E N) (h : HoldsAtAllPlaces (fun x => isBlockDiagonalFor I x) x) : AdelicGeneralLinear E N :=
  ((fun w => leadingBlockCutGL hj (x.1.1 w) (h.1 w), fun w => leadingBlockCutGL hj (x.1.2 w) (h.2.1 w)), leadingBlockCutGL hj x.2 h.2.2)
theorem degree_standardMatrix_eq_adelicLeadingBlockCut (hj : j ∈ I) (hN : j ≤ N) (x : AdelicGeneralLinear E N) (h : HoldsAtAllPlaces (fun x => isBlockDiagonalFor I x) x) :
    degB x (stM E hN) = degB (adelicLeadingBlockCut hj x h) (1 : Matrix (Fin N) (Fin N) E) := by
  have hm : ∀ {F : Type} [CommRing F] (φ : E →+* F), (1 : Matrix (Fin N) (Fin N) E).map φ = 1 :=
    fun φ => Matrix.map_one _ (map_zero φ) (map_one φ)
  have e1 : ∀ w, nuR w (x.1.1 w) (stM E hN) = nuR w ((adelicLeadingBlockCut hj x h).1.1 w) 1 := fun w => by
    rw [MinorNorms.nuR_eq_gramDet, MinorNorms.nuR_eq_gramDet, stM_map, hm, Matrix.mul_one, grm_mul_stM_eq_grm_cutM hj hN (FundamentalDomainFolding.blockDiagonal_inv₂ (h.1 w))]
    rfl
  have e2 : ∀ w, nuC w (x.1.2 w) (stM E hN) = nuC w ((adelicLeadingBlockCut hj x h).1.2 w) 1 := fun w => by
    rw [MinorNorms.nuC_eq_gramDet, MinorNorms.nuC_eq_gramDet, stM_map, hm, Matrix.mul_one, grm_mul_stM_eq_grm_cutM hj hN (FundamentalDomainFolding.blockDiagonal_inv₂ (h.2.1 w))]
    rfl
  have e3 : ∀ v, nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) (stM E hN) =
      nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (adelicLeadingBlockCut hj x h).2) 1 := fun v => by
    have hb : isBlockDiagonalFor I (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2).val := fun a b e => by
      show AutomorphicRepresentationsGL.ev v (x.2.val a b) = 0
      rw [h.2.2 a b e, map_zero]
    have hc : ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (adelicLeadingBlockCut hj x h).2)⁻¹).val =
        leadingBlockCut j ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2)⁻¹).val := cut_map (AutomorphicRepresentationsGL.ev v) (x.2⁻¹).val
    rw [MinorNorms.nuF_eq_maxMinorNorm, MinorNorms.nuF_eq_maxMinorNorm, stM_map, hm, Matrix.mul_one, minorNorm_mul_standardMatrix_eq_leadingBlockCut hj hN (FundamentalDomainFolding.blockDiagonal_inv₂ hb), hc]
  unfold degB
  simp only [e1, e2, e3]
theorem deg_std (hN : j ≤ N) (x : AdelicGeneralLinear E N) : deg x (standardFlagSubspace E N j) = degB x (stM E hN) := by
  have hb : LinearIndependent E (fun c : Fin j => (Pi.single (Fin.castLE hN c) (1 : E) : Fin N → E)) :=
    (Pi.linearIndependent_single_one (Fin N) E).comp _ (Fin.castLE_injective hN)
  have hs : Submodule.span E (Set.range fun c : Fin j => (Pi.single (Fin.castLE hN c) (1 : E) : Fin N → E)) = standardFlagSubspace E N j := by
    unfold standardFlagSubspace
    congr 1
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Fin.castLE hN c, c.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  rw [← MinorNorms.basisDegree_columnMatrix_eq_deg x _ j _ hb hs]
  congr 1
  ext a c
  simp [columnMatrix₄, stM, Pi.single_apply]
theorem vI_detA_cutA_eq_det_cutM (hj : j ∈ I) (x : AdelicGeneralLinear E N) (h : HoldsAtAllPlaces (fun x => isBlockDiagonalFor I x) x) :
    LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.adelicDet (adelicLeadingBlockCut hj x h)) = (leadingBlockCut j (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ x)).det := by
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_
  · show (leadingBlockCut j (x.1.1 w).val).det = LocalHarmonicAnalysis.FlathNumberField.eR w (leadingBlockCut j (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ x)).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, cut_map]
    rfl
  · show (leadingBlockCut j (x.1.2 w).val).det = LocalHarmonicAnalysis.FlathNumberField.eC w (leadingBlockCut j (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ x)).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, cut_map]
    rfl
  · show (leadingBlockCut j x.2.val).det = (RingHom.snd _ _) (leadingBlockCut j (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ x)).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, cut_map]
    rfl
end glob
theorem standardSubspaceDegree_holds : StandardSubspaceDegree := by
  intro E _ _ N I hI x hx j hj
  have hN := hI j hj
  have h := FundamentalDomainFolding.mem_adelicLevi.1 hx
  exact ⟨AutomorphicRepresentationsGL.adelicDet (adelicLeadingBlockCut hj x h), vI_detA_cutA_eq_det_cutM hj x h, by rw [deg_std hN, degree_standardMatrix_eq_adelicLeadingBlockCut hj hN x h, MinorNorms.basisDegree_one_eq_log_ideleNorm_det]⟩
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ eC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm
theorem arith {adi Cp Cd B R S g Cm Cx Cf κ₀ : ℝ} {e r : ℕ} (Cp0 : 0 ≤ Cp) (Cd0 : 0 ≤ Cd) (B0 : 0 ≤ B)
    (hCm : 0 ≤ Cm) (hCx : 0 ≤ Cx) (hCf : 0 ≤ Cf) (S0 : 0 ≤ S) (R0 : 0 ≤ R) (ad0 : 0 ≤ adi)
    (had : adi ≤ Real.exp (Cm * (S + R))) (hg : Cx * R ≤ κ₀ * g / 2) :
    adi * Cp * (Cd * Real.exp (Cx * R) ^ e * Real.exp (Cx * R) ^ r * B ^ d) * (Real.exp (κ₀ * g))⁻¹ ^ r * (B * Real.exp (Cf * R)) ≤
      Cp * Cd * Real.exp ((Cm + e * Cx + Cf) * (S + R)) * B ^ (d + 1) * Real.exp (-(r : ℝ) * (κ₀ / 2) * g) := by
  have e1 : Real.exp (Cx * R) ^ e = Real.exp (e * (Cx * R)) := (Real.exp_nat_mul _ _).symm
  have e2 : Real.exp (Cx * R) ^ r = Real.exp (r * (Cx * R)) := (Real.exp_nat_mul _ _).symm
  have e3 : (Real.exp (κ₀ * g))⁻¹ ^ r = Real.exp (r * -(κ₀ * g)) := by rw [← Real.exp_neg, Real.exp_nat_mul]
  rw [e1, e2, e3]
  have key : adi * Real.exp (e * (Cx * R)) * Real.exp (r * (Cx * R)) * Real.exp (r * -(κ₀ * g)) * Real.exp (Cf * R) ≤
      Real.exp ((Cm + e * Cx + Cf) * (S + R)) * Real.exp (-(r : ℝ) * (κ₀ / 2) * g) := by
    have s1 : adi * Real.exp (e * (Cx * R)) * Real.exp (r * (Cx * R)) * Real.exp (r * -(κ₀ * g)) * Real.exp (Cf * R) ≤
        Real.exp (Cm * (S + R)) * Real.exp (e * (Cx * R)) * Real.exp (r * (Cx * R)) * Real.exp (r * -(κ₀ * g)) * Real.exp (Cf * R) := by gcongr
    refine s1.trans ?_
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.2
    have p1 : 0 ≤ (e : ℝ) * Cx * S := by positivity
    have p2 : 0 ≤ Cf * S := by positivity
    have p3 : (r : ℝ) * (Cx * R) ≤ r * (κ₀ * g / 2) := by gcongr
    nlinarith
  calc _ = Cp * Cd * B ^ (d + 1) * (adi * Real.exp (e * (Cx * R)) * Real.exp (r * (Cx * R)) * Real.exp (r * -(κ₀ * g)) * Real.exp (Cf * R)) := by ring
    _ ≤ Cp * Cd * B ^ (d + 1) * (Real.exp ((Cm + e * Cx + Cf) * (S + R)) * Real.exp (-(r : ℝ) * (κ₀ / 2) * g)) := by gcongr
    _ = _ := by ring
theorem sym_step {N : ℕ} {I I' : Finset ℕ} {i : ℕ} (st : Step N I I' i) : IsThetaStableBreakSet N I' := by
  have hi := st.i1
  have hi2 := st.i2
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [st.eq] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | rfl | rfl
    · exact st.sym.1 _ h
    · omega
    · omega
  · rw [st.eq] at hx ⊢
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | rfl | rfl
    · exact Or.inl (st.sym.2 _ h)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by omega))
set_option maxHeartbeats 1000000 in
theorem poisson_estimate_of_levelData (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
    (I I' : Finset ℕ) (i : ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (hF : ProductFourierDecay E (RelativeUnipotentIndex N I I')) (hX : ComplexLocalFunctionBound N I I') (hFn : FiniteFunctionLevelPieces E N I I') (hH : FrequencyLargeAtComplexPlace N I I' i) (hA : UnipotentHaarIdentification N I I' i) (hR : RationalUnipotentCoordinates N I I')
    (hId : KernelArgumentIdentity N I I' i) (hM : MOD N I I' i) (unipotentUnimodularModulus_holds : UnipotentUnimodularModulus) (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (st : Step N I I' i)
    (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (ν : Measure (AdelicRelativeUnipotent E N I I')) (hν : ν.IsHaarMeasure) :
    ∃ (c₁ : ℝ) (κ C T1 : ℝ) (r₀ : ℕ), 0 < c₁ ∧ 0 < κ ∧ ∀ r ≥ r₀, ∃ Cr : ℝ,
    ∀ (R B g S : ℝ) (t : ProductTestFunction₄ E N) (n : AdelicGeneralLinear E N) (m : AdelicGeneralLinear E N) (δ : GL (Fin N) E) (k : ℤ), 1 ≤ R → 1 ≤ B → T1 * R ≤ g →
    LeviLevelData I I' J R r B Set.univ t → n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I → m ∈ AdelicLevi₂ E (N := N) I' → δ ∈ RationalLevi E (N := N) I' →
    standardFlagPolygonIndicator h2 I' m = 1 → g ≤ (adelicDegreeFunction h2 m).gap i → g ≤ (adelicDegreeFunction h2 m).gap (N - i) → (∀ j, j ≤ N → pol h2 m j ≤ S) →
    ‖(∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (δ * η.1) * sc2 E k * (n * m))) -
      c₁ * ∫ u : AdelicRelativeUnipotent E N I I', t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * u.1 * sc2 E k * (n * m)) ∂ν‖ ≤
      Cr * Real.exp (C * (S + R)) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-(r : ℝ) * κ * g) := by
  have hI : I ⊆ I' := by rw [st.eq]; exact Finset.subset_union_left
  have symI' := sym_step st
  have rp : IsEmpty (RP E) :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨r₀, D₀, hD₀, PLr⟩ := pl (K := E) (ι := RelativeUnipotentIndex N I I')
  obtain ⟨e, Obj11⟩ := hF rp
  obtain ⟨Cx, hCx⟩ := hX hI
  obtain ⟨Cf, hCf⟩ := hFn hI J hJ
  obtain ⟨c, c0, hc⟩ := hA E st ν hν
  obtain ⟨Cm, hCm⟩ := hM unipotentUnimodularModulus_holds E st
  have Nn : 1 ≤ N := by have := st.i1; have := st.i2; omega
  set Nr : ℝ := (N : ℝ) with hNr
  have N1 : 1 ≤ Nr := Nat.one_le_cast.2 Nn
  set d₁ : ℝ := (Fintype.card (CP E) : ℝ) + 1 with hd₁
  have d1 : 1 ≤ d₁ := by have : (0 : ℝ) ≤ Fintype.card (CP E) := by positivity
                         linarith
  set fr : ℝ := (finrank ℚ E : ℝ) with hfr
  have fr0 : 0 ≤ fr := by positivity
  set Cx' : ℝ := max Cx 0 with hCx'
  set Cf' : ℝ := max Cf 0 with hCf'
  set Cm' : ℝ := max Cm 0 with hCm'
  have x0 : 0 ≤ Cx' := le_max_right _ _
  have f0 : 0 ≤ Cf' := le_max_right _ _
  have m0 : 0 ≤ Cm' := le_max_right _ _
  set κ₀ : ℝ := 1 / (8 * Nr * d₁) with hκ₀
  have κ0 : 0 < κ₀ := by positivity
  set LD : ℝ := Real.log (D₀ : ℝ) with hLD
  have LD0 : 0 ≤ LD := Real.log_natCast_nonneg _
  have l2 : 0 ≤ Real.log (2 * Nr) := Real.log_nonneg (by linarith)
  set T1 : ℝ := 2 * Nr * (fr * (Cf' + LD)) + Real.log (2 * Nr) / κ₀ + 2 * Cx' / κ₀ + 1 with hT1
  have ta : 0 ≤ 2 * Nr * (fr * (Cf' + LD)) := by positivity
  have tb : 0 ≤ Real.log (2 * Nr) / κ₀ := by positivity
  have tc : 0 ≤ 2 * Cx' / κ₀ := by positivity
  refine ⟨c, κ₀ / 2, Cm' + e * Cx' + Cf', T1, r₀, c0, by positivity, fun r hr => ?_⟩
  obtain ⟨Cp, Cp0, hP⟩ := PLr r hr
  obtain ⟨Cd, Cd0, hD⟩ := Obj11 r
  refine ⟨Cp * Cd, fun R B g S t n m δ k R1 B1 gT lev hn hm hδ std g1 g2 hS => ?_⟩
  have B0 : 0 ≤ B := by linarith
  have R0 : 0 ≤ R := by linarith
  have S0 : 0 ≤ S := (Cl.pol_nonneg h2 m (Nat.zero_le N)).trans (hS 0 (Nat.zero_le _))
  have a1 : 2 * Nr * (fr * (Cf' + LD)) * R ≤ g := le_trans (by gcongr; linarith) gT
  have a2 : Real.log (2 * Nr) / κ₀ * R ≤ g := le_trans (by gcongr; linarith) gT
  have a3 : 2 * Cx' / κ₀ * R ≤ g := le_trans (by gcongr; linarith) gT
  have g0 : 0 ≤ g := le_trans (by positivity) a2
  set y₀ : AdelicGeneralLinear E N := (thJ m)⁻¹ * rationalToAdelicGL₄ E _ δ * sc2 E k * m with hy₀
  have hy : y₀ ∈ AdelicLevi₂ E (N := N) I' :=
    mul_mem (mul_mem (mul_mem (inv_mem (FundamentalDomainFolding.adelicInvolution_mem_adelicLevi symI' hm)) (FundamentalDomainFolding.rational_mem_adelicLevi hδ)) (FundamentalDomainFolding.twoPowScalar_mem k)) hm
  have hyI := FundamentalDomainFolding.mem_adelicLevi.1 hy
  obtain ⟨n₂, s, hn₂, hid⟩ := hId E st n m δ k hn hm hδ
  set g₀ : GA E (RelativeUnipotentIndex N I I') := gL I I' (m⁻¹ * n₂) (n * m) with hg₀
  set ρ : ℝ := Real.exp (Cx' * R) with hρ
  have ρ1 : 1 ≤ ρ := Real.one_le_exp (by positivity)
  have loc : ∀ w, Loc r ρ B ρ (fun x => t.fi w (y₀.1.2 w * unipotentOfCoordinates I I' x)) := fun w =>
    (hCx r R B (t.fi w) (y₀.1.2 w) R1 B0 (lev.sm w trivial) (lev.bd w trivial) (lev.sup w trivial) (hyI.2.1 w)).mono
      (Real.exp_pos _).le (Real.exp_le_exp.2 (by gcongr; exact le_max_left _ _)) B0 (Real.exp_le_exp.2 (by gcongr; exact le_max_left _ _))
  obtain ⟨⟨ac, as⟩, decay⟩ := hD (fun w x => t.fi w (y₀.1.2 w * unipotentOfCoordinates I I' x)) ρ B ρ ρ1 ρ1 B0 loc
  set a : ArchimedeanRowVector E (RelativeUnipotentIndex N I I') → ℂ := aP fun w x => t.fi w (y₀.1.2 w * unipotentOfCoordinates I I' x) with ha
  obtain ⟨nn, b, hsum, hb, hint⟩ := hCf R B t.ff y₀.2 R1 B0 (fun j hj hjb z hz => (lev.jinv j hj hjb z hz).2) lev.finite_compactSupport lev.finite_bound₂ lev.finite_support_condition hyI.2.2
  set u : ℝ := g / (8 * Nr * d₁) with hu
  have uk : u = κ₀ * g := by rw [hu, hκ₀]; ring
  set lam : ℝ := Real.exp u with hlam
  have u0 : 0 ≤ u := by rw [uk]; positivity
  have lam1 : 1 ≤ lam := Real.one_le_exp u0
  have lg : Real.log (2 * Nr) ≤ u := by
    have : Real.log (2 * Nr) / κ₀ ≤ g := le_trans (le_mul_of_one_le_right tb R1) a2
    rw [uk, ← div_le_iff₀' κ0]; exact this
  have height : ∀ D : ℕ, 0 < D → (D : ℝ) ≤ Real.exp (Cf * R) → ∀ ξ : RelativeUnipotentIndex N I I' → E, ξ ≠ 0 → Lev (D * D₀) (act (rv ξ) (iT g₀)) →
      lam ≤ ‖inf (act (rv ξ) (iT g₀))‖ := fun D hD0 hDle ξ hξ hl => by
    have hh := hH h1 h2 E st m n n₂ g (D * D₀) ξ (Nat.mul_pos hD0 hD₀) hn hn₂ hm std g1 g2 hξ hl
    have Dp : (0 : ℝ) < D := by exact_mod_cast hD0
    have D0p : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
    have lD : Real.log D ≤ Cf' * R := by
      have := (Real.log_le_iff_le_exp Dp).2 hDle
      exact this.trans (by gcongr; exact le_max_left _ _)
    have hlog : Real.log ((D * D₀ : ℕ) : ℝ) ≤ (Cf' + LD) * R := by
      rw [Nat.cast_mul, Real.log_mul Dp.ne' D0p.ne']
      have : LD ≤ LD * R := le_mul_of_one_le_right LD0 R1
      linarith
    refine lam_bd (fr := 0) (d := (Fintype.card (CP E) : ℝ)) N1 d1 (norm_nonneg _) hu (by positivity) (by linarith) hh ?_ lg
    have : fr * Real.log ((D * D₀ : ℕ) : ℝ) ≤ fr * ((Cf' + LD) * R) := by gcongr
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have adi : (ad g₀)⁻¹ ≤ Real.exp (Cm' * (S + R)) := by
    refine (hCm h2 m n n₂ S S0 hn hn₂ hm std hS).trans (Real.exp_le_exp.2 ?_)
    have : Cm * (S + 1) ≤ Cm' * (S + 1) := by gcongr; exact le_max_left _ _
    have : Cm' * (S + 1) ≤ Cm' * (S + R) := by gcongr
    linarith
  have ad0 : 0 ≤ (ad g₀)⁻¹ := (inv_pos.2 (ad_pos g₀)).le
  set b₀ : (RelativeUnipotentIndex N I I' → FiniteAdeles₄ E) → ℂ := fun x => t.ff (y₀.2 * unipotentOfCoordinates I I' x) with hb₀
  have hfn : ∀ x, t.fn (y₀ * AdelicUnipotentPoint I I' x) = pureTensor₃ a b₀ x := fun x => testFunction_unipotent_eq_tensor t y₀ x
  obtain ⟨eR, heR⟩ := hR E
  have eq1 : (∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (δ * η.1) * sc2 E k * (n * m))) =
      ∑' ξ, pureTensor₃ a b₀ (s + act (rv ξ) g₀) := by
    rw [← eR.tsum_eq]
    refine tsum_congr fun ξ => ?_
    rw [map_mul, heR, ← mul_assoc ((thJ (n * m))⁻¹), hid, hfn]
  have eq2 : (c : ℂ) * ∫ u : AdelicRelativeUnipotent E N I I', t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * u.1 * sc2 E k * (n * m)) ∂ν =
      ∫ x, pureTensor₃ a b₀ (s + act x g₀) ∂μV E (RelativeUnipotentIndex N I I') := by
    rw [hc fun u => t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * u * sc2 E k * (n * m))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show t.fn _ = _
    rw [hid, hfn]
  rw [eq1, eq2]
  have hten : ∀ z, pureTensor₃ a b₀ z = ∑ q, pureTensor₃ a (b q) z := fun z => by
    simp only [pureTensor₃, hb₀, hsum, Finset.mul_sum]
  have sm := fun q => tensor_summable_and_integrable (K := E) (ι := RelativeUnipotentIndex N I I') g₀ s ac as (hb q).1 |>.1
  have it := fun q => tensor_summable_and_integrable (K := E) (ι := RelativeUnipotentIndex N I I') g₀ s ac as (hb q).1 |>.2
  have dif : (∑' ξ, pureTensor₃ a b₀ (s + act (rv ξ) g₀)) - ∫ x, pureTensor₃ a b₀ (s + act x g₀) ∂μV E (RelativeUnipotentIndex N I I') =
      ∑ q, ((∑' ξ, pureTensor₃ a (b q) (s + act (rv ξ) g₀)) - ∫ x, pureTensor₃ a (b q) (s + act x g₀) ∂μV E (RelativeUnipotentIndex N I I')) := by
    simp only [hten]
    rw [Summable.tsum_finsetSum fun q _ => sm q, integral_finset_sum _ fun q _ => it q, Finset.sum_sub_distrib]
  rw [dif]
  set A : ℝ := Cd * ρ ^ e * ρ ^ r * B ^ Fintype.card (CP E) with hA'
  have A0 : 0 ≤ A := by positivity
  have piece : ∀ q, ‖(∑' ξ, pureTensor₃ a (b q) (s + act (rv ξ) g₀)) - ∫ x, pureTensor₃ a (b q) (s + act x g₀) ∂μV E (RelativeUnipotentIndex N I I')‖ ≤
      (ad g₀)⁻¹ * Cp * A * lam⁻¹ ^ r * ∫ y, ‖b q y‖ ∂μf E (RelativeUnipotentIndex N I I') := fun q => by
    obtain ⟨sb, D, D0, Dle, binv⟩ := hb q
    exact hP a (b q) g₀ s D lam A D0 (by linarith) A0 ac as sb binv (fun y hy => decay y (lam1.trans hy))
      (height D D0 Dle)
  have tot := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun q _ => piece q)
  rw [← Finset.mul_sum] at tot
  refine tot.trans ?_
  have ar := arith (adi := (ad g₀)⁻¹) (Cp := Cp) (Cd := Cd) (B := B) (R := R) (S := S) (g := g) (Cm := Cm') (Cx := Cx') (Cf := Cf') (κ₀ := κ₀)
    (e := e) (r := r) (d := Fintype.card (CP E)) Cp0 Cd0 B0 m0 x0 f0 S0 R0 ad0 adi (by
      have : 2 * Cx' / κ₀ * R = 2 * (Cx' * R) / κ₀ := by ring
      rw [this, div_le_iff₀ κ0] at a3
      linarith)
  refine le_trans ?_ ar
  rw [← hρ, ← uk]
  have hint' : ∑ q, ∫ y, ‖b q y‖ ∂μf E (RelativeUnipotentIndex N I I') ≤ B * Real.exp (Cf' * R) :=
    hint.trans (by gcongr; exact le_max_left _ _)
  gcongr
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
