import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK sA ColumnRadicalFundamentalDomain νV psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain PartialWhittakerCoefficient μV inf fin Lev ad adI lr iT)
section alg
abbrev MatrixRowColumnIndex (j : ℕ) : Type := (Fin j × Fin j) ⊕ (Fin j ⊕ Fin j)
abbrev X (A : Type) (j : ℕ) : Type := MatrixRowColumnIndex j → A
variable {A : Type} [CommRing A] {j : ℕ}
def mt (p : X A j) : Matrix (Fin j) (Fin j) A := of fun a b => p (.inl (a, b))
def rw (p : X A j) : Fin j → A := fun a => p (.inr (.inl a))
def cl (p : X A j) : Fin j → A := fun a => p (.inr (.inr a))
def mk (g : Matrix (Fin j) (Fin j) A) (v w : Fin j → A) : X A j := Sum.elim (fun ab => g ab.1 ab.2) (Sum.elim v w)
def act (x : GL (Fin j) A) (p : X A j) : X A j := mk ((x⁻¹).val * mt p * x.val) (rw p ᵥ* x.val) ((x⁻¹).val *ᵥ cl p)
def D1 (p : X A j) : A := (of fun i : Fin j => rw p ᵥ* mt p ^ i.val).det
def D2 (p : X A j) : A := (of fun i : Fin j => mt p ^ i.val *ᵥ cl p).det
def Reg (p : X A j) : Prop := IsUnit (D1 p) ∧ IsUnit (D2 p)
def d1 (p : X A j) : A := rw p ⬝ᵥ mt p *ᵥ cl p
def d2 (p : X A j) : A := rw p ⬝ᵥ cl p
def eL (A : Type) [CommRing A] (j : ℕ) : Fin j → A := fun a => if a.val + 1 = j then 1 else 0
def yd (a b : Aˣ) (p : X A j) : X A (j + 1) :=
  mk (of fun r s => Fin.lastCases (motive := fun _ => A)
      (Fin.lastCases (motive := fun _ => A) (a.val * (b⁻¹).val) (fun s => rw p s) s)
      (fun r => Fin.lastCases (motive := fun _ => A) (cl p r * (b⁻¹).val) (fun s => mt p r s + cl p r * rw p s * (a⁻¹).val) s) r)
    (eL A (j + 1)) fun r => b.val * eL A (j + 1) r
end alg
section glob
variable {K : Type} [Field K] [NumberField K] {j k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def jn (a : ArchimedeanRowVector K ι) (b : ι → FiniteAdeles₄ K) : AdelicRowVector K ι := fun i => (a i, b i)
def IsAdelicSchwartzBruhat (Φ : AdelicRowVector K ι → ℂ) : Prop := ∃ L : ℕ, 0 < L ∧ (∀ p, Φ p ≠ 0 → Lev L p) ∧
  (∀ a b (c : ι → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → Φ (jn a fun i => b i + L * c i) = Φ (jn a b)) ∧
  (∀ b, ContDiff ℝ ∞ fun a => Φ (jn a b)) ∧
  ∀ m N : ℕ, ∃ C, ∀ a b, ‖iteratedFDeriv ℝ m (fun a => Φ (jn a b)) a‖ ≤ C * (1 + ‖a‖) ^ (-(N : ℝ))
def cv (v : Pl K) (p : AdelicRowVector K ι) : ι → Fv K v := fun i => ev v (p i).2
def tn (S : Finset (Pl K)) (g : ∀ v : Pl K, (ι → Fv K v) → ℂ) (Φ : AdelicRowVector K ι → ℂ) (p : AdelicRowVector K ι) : ℂ := (∏ v ∈ S, g v (cv v p)) * Φ p
def unitBallIndicator (v : Pl K) (x : ι → Fv K v) : ℂ := if ‖x‖ ≤ 1 then 1 else 0
def Away (S : Finset (Pl K)) (Φ : AdelicRowVector K ι → ℂ) : Prop :=
  (∀ p q : AdelicRowVector K ι, inf p = inf q → (∀ v ∉ S, cv v p = cv v q) → Φ p = Φ q) ∧ IsAdelicSchwartzBruhat (tn S unitBallIndicator Φ)
structure UnitaryIdeleCharacterPair (K : Type) [Field K] [NumberField K] where
  χ₁ : IdeleGroup₃ K →* ℂˣ
  χ₂ : IdeleGroup₃ K →* ℂˣ
  c₁ : Continuous χ₁
  c₂ : Continuous χ₂
  u₁ : ∀ a, ‖(χ₁ a : ℂ)‖ = 1
  u₂ : ∀ a, ‖(χ₂ a : ℂ)‖ = 1
  rat : ∀ a, χ₁ (principalIdele₂ K a) * χ₂ (principalIdele₂ K a) = 1
  unr : ∀ v (x : (Fv K v)ˣ), ‖x.val‖ = 1 → χ₁ (localIdeleEmbedding₂ v x) = 1 ∧ χ₂ (localIdeleEmbedding₂ v x) = 1
def UnitaryIdeleCharacterPair.dual (C : UnitaryIdeleCharacterPair K) : UnitaryIdeleCharacterPair K where
  χ₁ := C.χ₂⁻¹
  χ₂ := C.χ₁⁻¹
  c₁ := C.c₂.inv
  c₂ := C.c₁.inv
  u₁ a := by simp [C.u₂ a]
  u₂ a := by simp [C.u₁ a]
  rat a := by simp only [MonoidHom.inv_apply]; rw [← mul_inv, mul_comm, C.rat, inv_one]
  unr v x h := by simp [C.unr v x h]
def rv1 (χ : IdeleGroup₃ K →* ℂˣ) (a : K) : ℂ := if h : a = 0 then 0 else χ (principalIdele₂ K (Units.mk0 a h))
def UnitaryIdeleCharacterPair.mu (C : UnitaryIdeleCharacterPair K) (x : G K j) : ℂ := C.χ₁ (adelicDet x) / C.χ₂ (adelicDet x)
def toA (p : X K j) : X (AdeleRingProduct K) j := fun i => φK K (p i)
def Psi (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) (Φ : X (AdeleRingProduct K) j → ℂ) (p : X K j) : ℂ :=
  rv1 C.χ₁ (D1 p) * rv1 C.χ₂ (D2 p) * ∫ x, Φ (act (jG x) (toA p)) * C.mu x ∂μ
def orb (K : Type) [Field K] (j : ℕ) : Setoid {p : X K j // Reg p} := ⟨fun p q => ∃ x, act x p.1 = q.1, by
  have o : ∀ p : X K j, act 1 p = p := fun p => by
    funext i; rcases i with ⟨a, b⟩ | a | a <;> simp [act, mk, mt, rw, cl]
  have m : ∀ x y (p : X K j), act y (act x p) = act (x * y) p := fun x y p => by
    have e1 : ∀ g v w, mt (mk g v w : X K j) = g := fun _ _ _ => rfl
    have e2 : ∀ g v w, rw (mk g v w : X K j) = v := fun _ _ _ => rfl
    have e3 : ∀ g v w, cl (mk g v w : X K j) = w := fun _ _ _ => rfl
    simp only [act, e1, e2, e3, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
  exact ⟨fun p => ⟨1, o _⟩, fun ⟨x, h⟩ => ⟨x⁻¹, by rw [← h, m, mul_inv_cancel, o]⟩,
    fun ⟨x, h⟩ ⟨y, h'⟩ => ⟨x * y, by rw [← m, h, h']⟩⟩⟩
abbrev Orb (K : Type) [Field K] (j : ℕ) := Quotient (orb K j)
def OrbitDeterminantSum (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) : ℂ :=
  ∑' o : Orb K j, θ (mt o.out.1).det * Psi C μ Φ o.out.1
def NN (φ : GL (Fin j) K → GL (Fin j) (AdeleRingProduct K) → ℂ) : ℂ := ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1,
  (∑' a : GL (Fin j) K, φ a (jG (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂.1.1))) * (conj (χK K (sA n₁.1)) * conj (χK K (sA n₂.1))) ∂νV j K 1 ∂νV j K 1
abbrev AuxiliarySpace₂ (K : Type) [Field K] (j : ℕ) := UnitaryConverseTheorem.Cp.RationalUnipotentQuotient K j
def SumTIntegrand (C : UnitaryIdeleCharacterPair K) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (z : G K j) (c : GL (Fin j) K) : ℂ :=
  C.mu z * rv1 C.χ₂ c.val.det * NN fun a g => θ (a.val.det / c.val.det) *
    Φ (act (jG z) (mk (g * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (RankinSelbergTheory.rv (eL K j ᵥ* c.val))))
def TT (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) (D : Set (G K j)) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) : ℂ :=
  ∫ z in D, ∑' q : AuxiliarySpace₂ K j, SumTIntegrand C θ Φ z q.out ∂μ
def RowColumnFourierTransform (c : K) (Φ : X (AdeleRingProduct K) j → ℂ) (p : X (AdeleRingProduct K) j) : ℂ := ∫ q : AdelicRowVector K (Fin j ⊕ Fin j),
  Φ (mk (mt p) (q ∘ .inl) (q ∘ .inr)) * χK K (φK K c * (rw p ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ cl p)) ∂μV K _
def thS (S' : Finset (Pl K)) (t : K) : ℂ := if t ≠ 0 ∧ ∀ v ∉ S', ‖algebraMap K (Fv K v) t‖ = 1 then 1 else 0
section loc
variable {v : Pl K}
def SplSep (g : Matrix (Fin j) (Fin j) (Fv K v)) : Prop := ∃ l : Fin j → Fv K v, Function.Injective l ∧
  g.charpoly = ∏ i, (Polynomial.X - Polynomial.C (l i))
def Ram (η : (Fv K v)ˣ →* ℂˣ) : Prop := Continuous η ∧ (∀ x, ‖(η x : ℂ)‖ = 1) ∧ ∃ x : (Fv K v)ˣ, ‖x.val‖ = 1 ∧ η x ≠ 1
def IsRegularSplitEquivariant (η : (Fv K v)ˣ →* ℂˣ) (g : X (Fv K v) j → ℂ) : Prop := SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g ∧ (∀ p, g p ≠ 0 → Reg p ∧ SplSep (mt p)) ∧
  ∀ p (t : GL (Fin j) (Fv K v)), t.val * mt p = mt p * t.val → (∀ z ∈ t.val.charpoly.roots, ‖z‖ = 1) → SplSep (mt p) →
    g (mk (mt p) (rw p ᵥ* t.val) (cl p)) = η (GeneralLinearGroup.det t) * g p ∧
    g (mk (mt p) (rw p) (t.val *ᵥ cl p)) = η (GeneralLinearGroup.det t) * g p
def localOrbitalIntegral (C : UnitaryIdeleCharacterPair K) [MeasurableSpace (GLv (Fin j) v)] (μ : Measure (GLv (Fin j) v)) (g : X (Fv K v) j → ℂ) (p : X (Fv K v) j) : ℂ :=
  ∫ x, g (act x p) * (C.χ₁ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) / C.χ₂ (localIdeleEmbedding₂ v (GeneralLinearGroup.det x)) : ℂ) ∂μ
end loc
def VoronoiFormula (C : UnitaryIdeleCharacterPair K) (S : Finset (Pl K)) (j : ℕ) : Prop := ∀ (μ : Measure (G K j)) (η : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ)
  (g : ∀ v : Pl K, X (Fv K v) j → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (θ : K → ℂ) (c : K), μ.IsHaarMeasure → (∀ v ∈ S, Ram (η v) ∧ IsRegularSplitEquivariant (η v) (g v)) →
  Away S Φ → (∀ t, ‖θ t‖ ≤ 1) → c ≠ 0 → OrbitDeterminantSum C μ θ (tn S g Φ) = OrbitDeterminantSum C μ θ (RowColumnFourierTransform c (tn S g Φ))
abbrev Y (H V : Type) : Type := H × H × V × V
def SumTOriginalVariables (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (D : Set (G K k)) (F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ) : ℂ :=
  ∫ z in D, ∫ y in D, (C.χ₁ (adelicDet z) * √(ad z) * (C.χ₂ (adelicDet y) * √(ad y)) : ℂ) * ∑' b : GL (Fin k) K,
    NN fun a g => F (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y) ∂μ ∂μ
def DualTestFunction (F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ) (x : Y (G K k) (AdelicRowVector K (Fin k))) : ℂ := ∫ y, ∫ y',
  F (x.1⁻¹, x.2.1⁻¹, y, y') * χK K (y ⬝ᵥ x.2.2.2 + y' ⬝ᵥ x.2.2.1) ∂μV K _ ∂μV K _
def Red (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ) (g : G K k) (v w : AdelicRowVector K (Fin k)) : ℂ :=
  ∫ B, F (g * B, B, v, adelicMatrixHom₂ B⁻¹ *ᵥ w) * (C.χ₂ (adelicDet B) * √(ad B) : ℂ)⁻¹ ∂μ
def UnS (S' : Finset (Pl K)) (g : G K k) : Prop := ∀ v ∉ S', ‖(cp v g.2).val.det‖ = 1
def IsRed (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K k)) (S' : Finset (Pl K)) (F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ) (Φ : X (AdeleRingProduct K) k → ℂ) : Prop :=
  ∀ (g : G K k) v w, Red C μ F g v w = if UnS S' g then Φ (mk (adelicMatrixHom₂ g) v w) else 0
end glob
end CyclicBaseChange.E
end
end
section
open NumberField Module Filter Topology Matrix Set
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TorusFrameConstruction
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin Lev)
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem decay (A : ArchimedeanRowVector F ι ≃L[ℝ] ArchimedeanRowVector F' κ) (a : ArchimedeanRowVector F ι) (N : ℝ) (hN : 0 ≤ N) :
    (1 + ‖A a‖) ^ (-N) ≤ (max 1 ‖(A.symm : ArchimedeanRowVector F' κ →L[ℝ] ArchimedeanRowVector F ι)‖) ^ N * (1 + ‖a‖) ^ (-N) := by
  set D := max 1 ‖(A.symm : ArchimedeanRowVector F' κ →L[ℝ] ArchimedeanRowVector F ι)‖
  have hD : 1 ≤ D := le_max_left _ _
  have hx : 0 < 1 + ‖A a‖ := by positivity
  have hy : 0 < 1 + ‖a‖ := by positivity
  have e : 1 + ‖a‖ ≤ D * (1 + ‖A a‖) := by
    have h1 : ‖a‖ ≤ ‖(A.symm : ArchimedeanRowVector F' κ →L[ℝ] ArchimedeanRowVector F ι)‖ * ‖A a‖ := by
      have := (A.symm : ArchimedeanRowVector F' κ →L[ℝ] ArchimedeanRowVector F ι).le_opNorm (A a)
      simpa using this
    have h2 : ‖(A.symm : ArchimedeanRowVector F' κ →L[ℝ] ArchimedeanRowVector F ι)‖ * ‖A a‖ ≤ D * ‖A a‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    nlinarith [norm_nonneg (A a)]
  have h3 := Real.rpow_le_rpow_of_nonpos hy e (neg_nonpos.2 hN)
  rw [Real.mul_rpow (by positivity) hx.le, Real.rpow_neg (by positivity)] at h3
  have hp : 0 < D ^ N := by positivity
  calc (1 + ‖A a‖) ^ (-N) = D ^ N * ((D ^ N)⁻¹ * (1 + ‖A a‖) ^ (-N)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hp.le
theorem schwartz_comp_jn_inf_fin (A : ArchimedeanRowVector F ι ≃L[ℝ] ArchimedeanRowVector F' κ) (E : (ι → FiniteAdeles₄ F) ≃+ (κ → FiniteAdeles₄ F')) {D D' : ℕ} (hD : 0 < D) (hD' : 0 < D')
    (h1 : ∀ c, (∀ i, c i ∈ IntegralFiniteAdeles₃ F) → ∀ j, (D : FiniteAdeles₄ F') * E c j ∈ IntegralFiniteAdeles₃ F')
    (h2 : ∀ c, (∀ j, c j ∈ IntegralFiniteAdeles₃ F') → ∀ i, (D' : FiniteAdeles₄ F) * E.symm c i ∈ IntegralFiniteAdeles₃ F)
    {Φ : AdelicRowVector F' κ → ℂ} (hΦ : CyclicBaseChange.E.IsAdelicSchwartzBruhat Φ) : CyclicBaseChange.E.IsAdelicSchwartzBruhat fun p : AdelicRowVector F ι => Φ (CyclicBaseChange.E.jn (A (inf p)) (E (fin p))) := by
  obtain ⟨N, hN, hs, hp, hc, hb⟩ := hΦ
  refine ⟨N * D * D', by positivity, fun p hne i => ?_, fun a b c hci => ?_, fun b => ?_, fun m M => ?_⟩
  · have hl := hs _ hne
    have e : E.symm (fun j => (N : FiniteAdeles₄ F') * E (fin p) j) = fun i => (N : FiniteAdeles₄ F) * (p i).2 := by
      rw [AddEquiv.symm_apply_eq]
      have : (fun i => (N : FiniteAdeles₄ F) * (p i).2) = N • fin p := by
        funext i; simp [fin, nsmul_eq_mul]
      rw [this, map_nsmul]
      funext j; simp [nsmul_eq_mul]
    have := h2 (fun j => (N : FiniteAdeles₄ F') * E (fin p) j) (fun j => hl j) i
    rw [e] at this
    have e2 : ((N * D * D' : ℕ) : FiniteAdeles₄ F) * (p i).2 = D * ((D' : FiniteAdeles₄ F) * ((N : FiniteAdeles₄ F) * (p i).2)) := by
      push_cast; ring
    rw [e2]
    exact mul_mem (natCast_mem _ _) this
  · have e : E (fun i => b i + ((N * D * D' : ℕ) : FiniteAdeles₄ F) * c i) = fun j => E b j + (N : FiniteAdeles₄ F') * ((D' : FiniteAdeles₄ F') * ((D : FiniteAdeles₄ F') * E c j)) := by
      have : (fun i => b i + ((N * D * D' : ℕ) : FiniteAdeles₄ F) * c i) = b + (N * D * D') • c := by
        funext i; simp [nsmul_eq_mul]
      rw [this, map_add, map_nsmul]
      funext j
      show E b j + (N * D * D') • E c j = _
      rw [nsmul_eq_mul]
      push_cast; ring
    show Φ (CyclicBaseChange.E.jn (A _) (E (fun i => b i + ((N * D * D' : ℕ) : FiniteAdeles₄ F) * c i))) = Φ (CyclicBaseChange.E.jn (A a) (E b))
    rw [e]
    exact hp (A a) (E b) _ fun j => mul_mem (natCast_mem _ _) (h1 c hci j)
  · exact (hc (E b)).comp A.contDiff
  · obtain ⟨C, hC⟩ := hb m M
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0 0)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    set D₀ := max 1 ‖(A.symm : ArchimedeanRowVector F' κ →L[ℝ] ArchimedeanRowVector F ι)‖
    refine ⟨C * D₀ ^ (M : ℝ) * ‖(A : ArchimedeanRowVector F ι →L[ℝ] ArchimedeanRowVector F' κ)‖ ^ m, fun a b => ?_⟩
    have hf : ContDiff ℝ ∞ fun a' => Φ (CyclicBaseChange.E.jn a' (E b)) := hc (E b)
    have e := (A : ArchimedeanRowVector F ι →L[ℝ] ArchimedeanRowVector F' κ).iteratedFDeriv_comp_right hf a (i := m) (by exact_mod_cast le_top)
    have e' : iteratedFDeriv ℝ m (fun a => Φ (CyclicBaseChange.E.jn (A (inf (CyclicBaseChange.E.jn a b))) (E (fin (CyclicBaseChange.E.jn a b))))) a = _ := e
    rw [e']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 := hC (A a) (E b)
    have h4 := decay A a M (by positivity)
    calc _ ≤ C * (1 + ‖A a‖) ^ (-(M : ℝ)) * ‖(A : ArchimedeanRowVector F ι →L[ℝ] ArchimedeanRowVector F' κ)‖ ^ m := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ C * (D₀ ^ (M : ℝ) * (1 + ‖a‖) ^ (-(M : ℝ))) * ‖(A : ArchimedeanRowVector F ι →L[ℝ] ArchimedeanRowVector F' κ)‖ ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC0) (by positivity)
      _ = _ := by ring
end CyclicBaseChange.E.TorusFrameConstruction
end
end
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.RegularOrbitalIntegrals
variable {A : Type} [CommRing A] {j : ℕ}
theorem matrixPart_mk (g : Matrix (Fin j) (Fin j) A) (v w) : mt (mk g v w) = g := rfl
theorem rw_mk (g : Matrix (Fin j) (Fin j) A) (v w) : rw (mk g v w) = v := rfl
theorem cl_mk (g : Matrix (Fin j) (Fin j) A) (v w) : cl (mk g v w) = w := rfl
theorem mk_eta (p : X A j) : mk (mt p) (rw p) (cl p) = p := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> rfl
theorem x_ext {p q : X A j} (h1 : mt p = mt q) (h2 : rw p = rw q) (h3 : cl p = cl q) : p = q := by
  rw [← mk_eta p, ← mk_eta q, h1, h2, h3]
theorem act_one (p : X A j) : act 1 p = p := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> simp [act, mk, mt, rw, cl]
theorem act_act (x y : GL (Fin j) A) (p : X A j) : act y (act x p) = act (x * y) p := by
  simp only [act, matrixPart_mk, rw_mk, cl_mk, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
theorem d2_act (x : GL (Fin j) A) (p : X A j) : d2 (act x p) = d2 p := by
  simp only [d2, act, rw_mk, cl_mk]
  rw [← dotProduct_mulVec, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
theorem d1_act (x : GL (Fin j) A) (p : X A j) : d1 (act x p) = d1 p := by
  simp only [d1, act, rw_mk, cl_mk, matrixPart_mk]
  rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have : x.val * ((x⁻¹).val * mt p * x.val) * (x⁻¹).val = mt p := by
    have h1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc _ = (x.val * (x⁻¹).val) * mt p * (x.val * (x⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp
  rw [this]
def BorderedMatrix₄ (T : Matrix (Fin j) (Fin j) A) (c r : Fin j → A) (d : A) : Matrix (Fin (j + 1)) (Fin (j + 1)) A :=
  of fun x y => Fin.lastCases (motive := fun _ => A) (Fin.lastCases (motive := fun _ => A) d r y)
    (fun x => Fin.lastCases (motive := fun _ => A) (c x) (fun y => T x y) y) x
def AppendLast (y : Fin j → A) (t : A) : Fin (j + 1) → A := fun x => Fin.lastCases (motive := fun _ => A) t y x
section
variable (T : Matrix (Fin j) (Fin j) A) (c r : Fin j → A) (d : A)
@[simp] theorem Bk_castSucc_castSucc (x y) : BorderedMatrix₄ T c r d x.castSucc y.castSucc = T x y := by simp [BorderedMatrix₄]
@[simp] theorem Bk_castSucc_last (x) : BorderedMatrix₄ T c r d x.castSucc (Fin.last j) = c x := by simp [BorderedMatrix₄]
@[simp] theorem Bk_last_castSucc (y) : BorderedMatrix₄ T c r d (Fin.last j) y.castSucc = r y := by simp [BorderedMatrix₄]
@[simp] theorem Bk_last_last : BorderedMatrix₄ T c r d (Fin.last j) (Fin.last j) = d := by simp [BorderedMatrix₄]
@[simp] theorem Vc_c (y : Fin j → A) (t x) : AppendLast y t (Fin.castSucc x) = y x := by simp [AppendLast]
@[simp] theorem Vc_l (y : Fin j → A) (t) : AppendLast y t (Fin.last j) = t := by simp [AppendLast]
end
theorem m_ext {M N : Matrix (Fin (j + 1)) (Fin (j + 1)) A} (h1 : ∀ x y, M (Fin.castSucc x) (Fin.castSucc y) = N (Fin.castSucc x) (Fin.castSucc y))
    (h2 : ∀ x, M (Fin.castSucc x) (Fin.last j) = N (Fin.castSucc x) (Fin.last j))
    (h3 : ∀ y, M (Fin.last j) (Fin.castSucc y) = N (Fin.last j) (Fin.castSucc y))
    (h4 : M (Fin.last j) (Fin.last j) = N (Fin.last j) (Fin.last j)) : M = N := by
  ext x y
  induction x using Fin.lastCases with
  | last => induction y using Fin.lastCases with
    | last => exact h4
    | cast y => exact h3 y
  | cast x => induction y using Fin.lastCases with
    | last => exact h2 x
    | cast y => exact h1 x y
theorem v_ext {y z : Fin (j + 1) → A} (h1 : ∀ x, y (Fin.castSucc x) = z (Fin.castSucc x)) (h2 : y (Fin.last j) = z (Fin.last j)) : y = z := by
  funext x
  induction x using Fin.lastCases with
  | last => exact h2
  | cast x => exact h1 x
theorem eq_Bk_of_blocks (M : Matrix (Fin (j + 1)) (Fin (j + 1)) A) : M = BorderedMatrix₄ (of fun x y => M (Fin.castSucc x) (Fin.castSucc y))
    (fun x => M (Fin.castSucc x) (Fin.last j)) (fun y => M (Fin.last j) (Fin.castSucc y)) (M (Fin.last j) (Fin.last j)) :=
  m_ext (by simp) (by simp) (by simp) (by simp)
theorem Vc_eta (y : Fin (j + 1) → A) : y = AppendLast (fun x => y (Fin.castSucc x)) (y (Fin.last j)) := v_ext (by simp) (by simp)
theorem dot_Vc (y y' : Fin j → A) (t t') : AppendLast y t ⬝ᵥ AppendLast y' t' = y ⬝ᵥ y' + t * t' := by
  simp [dotProduct, Fin.sum_univ_castSucc]
theorem Bk_mulVec_Vc (T : Matrix (Fin j) (Fin j) A) (c r d y t) : BorderedMatrix₄ T c r d *ᵥ AppendLast y t = AppendLast (T *ᵥ y + t • c) (r ⬝ᵥ y + d * t) := by
  refine v_ext (fun x => ?_) ?_ <;> simp [mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
theorem appendLast_vecMul_borderedMatrix (T : Matrix (Fin j) (Fin j) A) (c r d y t) : AppendLast y t ᵥ* BorderedMatrix₄ T c r d = AppendLast (y ᵥ* T + t • r) (y ⬝ᵥ c + t * d) := by
  refine v_ext (fun x => ?_) ?_ <;> simp [vecMul, dotProduct, Fin.sum_univ_castSucc]
theorem borderedMatrix_mul₂ (T T' : Matrix (Fin j) (Fin j) A) (c r c' r' d d') : BorderedMatrix₄ T c r d * BorderedMatrix₄ T' c' r' d' =
    BorderedMatrix₄ (T * T' + vecMulVec c r') (T *ᵥ c' + d' • c) (r ᵥ* T' + d • r') (r ⬝ᵥ c' + d * d') := by
  refine m_ext (fun x y => ?_) (fun x => ?_) (fun y => ?_) ?_ <;>
    simp [Matrix.mul_apply, mulVec, vecMul, dotProduct, Fin.sum_univ_castSucc, vecMulVec_apply, mul_comm]
theorem transpose_Bk (T : Matrix (Fin j) (Fin j) A) (c r d) : (BorderedMatrix₄ T c r d)ᵀ = BorderedMatrix₄ Tᵀ r c d :=
  m_ext (by simp) (by simp) (by simp) (by simp)
theorem lastBasisVector_eq_appendLast : eL A (j + 1) = AppendLast 0 1 := v_ext (fun x => by simp [eL]; omega) (by simp [eL])
theorem embedMatrix_eq_borderedMatrix (g : Matrix (Fin j) (Fin j) A) : LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (j + 1) g = BorderedMatrix₄ g 0 0 1 := by
  refine m_ext (fun x y => ?_) (fun x => ?_) (fun y => ?_) ?_
  · simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]
  · simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]; intro h; have := x.2; omega
  · simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]; intro h; have := y.2; omega
  · simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, Fin.ext_iff]
theorem emb_eq (h : GL (Fin j) A) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h).val = BorderedMatrix₄ h.val 0 0 1 := embedMatrix_eq_borderedMatrix _
theorem emb_inv (h : GL (Fin j) A) : ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h)⁻¹).val = BorderedMatrix₄ (h⁻¹).val 0 0 1 := by
  rw [← map_inv, emb_eq]
theorem mt_yd_eq_Bk (a b : Aˣ) (p : X A j) : mt (yd a b p) =
    BorderedMatrix₄ (mt p + (a⁻¹).val • vecMulVec (cl p) (rw p)) ((b⁻¹).val • cl p) (rw p) (a.val * (b⁻¹).val) := by
  refine m_ext (fun x y => ?_) (fun x => ?_) (fun y => ?_) ?_ <;> simp [yd, mt, mk, vecMulVec_apply, mul_comm]
theorem row_borderedPoint (a b : Aˣ) (p : X A j) : rw (yd a b p) = AppendLast 0 1 := by rw [← lastBasisVector_eq_appendLast]; rfl
theorem column_borderedPoint (a b : Aˣ) (p : X A j) : cl (yd a b p) = AppendLast 0 b.val := by
  refine v_ext (fun x => ?_) ?_ <;> simp [yd, cl, mk, lastBasisVector_eq_appendLast]
theorem d2_borderedPoint (a b : Aˣ) (p : X A j) : d2 (yd a b p) = b.val := by
  rw [d2, row_borderedPoint, column_borderedPoint, dot_Vc]; simp
theorem d1_borderedPoint (a b : Aˣ) (p : X A j) : d1 (yd a b p) = a.val := by
  rw [d1, row_borderedPoint, column_borderedPoint, mt_yd_eq_Bk, Bk_mulVec_Vc, dot_Vc]; simp [mul_assoc]
theorem act_embed_borderedPoint (h : GL (Fin j) A) (a b : Aˣ) (p : X A j) :
    act (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h) (yd a b p) = yd a b (act h p) := by
  refine x_ext ?_ ?_ ?_
  · have h1 : h.val * (h⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [act, matrixPart_mk, emb_eq, emb_inv, mt_yd_eq_Bk, borderedMatrix_mul₂, rw_mk, cl_mk]
    simp [Matrix.mul_assoc, mulVec_smul, Matrix.add_mul, Matrix.mul_add, mul_vecMulVec, vecMulVec_mul]
  · simp only [act, rw_mk, row_borderedPoint, emb_eq, appendLast_vecMul_borderedMatrix, cl_mk, matrixPart_mk]; simp
  · simp only [act, cl_mk, column_borderedPoint, emb_inv, Bk_mulVec_Vc, matrixPart_mk, rw_mk]; simp
end CyclicBaseChange.E.RegularOrbitalIntegrals
end
end
section
open Matrix Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.RegularOrbitalIntegrals
variable {A : Type} [CommRing A] {j : ℕ}
theorem vecMul_vecMulVec_eq_dotProduct_smul (x y u : Fin j → A) : x ᵥ* vecMulVec y u = (x ⬝ᵥ y) • u := by
  funext s
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem vecMul_smul_matrix (x : Fin j → A) (α : A) (M : Matrix (Fin j) (Fin j) A) : x ᵥ* (α • M) = α • (x ᵥ* M) := by
  funext s
  simp only [vecMul, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem row_poly [Nontrivial A] (A0 : Matrix (Fin j) (Fin j) A) (y u : Fin j → A) (α : A) (c : Fin j → A) (d : A) (i : ℕ) :
    ∃ (P : A[X]) (l : A), P.Monic ∧ P.natDegree = i ∧
      AppendLast 0 1 ᵥ* (BorderedMatrix₄ (A0 + α • vecMulVec y u) c u d) ^ (i + 1) = AppendLast (u ᵥ* aeval A0 P) l := by
  induction i with
  | zero => exact ⟨1, d, monic_one, natDegree_one, by simp [appendLast_vecMul_borderedMatrix]⟩
  | succ i ih =>
    obtain ⟨P, l, hm, hd, hr⟩ := ih
    refine ⟨P * Polynomial.X + C (α * ((u ᵥ* aeval A0 P) ⬝ᵥ y) + l), (u ᵥ* aeval A0 P) ⬝ᵥ c + l * d,
      (hm.mul monic_X).add_of_left ?_, ?_, ?_⟩
    · refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_mul_X, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast Nat.succ_pos _
    · rw [natDegree_add_C, natDegree_mul_X hm.ne_zero, hd]
    · rw [pow_succ, ← vecMul_vecMul, hr, appendLast_vecMul_borderedMatrix]
      congr 1
      rw [map_add, map_mul, aeval_X, aeval_C, Matrix.vecMul_add, Matrix.vecMul_add, ← vecMul_vecMul,
        Algebra.algebraMap_eq_smul_one, vecMul_smul_matrix, vecMul_smul_matrix, vecMul_one, vecMul_vecMulVec_eq_dotProduct_smul, smul_smul, add_smul, add_assoc]
theorem D_rows [Nontrivial A] (A0 : Matrix (Fin j) (Fin j) A) (y u : Fin j → A) (α : A) (c : Fin j → A) (d : A) :
    (of fun i : Fin (j + 1) => AppendLast 0 1 ᵥ* (BorderedMatrix₄ (A0 + α • vecMulVec y u) c u d) ^ i.val).det =
      (-1) ^ j * (of fun i : Fin j => u ᵥ* A0 ^ i.val).det := by
  choose P l hm hd hr using row_poly A0 y u α c d
  rw [det_succ_row_zero, Finset.sum_eq_single (Fin.last j)]
  · have key : ((of fun i : Fin (j + 1) => AppendLast 0 1 ᵥ* (BorderedMatrix₄ (A0 + α • vecMulVec y u) c u d) ^ i.val).submatrix Fin.succ (Fin.last j).succAbove) =
        (of fun i k : Fin j => (P i).coeff k) * of fun i : Fin j => u ᵥ* A0 ^ i.val := by
      ext i s
      have hs : (Fin.last j).succAbove s = s.castSucc := by simp
      simp only [submatrix_apply, of_apply, Fin.val_succ, hr, hs, Vc_c]
      rw [aeval_eq_sum_range' (n := j) (by rw [hd]; exact i.2), Finset.sum_range, Matrix.mul_apply]
      simp only [of_apply, vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => by ring
    have hdet : (of fun i k : Fin j => (P i).coeff k).det = 1 := by
      rw [← det_transpose]
      exact det_matrixOfPolynomials (fun i : Fin j => P i) (fun i => hd i) (fun i => hm i)
    rw [key, det_mul, hdet]
    simp
  · intro s _ hs
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hs
    simp
  · simp
theorem det_Bk_zero_column (T : Matrix (Fin j) (Fin j) A) (r d) : (BorderedMatrix₄ T 0 r d).det = d * T.det := by
  rw [det_succ_column _ (Fin.last j), Finset.sum_eq_single (Fin.last j)]
  · have : ((BorderedMatrix₄ T 0 r d).submatrix (Fin.last j).succAbove (Fin.last j).succAbove) = T := by
      ext a b; simp
    rw [this]; simp [Even.neg_pow (Even.add_self j)]
  · intro s _ hs
    obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.2 hs
    simp
  · simp
theorem det_matrixPart_borderedPoint (a b : Aˣ) (p : X A j) : (mt (yd a b p)).det = a.val * (b⁻¹).val * (mt p).det := by
  have e : mt (yd a b p) = BorderedMatrix₄ 1 ((a⁻¹).val • cl p) 0 1 * BorderedMatrix₄ (mt p) 0 (rw p) (a.val * (b⁻¹).val) := by
    rw [mt_yd_eq_Bk, borderedMatrix_mul₂]
    have ha : a.val * (b⁻¹).val * (a⁻¹).val = (b⁻¹).val := by
      rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    simp [smul_smul, ha]
  have e1 : (BorderedMatrix₄ 1 ((a⁻¹).val • cl p) (0 : Fin j → A) 1).det = 1 := by
    rw [← det_transpose, transpose_Bk, transpose_one, det_Bk_zero_column]; simp
  rw [e, det_mul, e1, det_Bk_zero_column, one_mul]
theorem D1_borderedPoint₂ [Nontrivial A] (a b : Aˣ) (p : X A j) : D1 (yd a b p) = (-1) ^ j * D1 p := by
  rw [D1, D1, row_borderedPoint, mt_yd_eq_Bk]; exact D_rows _ _ _ _ _ _
theorem D2_borderedPoint₂ [Nontrivial A] (a b : Aˣ) (p : X A j) : D2 (yd a b p) = (-1) ^ j * b.val * D2 p := by
  have hb : b.val * (b⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have eT : (mt (yd a b p))ᵀ = BorderedMatrix₄ ((mt p)ᵀ + ((a⁻¹).val * b.val) • vecMulVec (rw p) ((b⁻¹).val • cl p)) (rw p) ((b⁻¹).val • cl p) (a.val * (b⁻¹).val) := by
    rw [mt_yd_eq_Bk, transpose_Bk]
    congr 1
    rw [transpose_add, transpose_smul, transpose_vecMulVec]
    congr 1
    ext x y
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(a⁻¹).val * rw p x * cl p y) * hb
  have e1 : (of fun i : Fin (j + 1) => mt (yd a b p) ^ i.val *ᵥ cl (yd a b p)) =
      b.val • of fun i : Fin (j + 1) => AppendLast 0 1 ᵥ* ((mt (yd a b p))ᵀ) ^ i.val := by
    ext i s
    have : cl (yd a b p) = b.val • AppendLast 0 1 := by rw [column_borderedPoint]; exact v_ext (by simp) (by simp)
    simp only [of_apply, Matrix.smul_apply, ← transpose_pow, vecMul_transpose, this, mulVec_smul, Pi.smul_apply]
  have e2 : (of fun i : Fin j => ((b⁻¹).val • cl p) ᵥ* ((mt p)ᵀ) ^ i.val) = (b⁻¹).val • of fun i : Fin j => mt p ^ i.val *ᵥ cl p := by
    ext i s
    simp only [of_apply, Matrix.smul_apply, ← transpose_pow, vecMul_transpose, mulVec_smul, Pi.smul_apply]
  rw [D2, D2, e1, det_smul, eT, D_rows, e2, det_smul]
  simp only [Fintype.card_fin]
  have : b.val ^ (j + 1) * (b⁻¹).val ^ j = b.val := by rw [pow_succ, mul_right_comm, ← mul_pow, hb]; simp
  linear_combination ((-1) ^ j * (of fun i : Fin j => mt p ^ i.val *ᵥ cl p).det) * this
theorem D1_act (x : GL (Fin j) A) (p : X A j) : D1 (act x p) = D1 p * x.val.det := by
  have h1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : (of fun i : Fin j => rw (act x p) ᵥ* mt (act x p) ^ i.val) = (of fun i : Fin j => rw p ᵥ* mt p ^ i.val) * x.val := by
    ext i s
    simp only [act, rw_mk, matrixPart_mk, Units.conj_pow', vecMul_vecMul, of_apply]
    have : x.val * ((x⁻¹).val * mt p ^ i.val * x.val) = mt p ^ i.val * x.val := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [this, ← vecMul_vecMul]; rfl
  rw [D1, D1, e, det_mul]
theorem D2_act (x : GL (Fin j) A) (p : X A j) : D2 (act x p) = D2 p * (x⁻¹).val.det := by
  have h1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : (of fun i : Fin j => mt (act x p) ^ i.val *ᵥ cl (act x p)) = (of fun i : Fin j => mt p ^ i.val *ᵥ cl p) * ((x⁻¹).val)ᵀ := by
    ext i s
    simp only [act, cl_mk, matrixPart_mk, Units.conj_pow', mulVec_mulVec, of_apply]
    have : (x⁻¹).val * mt p ^ i.val * x.val * (x⁻¹).val = (x⁻¹).val * mt p ^ i.val := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [this, ← mulVec_mulVec, ← vecMul_transpose]; rfl
  rw [D2, D2, e, det_mul, det_transpose]
section nat
variable {B : Type} [CommRing B] (f : A →+* B)
def fX (p : X A j) : X B j := fun i => f (p i)
theorem mt_fX_eq_map (p : X A j) : mt (fX f p) = (mt p).map f := rfl
theorem row_mapPoint (p : X A j) : rw (fX f p) = f ∘ rw p := rfl
theorem column_mapPoint (p : X A j) : cl (fX f p) = f ∘ cl p := rfl
theorem d2_mapPoint (p : X A j) : d2 (fX f p) = f (d2 p) := by
  rw [d2, d2, row_mapPoint, column_mapPoint, RingHom.map_dotProduct]
theorem d1_mapPoint (p : X A j) : d1 (fX f p) = f (d1 p) := by
  rw [d1, d1, row_mapPoint, column_mapPoint, mt_fX_eq_map, RingHom.map_dotProduct]
  congr 1; funext i; exact (RingHom.map_mulVec f _ _ i).symm
theorem fX_act_eq_act_map (x : GL (Fin j) A) (p : X A j) : fX f (act x p) = act (GeneralLinearGroup.map f x) (fX f p) := by
  refine x_ext ?_ ?_ ?_
  · simp only [act, matrixPart_mk, mt_fX_eq_map, ← map_inv]
    exact (RingHom.mapMatrix f).map_mul _ _ |>.trans (congrArg (· * _) ((RingHom.mapMatrix f).map_mul _ _))
  · simp only [act, rw_mk, row_mapPoint, column_mapPoint]
    funext s; exact RingHom.map_vecMul f _ _ _
  · simp only [act, cl_mk, row_mapPoint, column_mapPoint, ← map_inv]
    funext s; exact RingHom.map_mulVec f _ _ _
theorem map_Bk (T : Matrix (Fin j) (Fin j) A) (c r d) : (BorderedMatrix₄ T c r d).map f = BorderedMatrix₄ (T.map f) (f ∘ c) (f ∘ r) (f d) :=
  m_ext (by simp) (by simp) (by simp) (by simp)
theorem fX_yd_eq_yd_map (a b : Aˣ) (p : X A j) : fX f (yd a b p) = yd (Units.map f a) (Units.map f b) (fX f p) := by
  refine x_ext ?_ ?_ ?_
  · rw [mt_fX_eq_map, mt_yd_eq_Bk, mt_yd_eq_Bk, map_Bk]
    congr 1
    · ext x y; simp [vecMulVec_apply, mt_fX_eq_map, row_mapPoint, column_mapPoint, ← map_inv, map_units_inv]
    · funext x; simp [column_mapPoint, map_units_inv]
    · simp [map_units_inv]
  · rw [row_mapPoint, row_borderedPoint, row_borderedPoint]; exact v_ext (by simp) (by simp)
  · rw [column_mapPoint, column_borderedPoint, column_borderedPoint]; exact v_ext (by simp) (by simp)
end nat
end CyclicBaseChange.E.RegularOrbitalIntegrals
end
end
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.RegularOrbitalIntegrals
variable {F : Type} [Field F] {j : ℕ}
theorem upper_block_eq_of_Bk_eq {A : Type} [CommRing A] {T T' : Matrix (Fin j) (Fin j) A} {c c' r r' d d'} (h : BorderedMatrix₄ T c r d = BorderedMatrix₄ T' c' r' d') : T = T' := by
  ext x y; have := congrFun (congrFun h x.castSucc) y.castSucc; simpa using this
theorem one_eq_borderedMatrix {A : Type} [CommRing A] : (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) A) = BorderedMatrix₄ 1 0 0 1 := by
  rw [← embedMatrix_eq_borderedMatrix]; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix]
theorem eq_borderedMatrix_of_fixes_last {A : Type} [CommRing A] {M : Matrix (Fin (j + 1)) (Fin (j + 1)) A} (hr : AppendLast 0 1 ᵥ* M = AppendLast 0 1) (hc : M *ᵥ AppendLast 0 1 = AppendLast 0 1) :
    M = BorderedMatrix₄ (of fun x y => M (Fin.castSucc x) (Fin.castSucc y)) 0 0 1 := by
  rw [eq_Bk_of_blocks M, appendLast_vecMul_borderedMatrix] at hr
  rw [eq_Bk_of_blocks M, Bk_mulVec_Vc] at hc
  refine m_ext (by simp) (fun x => ?_) (fun y => ?_) ?_
  · have := congrFun hc x.castSucc; simpa using this
  · have := congrFun hr y.castSucc; simpa using this
  · have := congrFun hr (Fin.last j); simpa using this
theorem stab {A : Type} [CommRing A] (x : GL (Fin (j + 1)) A) (hr : AppendLast 0 1 ᵥ* x.val = AppendLast 0 1) (hc : x.val *ᵥ AppendLast 0 1 = AppendLast 0 1) :
    ∃ h, x = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h := by
  have h1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hr' : AppendLast 0 1 ᵥ* (x⁻¹).val = AppendLast 0 1 := by
    conv_lhs => rw [← hr, vecMul_vecMul, h1, vecMul_one]
  have hc' : (x⁻¹).val *ᵥ AppendLast 0 1 = AppendLast 0 1 := by
    conv_lhs => rw [← hc, mulVec_mulVec, h2, one_mulVec]
  have e := eq_borderedMatrix_of_fixes_last hr hc
  have e' := eq_borderedMatrix_of_fixes_last hr' hc'
  have m1 := h1
  have m2 := h2
  rw [e, e', borderedMatrix_mul₂, one_eq_borderedMatrix] at m1
  rw [e, e', borderedMatrix_mul₂, one_eq_borderedMatrix] at m2
  have n1 := upper_block_eq_of_Bk_eq m1
  have n2 := upper_block_eq_of_Bk_eq m2
  simp only [vecMulVec_zero, zero_vecMulVec, add_zero] at n1 n2
  refine ⟨⟨_, _, n1, n2⟩, Units.ext ?_⟩
  rw [emb_eq]; exact e
theorem exists_x {v w : Fin (j + 1) → F} {b : F} (hb : b ≠ 0) (h : v ⬝ᵥ w = b) :
    ∃ x : GL (Fin (j + 1)) F, v ᵥ* x.val = AppendLast 0 1 ∧ (x⁻¹).val *ᵥ w = AppendLast 0 b := by
  have hw : ∃ i, w i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hb (by rw [← h, show w = 0 from funext hn, dotProduct_zero])
  obtain ⟨i0, hi⟩ := hw
  let σ : Fin j → Fin (j + 1) := i0.succAbove
  have hσ : Function.Injective σ := Fin.succAbove_right_injective
  let Xm : Matrix (Fin (j + 1)) (Fin (j + 1)) F := of fun a => AppendLast (fun r => (if a = σ r then 1 else 0) - v (σ r) / b * w a) (w a / b)
  have h1 : v ᵥ* Xm = AppendLast 0 1 := by
    refine v_ext (fun r => ?_) ?_
    · have : (v ᵥ* Xm) (Fin.castSucc r) = ∑ a, (v a * (if a = σ r then 1 else 0) - v (σ r) / b * (v a * w a)) := by
        simp only [vecMul, dotProduct, Xm, of_apply, Vc_c]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hh : ∑ a, v a * w a = b := h
      rw [hh]; simp [hb]
    · have : (v ᵥ* Xm) (Fin.last j) = (∑ a, v a * w a) / b := by
        simp only [vecMul, dotProduct, Xm, of_apply, Vc_l, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hh : ∑ a, v a * w a = b := h
      rw [this, hh]; simp [hb]
  have h2 : Xm *ᵥ AppendLast 0 b = w := by
    funext a
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Xm, of_apply, Vc_c, Vc_l]
    simp [hb]
  have hd : Xm.det ≠ 0 := by
    intro h0
    obtain ⟨t, ht0, ht⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let κ : F := t (Fin.last j) / b - ∑ r, t (Fin.castSucc r) * (v (σ r) / b)
    have e : ∀ a, ∑ r, (if a = σ r then t (Fin.castSucc r) else 0) + κ * w a = 0 := fun a => by
      have := congrFun ht a
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Xm, of_apply, Vc_c, Vc_l, Pi.zero_apply] at this
      refine Eq.trans ?_ this
      simp only [κ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      have i1 : ∑ r, (if a = σ r then t (Fin.castSucc r) else 0) = ∑ r, (if a = σ r then 1 else 0) * t (Fin.castSucc r) :=
        Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      have i2 : ∑ r, t (Fin.castSucc r) * (v (σ r) / b) * w a = ∑ r, v (σ r) / b * w a * t (Fin.castSucc r) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [i1, i2]; ring
    have k0 : κ = 0 := by
      have := e i0
      rw [Finset.sum_eq_zero (fun r _ => if_neg (Fin.succAbove_ne i0 r).symm), zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hi
    have t0 : ∀ r, t (Fin.castSucc r) = 0 := fun r => by
      have := e (σ r)
      rw [k0, zero_mul, add_zero, Finset.sum_eq_single r (fun s _ hs => if_neg fun q => hs (hσ q).symm) (by simp), if_pos rfl] at this
      exact this
    have tl : t (Fin.last j) = 0 := by
      have : t (Fin.last j) / b = 0 := by
        have := k0
        simp only [κ, t0, zero_mul, Finset.sum_const_zero, sub_zero] at this
        exact this
      exact (div_eq_zero_iff.1 this).resolve_right hb
    exact ht0 (v_ext (by simpa using t0) tl)
  have hu : IsUnit Xm := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
  obtain ⟨x, hx⟩ := hu
  refine ⟨x, by rw [hx]; exact h1, ?_⟩
  have h3 : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  conv_lhs => rw [← h2, ← hx, mulVec_mulVec, h3, one_mulVec]
theorem reg_iff {p : X F j} : Reg p ↔ D1 p ≠ 0 ∧ D2 p ≠ 0 := by simp [Reg, isUnit_iff_ne_zero]
theorem regular_borderedPoint_iff (a b : Fˣ) (p : X F j) : Reg (yd a b p) ↔ Reg p := by
  simp [reg_iff, D1_borderedPoint₂, D2_borderedPoint₂]
theorem det_ne (x : GL (Fin j) F) : x.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero
theorem reg_act (x : GL (Fin j) F) (p : X F j) : Reg (act x p) ↔ Reg p := by
  simp [reg_iff, D1_act, D2_act, det_ne x, det_ne x⁻¹]
theorem eq_of_yd_eq (a b : Fˣ) {p q : X F j} (h : yd a b p = yd a b q) : p = q := by
  have hm := congrArg mt h
  rw [mt_yd_eq_Bk, mt_yd_eq_Bk] at hm
  have h3 : rw p = rw q := funext fun y => by
    have := congrFun (congrFun hm (Fin.last j)) y.castSucc; simpa using this
  have h2 : cl p = cl q := funext fun x => by
    have := congrFun (congrFun hm x.castSucc) (Fin.last j); simpa using this
  have h1 := upper_block_eq_of_Bk_eq hm
  rw [h2, h3] at h1
  exact x_ext (add_right_cancel h1) h3 h2
theorem surj (p : X F (j + 1)) (a b : Fˣ) (h1 : d1 p = a.val) (h2 : d2 p = b.val) : ∃ x q, act x p = yd a b q := by
  obtain ⟨x, hx, hx'⟩ := exists_x b.ne_zero h2
  have r' : rw (act x p) = AppendLast 0 1 := hx
  have c' : cl (act x p) = AppendLast 0 b.val := hx'
  have hd : d1 (act x p) = a.val := by rw [d1_act, h1]
  obtain ⟨T, c, r, d, hM⟩ : ∃ T c r d, mt (act x p) = BorderedMatrix₄ T c r d := ⟨_, _, _, _, eq_Bk_of_blocks _⟩
  have hbb : b.val * (b⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hd' : d = a.val * (b⁻¹).val := by
    rw [d1, r', c', hM, Bk_mulVec_Vc, dot_Vc] at hd
    simp at hd
    rw [← hd, mul_assoc, hbb, mul_one]
  refine ⟨x, mk (T - (a⁻¹).val • vecMulVec (b.val • c) r) r (b.val • c), x_ext ?_ ?_ ?_⟩
  · rw [hM, mt_yd_eq_Bk, matrixPart_mk, rw_mk, cl_mk, hd', sub_add_cancel, smul_smul, mul_comm (b⁻¹).val, hbb, one_smul]
  · rw [r', row_borderedPoint]
  · rw [c', column_borderedPoint]
def ydRegular (d : Fˣ × Fˣ) (p : {p : X F j // Reg p}) : {p : X F (j + 1) // Reg p} := ⟨yd d.1 d.2 p.1, (regular_borderedPoint_iff _ _ _).2 p.2⟩
def OrbitExtension (c : (Fˣ × Fˣ) × Orb F j) : Orb F (j + 1) := Quotient.mk _ (ydRegular c.1 c.2.out)
theorem orb_rel {j : ℕ} {p q : {p : X F j // Reg p}} : (orb F j).r p q ↔ ∃ x, act x p.1 = q.1 := Iff.rfl
theorem orbitExtension_injective : Function.Injective (OrbitExtension (F := F) (j := j)) := by
  rintro ⟨⟨a, b⟩, o⟩ ⟨⟨a', b'⟩, o'⟩ h
  obtain ⟨x, hx⟩ := Quotient.exact h
  simp only [ydRegular] at hx
  have e1 : a = a' := Units.ext (by have := congrArg d1 hx; rwa [d1_act, d1_borderedPoint, d1_borderedPoint] at this)
  have e2 : b = b' := Units.ext (by have := congrArg d2 hx; rwa [d2_act, d2_borderedPoint, d2_borderedPoint] at this)
  subst e1 e2
  have hr : AppendLast 0 1 ᵥ* x.val = AppendLast 0 1 := by
    have := congrArg rw hx; simpa only [act, rw_mk, row_borderedPoint] using this
  have hc : (x⁻¹).val *ᵥ AppendLast 0 1 = AppendLast 0 1 := by
    have := congrArg cl hx
    simp only [act, cl_mk, column_borderedPoint] at this
    have e : ∀ t : F, AppendLast (0 : Fin j → F) t = t • AppendLast 0 1 := fun t => v_ext (by simp) (by simp)
    rw [e b.val, mulVec_smul] at this
    exact smul_right_injective _ b.ne_zero this
  have hc' : x.val *ᵥ AppendLast 0 1 = AppendLast 0 1 := by
    have h1 : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    conv_lhs => rw [← hc, mulVec_mulVec, h1, one_mulVec]
  obtain ⟨g, rfl⟩ := stab x hr hc'
  rw [act_embed_borderedPoint] at hx
  have := eq_of_yd_eq _ _ hx
  have eo : o = o' := by
    rw [← Quotient.out_eq o, ← Quotient.out_eq o']
    exact Quotient.sound ⟨g, this⟩
  rw [eo]
theorem exists_Fm_eq_of_ne_zero (o : Orb F (j + 1)) (h1 : d1 o.out.1 ≠ 0) (h2 : d2 o.out.1 ≠ 0) : ∃ c, OrbitExtension c = o := by
  obtain ⟨x, q, hq⟩ := surj o.out.1 (Units.mk0 _ h1) (Units.mk0 _ h2) rfl rfl
  have rq : Reg q := (regular_borderedPoint_iff _ _ _).1 (hq ▸ (reg_act _ _).2 o.out.2)
  let o' : Orb F j := Quotient.mk _ ⟨q, rq⟩
  obtain ⟨g, hg⟩ : ∃ g, act g o'.out.1 = q := Quotient.exact (Quotient.out_eq o')
  refine ⟨((Units.mk0 _ h1, Units.mk0 _ h2), o'), ?_⟩
  refine Eq.trans (Quotient.sound ⟨(LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ g) * x⁻¹, ?_⟩) (Quotient.out_eq o)
  show act _ (yd _ _ o'.out.1) = _
  rw [← act_act, act_embed_borderedPoint, hg, ← hq, act_act, mul_inv_cancel, act_one]
end CyclicBaseChange.E.RegularOrbitalIntegrals
end
end
section
open Matrix Finset
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.DiagonalOrbitInvariants
variable {F : Type} [Field F] {j : ℕ}

def xm (l : Fin (j + 1) → F) (d e : F) (l' a' : Fin j → F) : Matrix (Fin (j + 1)) (Fin (j + 1)) F :=
  of fun i s => Fin.lastCases (motive := fun _ => F) e⁻¹ (fun m => l i / d * a' m / (l i - l' m)) s
def ym (l a : Fin (j + 1) → F) (d : F) (l' : Fin j → F) : Matrix (Fin (j + 1)) (Fin (j + 1)) F :=
  of fun s i => Fin.lastCases (motive := fun _ => F) (a i) (fun m => a i * (l i / d) / (l i - l' m)) s
def gm (d e : Fˣ) (l' a' : Fin j → F) : Matrix (Fin (j + 1)) (Fin (j + 1)) F := mt (yd d e (mk (diagonal l') a' 1 : X F j))

theorem xm_last (l : Fin (j + 1) → F) (d e l' a' i) : xm l d e l' a' i (Fin.last j) = e⁻¹ := by simp [xm]
theorem xm_castSucc (l : Fin (j + 1) → F) (d e l' a' i m) : xm l d e l' a' i (Fin.castSucc m) = l i / d * a' m / (l i - l' m) := by simp [xm]
theorem ym_last (l a : Fin (j + 1) → F) (d l' i) : ym l a d l' (Fin.last j) i = a i := by simp [ym]
theorem ym_castSucc (l a : Fin (j + 1) → F) (d l' i m) : ym l a d l' (Fin.castSucc m) i = a i * (l i / d) / (l i - l' m) := by simp [ym]
theorem block_matrix_last_last (d e : Fˣ) (l' a' : Fin j → F) : gm d e l' a' (Fin.last j) (Fin.last j) = d.val / e.val := by
  simp [gm, yd, mt, mk, div_eq_mul_inv]
theorem g_lc (d e : Fˣ) (l' a' : Fin j → F) (s) : gm d e l' a' (Fin.last j) (Fin.castSucc s) = a' s := by
  simp [gm, yd, mt, mk, CyclicBaseChange.E.rw]
theorem g_cl (d e : Fˣ) (l' a' : Fin j → F) (m) : gm d e l' a' (Fin.castSucc m) (Fin.last j) = e.val⁻¹ := by
  simp [gm, yd, mt, mk, cl]
theorem g_cc (d e : Fˣ) (l' a' : Fin j → F) (m s) : gm d e l' a' (Fin.castSucc m) (Fin.castSucc s) = diagonal l' m s + a' s / d.val := by
  simp [gm, yd, mt, mk, cl, CyclicBaseChange.E.rw, div_eq_mul_inv]

theorem conj_of (l a : Fin (j + 1) → F) (d e : Fˣ) (l' a' : Fin j → F) (x y : Matrix (Fin (j + 1)) (Fin (j + 1)) F)
    (hyx : y * x = 1) (hd : diagonal l * x = x * gm d e l' a') (hr : ∀ i, y (Fin.last j) i = a i)
    (hc : ∀ i, x i (Fin.last j) = e.val⁻¹) :
    ∃ g : GL (Fin (j + 1)) F, act g (mk (diagonal l) a 1) = yd d e (mk (diagonal l') a' 1 : X F j) := by
  have hxy : x * y = 1 := mul_eq_one_comm.1 hyx
  refine ⟨⟨x, y, hxy, hyx⟩, ?_⟩
  have m1 : y * diagonal l * x = gm d e l' a' := by
    rw [Matrix.mul_assoc, hd, ← Matrix.mul_assoc, hyx, Matrix.one_mul]
  have m2 : a ᵥ* x = eL F (j + 1) := by
    funext s
    have := congrFun (congrFun hyx (Fin.last j)) s
    simp only [mul_apply, hr] at this
    simp only [vecMul, dotProduct]; rw [this]
    by_cases h : s = Fin.last j
    · subst h; simp [eL]
    · have h' : s.val ≠ j := fun c => h (Fin.ext (by simpa using c))
      rw [one_apply_ne (Ne.symm h)]; simp [eL, h']
  have m3 : y *ᵥ 1 = fun r => e.val * eL F (j + 1) r := by
    funext r
    have := congrFun (congrFun hyx r) (Fin.last j)
    simp only [mul_apply, hc, ← sum_mul] at this
    have e0 := e.ne_zero
    have t : ∑ i, y r i = e.val * (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) F) r (Fin.last j) := by
      rw [← this]; field_simp
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]; rw [t]
    by_cases h : r = Fin.last j
    · subst h; simp [eL]
    · have h' : r.val ≠ j := fun c => h (Fin.ext (by simpa using c))
      rw [one_apply_ne h]; simp [eL, h']
  show mk (y * diagonal l * x) (a ᵥ* x) (y *ᵥ 1) = _
  rw [m1, m2, m3]; rfl

theorem conj_down (l a : Fin (j + 1) → F) (d e : Fˣ) (l' a' : Fin j → F)
    (hne : ∀ i m, l i - l' m ≠ 0) (hinj : Function.Injective l')
    (H1 : ∑ i, a i = e.val) (H2 : ∑ i, a i * l i = d.val)
    (H3 : ∀ m, ∑ i, a i * l i / (l i - l' m) = 0)
    (H4 : ∀ m, a' m * ∑ i, a i * l i ^ 2 / (l i - l' m) ^ 2 = d.val ^ 2) :
    ∃ g : GL (Fin (j + 1)) F, act g (mk (diagonal l) a 1) = yd d e (mk (diagonal l') a' 1 : X F j) := by
  have d0 : d.val ≠ 0 := d.ne_zero
  have e0 : e.val ≠ 0 := e.ne_zero
  have pq : ∀ {m s}, m ≠ s → l' m - l' s ≠ 0 := fun h c => h (hinj (sub_eq_zero.1 c))
  have S2 : ∀ m, ∑ i, a i * l i ^ 2 / (l i - l' m) = d.val := fun m => by
    have : ∀ i, a i * l i ^ 2 / (l i - l' m) = a i * l i + l' m * (a i * l i / (l i - l' m)) := fun i => by
      have := hne i m; field_simp; ring
    simp only [this, sum_add_distrib, ← mul_sum, H3, H2, mul_zero, add_zero]
  have S3 : ∀ m, ∑ i, a i * l i ^ 3 / (l i - l' m) = ∑ i, a i * l i ^ 2 + l' m * d.val := fun m => by
    have : ∀ i, a i * l i ^ 3 / (l i - l' m) = a i * l i ^ 2 + l' m * (a i * l i ^ 2 / (l i - l' m)) := fun i => by
      have := hne i m; field_simp; ring
    simp only [this, sum_add_distrib, ← mul_sum, S2]
  have M2 : ∀ {m s}, m ≠ s → ∑ i, a i * l i ^ 2 / ((l i - l' m) * (l i - l' s)) = 0 := fun {m s} h => by
    have : ∀ i, a i * l i ^ 2 / ((l i - l' m) * (l i - l' s)) =
        (a i * l i ^ 2 / (l i - l' m) - a i * l i ^ 2 / (l i - l' s)) / (l' m - l' s) := fun i => by
      have := hne i m; have := hne i s; have := pq h; field_simp; ring
    simp only [this, ← sum_div, sum_sub_distrib, S2, sub_self, zero_div]
  have M3 : ∀ {m s}, m ≠ s → ∑ i, a i * l i ^ 3 / ((l i - l' m) * (l i - l' s)) = d.val := fun {m s} h => by
    have : ∀ i, a i * l i ^ 3 / ((l i - l' m) * (l i - l' s)) =
        (a i * l i ^ 3 / (l i - l' m) - a i * l i ^ 3 / (l i - l' s)) / (l' m - l' s) := fun i => by
      have := hne i m; have := hne i s; have := pq h; field_simp; ring
    simp only [this, ← sum_div, sum_sub_distrib, S3]
    have := pq h; field_simp; ring
  have D3 : ∀ m, ∑ i, a i * l i ^ 3 / (l i - l' m) ^ 2 = d.val + l' m * ∑ i, a i * l i ^ 2 / (l i - l' m) ^ 2 := fun m => by
    have : ∀ i, a i * l i ^ 3 / (l i - l' m) ^ 2 = a i * l i ^ 2 / (l i - l' m) + l' m * (a i * l i ^ 2 / (l i - l' m) ^ 2) := fun i => by
      have := hne i m; field_simp; ring
    simp only [this, sum_add_distrib, ← mul_sum, S2]
  set x := xm l d.val e.val l' a' with hx
  set y := ym l a d.val l' with hy
  have hyx : y * x = 1 := by
    ext r s
    rw [mul_apply]
    refine Fin.lastCases ?_ (fun r => ?_) r <;> refine Fin.lastCases ?_ (fun s => ?_) s
    · simp only [hx, hy, ym_last, xm_last, one_apply_eq, ← sum_mul, H1]; exact mul_inv_cancel₀ e0
    · have : ∀ i, a i * (l i / d.val * a' s / (l i - l' s)) = (a' s / d.val) * (a i * l i / (l i - l' s)) := fun i => by
        have := hne i s; field_simp
      simp only [hx, hy, ym_last, xm_castSucc, this, ← mul_sum, H3, mul_zero]
      rw [one_apply_ne (Fin.castSucc_lt_last s).ne']
    · have : ∀ i, a i * (l i / d.val) / (l i - l' r) * e.val⁻¹ = (d.val⁻¹ * e.val⁻¹) * (a i * l i / (l i - l' r)) := fun i => by
        have := hne i r; field_simp
      simp only [hx, hy, ym_castSucc, xm_last, this, ← mul_sum, H3, mul_zero]
      rw [one_apply_ne (Fin.castSucc_lt_last r).ne]
    · by_cases h : r = s
      · subst h
        have : ∀ i, a i * (l i / d.val) / (l i - l' r) * (l i / d.val * a' r / (l i - l' r)) =
            (a' r / d.val ^ 2) * (a i * l i ^ 2 / (l i - l' r) ^ 2) := fun i => by
          have := hne i r; field_simp
        simp only [hx, hy, ym_castSucc, xm_castSucc, this, ← mul_sum, one_apply_eq]
        have h4 := H4 r
        rw [div_mul_eq_mul_div, h4]; field_simp
      · have : ∀ i, a i * (l i / d.val) / (l i - l' r) * (l i / d.val * a' s / (l i - l' s)) =
            (a' s / d.val ^ 2) * (a i * l i ^ 2 / ((l i - l' r) * (l i - l' s))) := fun i => by
          have := hne i r; have := hne i s; field_simp
        simp only [hx, hy, ym_castSucc, xm_castSucc, this, ← mul_sum, M2 h, mul_zero]
        rw [one_apply_ne (fun c => h (Fin.castSucc_injective _ c))]
  have hxy : x * y = 1 := mul_eq_one_comm.1 hyx
  have m1 : y * diagonal l * x = gm d e l' a' := by
    ext r s
    rw [mul_apply]
    simp only [mul_diagonal]
    refine Fin.lastCases ?_ (fun r => ?_) r <;> refine Fin.lastCases ?_ (fun s => ?_) s
    · simp only [hx, hy, ym_last, xm_last, block_matrix_last_last, ← sum_mul, H2]; rw [div_eq_mul_inv]
    · have : ∀ i, a i * l i * (l i / d.val * a' s / (l i - l' s)) = (a' s / d.val) * (a i * l i ^ 2 / (l i - l' s)) := fun i => by
        have := hne i s; field_simp
      simp only [hx, hy, ym_last, xm_castSucc, g_lc, this, ← mul_sum, S2]
      field_simp
    · have : ∀ i, a i * (l i / d.val) / (l i - l' r) * l i * e.val⁻¹ = (d.val⁻¹ * e.val⁻¹) * (a i * l i ^ 2 / (l i - l' r)) := fun i => by
        have := hne i r; field_simp
      simp only [hx, hy, ym_castSucc, xm_last, g_cl, this, ← mul_sum, S2]
      field_simp
    · by_cases h : r = s
      · subst h
        have : ∀ i, a i * (l i / d.val) / (l i - l' r) * l i * (l i / d.val * a' r / (l i - l' r)) =
            (a' r / d.val ^ 2) * (a i * l i ^ 3 / (l i - l' r) ^ 2) := fun i => by
          have := hne i r; field_simp
        simp only [hx, hy, ym_castSucc, xm_castSucc, g_cc, this, ← mul_sum, D3, diagonal_apply_eq]
        have h4 := H4 r
        set W := ∑ i, a i * l i ^ 2 / (l i - l' r) ^ 2
        field_simp
        linear_combination (l' r) * h4
      · have : ∀ i, a i * (l i / d.val) / (l i - l' r) * l i * (l i / d.val * a' s / (l i - l' s)) =
            (a' s / d.val ^ 2) * (a i * l i ^ 3 / ((l i - l' r) * (l i - l' s))) := fun i => by
          have := hne i r; have := hne i s; field_simp
        simp only [hx, hy, ym_castSucc, xm_castSucc, g_cc, this, ← mul_sum, M3 h, diagonal_apply_ne _ h, zero_add]
        field_simp
  have hd : diagonal l * x = x * gm d e l' a' := by
    rw [← m1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hxy, Matrix.one_mul]
  exact conj_of l a d e l' a' x y hyx hd (fun i => ym_last _ _ _ _ _) (fun i => xm_last _ _ _ _ _ _)

theorem conj_up (l a : Fin (j + 1) → F) (d e : Fˣ) (l' a' : Fin j → F)
    (hne : ∀ i m, l i - l' m ≠ 0) (hinj : Function.Injective l) (hl : ∀ i, l i ≠ 0)
    (G : ∀ i, ∑ m, a' m / (l i - l' m) = d.val - d.val ^ 2 / (e.val * l i))
    (Hd : ∀ i, a i * (l i ^ 2 * ∑ m, a' m / (l i - l' m) ^ 2 + d.val ^ 2 / e.val) = d.val ^ 2) :
    ∃ g : GL (Fin (j + 1)) F, act g (mk (diagonal l) a 1) = yd d e (mk (diagonal l') a' 1 : X F j) := by
  have d0 : d.val ≠ 0 := d.ne_zero
  have e0 : e.val ≠ 0 := e.ne_zero
  set x := xm l d.val e.val l' a' with hx
  set y := ym l a d.val l' with hy
  have hxy : x * y = 1 := by
    ext i i'
    rw [mul_apply, Fin.sum_univ_castSucc]
    simp only [hx, hy, xm_castSucc, ym_castSucc, xm_last, ym_last]
    by_cases h : i = i'
    · subst h
      have : ∀ m, l i / d.val * a' m / (l i - l' m) * (a i * (l i / d.val) / (l i - l' m)) =
          (a i * l i ^ 2 / d.val ^ 2) * (a' m / (l i - l' m) ^ 2) := fun m => by
        have := hne i m; field_simp
      simp only [this, ← mul_sum, one_apply_eq]
      have h4 := Hd i
      set S := ∑ m, a' m / (l i - l' m) ^ 2
      field_simp at h4 ⊢
      linear_combination h4
    · have n : l i - l i' ≠ 0 := fun c => h (hinj (sub_eq_zero.1 c))
      have : ∀ m, l i / d.val * a' m / (l i - l' m) * (a i' * (l i' / d.val) / (l i' - l' m)) =
          (a i' * l i * l i' / d.val ^ 2) * ((a' m / (l i' - l' m) - a' m / (l i - l' m)) / (l i - l i')) := fun m => by
        have := hne i m; have := hne i' m; field_simp; ring
      simp only [this, ← mul_sum, ← sum_div, sum_sub_distrib, G]
      rw [one_apply_ne h]
      have a1 := hl i
      have a2 := hl i'
      field_simp
      ring
  have hyx : y * x = 1 := mul_eq_one_comm.1 hxy
  have hY : ∀ i, ∑ m, l i / d.val * a' m / (l i - l' m) = l i - d.val / e.val := fun i => by
    have : ∀ m, l i / d.val * a' m / (l i - l' m) = (l i / d.val) * (a' m / (l i - l' m)) := fun m => by
      rw [mul_div_assoc]
    simp only [this, ← mul_sum, G]
    have := hl i
    field_simp
  have hd : diagonal l * x = x * gm d e l' a' := by
    ext i s
    rw [diagonal_mul, mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simp only [hx, xm_castSucc, xm_last, g_cl, block_matrix_last_last, ← sum_mul, hY]
      field_simp
      ring
    · simp only [hx, xm_castSucc, xm_last, g_cc, g_lc, mul_add, sum_add_distrib, ← sum_mul, hY, diagonal_apply, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, if_true]
      have := hne i s
      field_simp
      ring
  exact conj_of l a d e l' a' x y hyx hd (fun i => ym_last _ _ _ _ _) (fun i => xm_last _ _ _ _ _ _)

end CyclicBaseChange.E.DiagonalOrbitInvariants
end
end
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
section alg
variable {A B : Type} [CommRing A] [CommRing B] {j : ℕ}
def CyclicRowMatrix₂ (p : X A j) : Matrix (Fin j) (Fin j) A := of fun i : Fin j => rw p ᵥ* mt p ^ i.val
def CyclicColumnMatrix (p : X A j) : Matrix (Fin j) (Fin j) A := (of fun i : Fin j => mt p ^ i.val *ᵥ cl p)ᵀ
def mm (p : X A j) (i : ℕ) : A := rw p ⬝ᵥ (mt p ^ i *ᵥ cl p)
def CyclicAdjugateMatrix (p : X A j) : Matrix (Fin j) (Fin j) A := CyclicColumnMatrix p * (CyclicRowMatrix₂ p * CyclicColumnMatrix p).adjugate
theorem D1_eq (p : X A j) : D1 p = (CyclicRowMatrix₂ p).det := rfl
theorem D2_eq (p : X A j) : D2 p = (CyclicColumnMatrix p).det := (det_transpose _).symm
theorem matrixPart_mk_eq (g : Matrix (Fin j) (Fin j) A) (v w) : mt (mk g v w : X A j) = g := rfl
theorem rw_mk (g : Matrix (Fin j) (Fin j) A) (v w) : rw (mk g v w : X A j) = v := rfl
theorem cl_mk (g : Matrix (Fin j) (Fin j) A) (v w) : cl (mk g v w : X A j) = w := rfl
theorem mk_eta (p : X A j) : mk (mt p) (rw p) (cl p) = p := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> rfl
theorem dot (p : X A j) (a b : ℕ) : (rw p ᵥ* mt p ^ a) ⬝ᵥ (mt p ^ b *ᵥ cl p) = mm p (a + b) := by
  rw [← dotProduct_mulVec, mulVec_mulVec, ← pow_add, mm]
theorem Rm_mul_Cm_apply (p : X A j) (a b : Fin j) : (CyclicRowMatrix₂ p * CyclicColumnMatrix p) a b = mm p (a.val + b.val) := by
  rw [← dot]; rfl
theorem Rm_mul_mt_apply (p : X A j) (a : Fin j) : (CyclicRowMatrix₂ p * mt p) a = rw p ᵥ* mt p ^ (a.val + 1) := by
  rw [Matrix.mul_apply_eq_vecMul, pow_succ, ← vecMul_vecMul]; rfl
theorem Rm_mul_mt_mul_Cm_apply (p : X A j) (a b : Fin j) : (CyclicRowMatrix₂ p * mt p * CyclicColumnMatrix p) a b = mm p (a.val + 1 + b.val) := by
  rw [← dot, ← Rm_mul_mt_apply]; rfl
theorem Rm_mulVec_cl_apply (p : X A j) (a : Fin j) : (CyclicRowMatrix₂ p *ᵥ cl p) a = mm p a.val := by
  have := dot p a.val 0
  rw [pow_zero, one_mulVec, add_zero] at this
  exact this
theorem inv_val (x : GL (Fin j) A) : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
theorem val_inv (x : GL (Fin j) A) : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
theorem conj_pow (x : GL (Fin j) A) (g : Matrix (Fin j) (Fin j) A) (i : ℕ) :
    ((x⁻¹).val * g * x.val) ^ i = (x⁻¹).val * g ^ i * x.val := by
  induction i with
  | zero => simp [inv_val]
  | succ i h =>
    rw [pow_succ, h, pow_succ]
    calc _ = (x⁻¹).val * g ^ i * (x.val * (x⁻¹).val) * g * x.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [val_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
theorem row_act (x : GL (Fin j) A) (p : X A j) (i : ℕ) :
    rw (act x p) ᵥ* mt (act x p) ^ i = (rw p ᵥ* mt p ^ i) ᵥ* x.val := by
  simp only [act, matrixPart_mk_eq, rw_mk, conj_pow, vecMul_vecMul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, val_inv, Matrix.one_mul]
theorem col_act (x : GL (Fin j) A) (p : X A j) (i : ℕ) :
    mt (act x p) ^ i *ᵥ cl (act x p) = (x⁻¹).val *ᵥ (mt p ^ i *ᵥ cl p) := by
  simp only [act, matrixPart_mk_eq, cl_mk, conj_pow, mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc, val_inv, Matrix.mul_one]
theorem rowMatrix_act (x : GL (Fin j) A) (p : X A j) : CyclicRowMatrix₂ (act x p) = CyclicRowMatrix₂ p * x.val := by
  ext a b
  rw [Matrix.mul_apply_eq_vecMul]
  exact congrFun (row_act x p a.val) b
theorem Cm_act (x : GL (Fin j) A) (p : X A j) : CyclicColumnMatrix (act x p) = (x⁻¹).val * CyclicColumnMatrix p := by
  ext a b
  have := congrFun (col_act x p b.val) a
  simp only [CyclicColumnMatrix, transpose_apply, of_apply, Matrix.mul_apply]
  rw [this]; rfl
theorem mm_act_invariant (x : GL (Fin j) A) (p : X A j) (i : ℕ) : mm (act x p) i = mm p i := by
  rw [mm, col_act, show rw (act x p) = rw p ᵥ* x.val from rfl, ← dotProduct_mulVec, mulVec_mulVec, val_inv, one_mulVec]; rfl
def pm (f : A →+* B) (p : X A j) : X B j := fun i => f (p i)
theorem mt_pm_eq_mapMatrix (f : A →+* B) (p : X A j) : mt (pm f p) = f.mapMatrix (mt p) := rfl
theorem row_ringHomMap (f : A →+* B) (p : X A j) : rw (pm f p) = f ∘ rw p := rfl
theorem column_ringHomMap (f : A →+* B) (p : X A j) : cl (pm f p) = f ∘ cl p := rfl
theorem Rm_pm_eq_mapMatrix (f : A →+* B) (p : X A j) : CyclicRowMatrix₂ (pm f p) = f.mapMatrix (CyclicRowMatrix₂ p) := by
  ext a b
  show (rw (pm f p) ᵥ* mt (pm f p) ^ a.val) b = f ((rw p ᵥ* mt p ^ a.val) b)
  rw [mt_pm_eq_mapMatrix, ← map_pow, row_ringHomMap, RingHom.map_vecMul]; rfl
theorem cyclicColumnMatrix_ringHomMap (f : A →+* B) (p : X A j) : CyclicColumnMatrix (pm f p) = f.mapMatrix (CyclicColumnMatrix p) := by
  ext a b
  show (mt (pm f p) ^ b.val *ᵥ cl (pm f p)) a = f ((mt p ^ b.val *ᵥ cl p) a)
  rw [mt_pm_eq_mapMatrix, ← map_pow, column_ringHomMap, RingHom.map_mulVec]; rfl
theorem mm_pm_eq_map (f : A →+* B) (p : X A j) (i : ℕ) : mm (pm f p) i = f (mm p i) := by
  rw [mm, mm, mt_pm_eq_mapMatrix, ← map_pow, row_ringHomMap, column_ringHomMap, RingHom.map_dotProduct]
  congr 1
  funext a
  exact (RingHom.map_mulVec f (mt p ^ i) (cl p) a).symm
theorem D1_ringHomMap (f : A →+* B) (p : X A j) : D1 (pm f p) = f (D1 p) := by
  rw [D1_eq, D1_eq, Rm_pm_eq_mapMatrix]; exact (RingHom.map_det f _).symm
theorem D2_ringHomMap (f : A →+* B) (p : X A j) : D2 (pm f p) = f (D2 p) := by
  rw [D2_eq, D2_eq, cyclicColumnMatrix_ringHomMap]; exact (RingHom.map_det f _).symm
theorem Wm_pm_eq_mapMatrix (f : A →+* B) (p : X A j) : CyclicAdjugateMatrix (pm f p) = f.mapMatrix (CyclicAdjugateMatrix p) := by
  simp only [CyclicAdjugateMatrix, Rm_pm_eq_mapMatrix, cyclicColumnMatrix_ringHomMap, map_mul, RingHom.map_adjugate]
theorem Rm_mul_Wm_eq_smul_one (p : X A j) : CyclicRowMatrix₂ p * CyclicAdjugateMatrix p = (D1 p * D2 p) • 1 := by
  rw [CyclicAdjugateMatrix, ← Matrix.mul_assoc, mul_adjugate, det_mul, D1_eq, D2_eq]
theorem mem_sub (S : Subring A) (p : X A j) (h : ∀ i, p i ∈ S) : (∀ a b, CyclicRowMatrix₂ p a b ∈ S) ∧ (∀ a b, CyclicColumnMatrix p a b ∈ S) ∧
    (∀ a b, CyclicAdjugateMatrix p a b ∈ S) ∧ (∀ i, mm p i ∈ S) ∧ D1 p ∈ S ∧ D2 p ∈ S := by
  have e : p = pm S.subtype fun i => ⟨p i, h i⟩ := rfl
  rw [e]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun i => ?_, ?_, ?_⟩
  · rw [Rm_pm_eq_mapMatrix]; exact SetLike.coe_mem _
  · rw [cyclicColumnMatrix_ringHomMap]; exact SetLike.coe_mem _
  · rw [Wm_pm_eq_mapMatrix]; exact SetLike.coe_mem _
  · rw [mm_pm_eq_map]; exact SetLike.coe_mem _
  · rw [D1_ringHomMap]; exact SetLike.coe_mem _
  · rw [D2_ringHomMap]; exact SetLike.coe_mem _
def RowMatrixUnit (p : X A j) (h : IsUnit (D1 p)) : GL (Fin j) A := nonsingInvUnit (CyclicRowMatrix₂ p) h
theorem val_Rg_eq_Rm (p : X A j) (h : IsUnit (D1 p)) : (RowMatrixUnit p h).val = CyclicRowMatrix₂ p := rfl
theorem rowMatrix_act_inv_mul (p : X A j) (h : IsUnit (D1 p)) (y : GL (Fin j) A) : CyclicRowMatrix₂ (act ((RowMatrixUnit p h)⁻¹ * y) p) = y.val := by
  rw [rowMatrix_act, Units.val_mul, ← Matrix.mul_assoc, ← val_Rg_eq_Rm p h, val_inv, Matrix.one_mul]
theorem Cm_norm (p : X A j) (h : IsUnit (D1 p)) (y : GL (Fin j) A) :
    CyclicColumnMatrix (act ((RowMatrixUnit p h)⁻¹ * y) p) = (y⁻¹).val * (CyclicRowMatrix₂ p * CyclicColumnMatrix p) := by
  rw [Cm_act, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc, val_Rg_eq_Rm]
end alg
section orb
variable {F : Type} [Field F] {j : ℕ}
theorem exists_act_eq_of_moments_eq {p q : X F j} (hp : Reg p) (hq : Reg q) (h : ∀ i < 2 * j, mm p i = mm q i) : ∃ x, act x p = q := by
  set u := RowMatrixUnit p hp.1
  set u' := RowMatrixUnit q hq.1
  have uv : u.val = CyclicRowMatrix₂ p := rfl
  have uv' : u'.val = CyclicRowMatrix₂ q := rfl
  have e1 : CyclicRowMatrix₂ p * CyclicColumnMatrix p = CyclicRowMatrix₂ q * CyclicColumnMatrix q := by
    ext a b; rw [Rm_mul_Cm_apply, Rm_mul_Cm_apply]; exact h _ (by omega)
  have e2 : CyclicRowMatrix₂ p * mt p * CyclicColumnMatrix p = CyclicRowMatrix₂ q * mt q * CyclicColumnMatrix q := by
    ext a b; rw [Rm_mul_mt_mul_Cm_apply, Rm_mul_mt_mul_Cm_apply]; exact h _ (by omega)
  have e3 : CyclicRowMatrix₂ p *ᵥ cl p = CyclicRowMatrix₂ q *ᵥ cl q := by
    funext a; rw [Rm_mulVec_cl_apply, Rm_mulVec_cl_apply]; exact h _ (by omega)
  have cu : IsUnit (CyclicColumnMatrix p) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← D2_eq]; exact hp.2
  refine ⟨u⁻¹ * u', ?_⟩
  refine Eq.trans ?_ (mk_eta q)
  rw [act]
  have r1 : CyclicRowMatrix₂ p * (u⁻¹ * u').val = CyclicRowMatrix₂ q := by
    rw [Units.val_mul, ← Matrix.mul_assoc, ← uv, val_inv, Matrix.one_mul, uv']
  have g1 : ((u⁻¹ * u')⁻¹).val * mt p * (u⁻¹ * u').val = mt q := by
    have s : CyclicRowMatrix₂ p * mt p = CyclicRowMatrix₂ q * mt q * ((u'⁻¹).val * CyclicRowMatrix₂ p) := by
      refine cu.mul_left_injective ?_
      show _ * CyclicColumnMatrix p = _ * CyclicColumnMatrix p
      rw [e2, Matrix.mul_assoc (CyclicRowMatrix₂ q * mt q), Matrix.mul_assoc (u'⁻¹).val, e1, ← Matrix.mul_assoc (u'⁻¹).val, ← uv', inv_val, Matrix.one_mul]
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    calc _ = (u'⁻¹).val * (CyclicRowMatrix₂ p * mt p) * ((u⁻¹).val * u'.val) := by rw [← uv]; simp only [Matrix.mul_assoc]
      _ = (u'⁻¹).val * u'.val * mt q * ((u'⁻¹).val * u.val * (u⁻¹).val * u'.val) := by
        rw [s, ← uv, ← uv']; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [inv_val, Matrix.one_mul, Matrix.mul_assoc (u'⁻¹).val, val_inv, Matrix.mul_one, inv_val, Matrix.mul_one]
  have g2 : rw p ᵥ* (u⁻¹ * u').val = rw q := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · funext a; exact a.elim0
    · have z : ∀ r : X F j, CyclicRowMatrix₂ r ⟨0, hj⟩ = rw r := fun r => by show rw r ᵥ* mt r ^ 0 = rw r; simp
      rw [← z q, ← r1, Matrix.mul_apply_eq_vecMul, z]
  have g3 : ((u⁻¹ * u')⁻¹).val *ᵥ cl p = cl q := by
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, ← mulVec_mulVec]
    show (u'⁻¹).val *ᵥ (u.val *ᵥ cl p) = _
    rw [uv, e3, ← uv', mulVec_mulVec, inv_val, one_mulVec]
  rw [g1, g2, g3]
end orb
end RowColumnOrbits
end CyclicBaseChange.E
end
end
section
open Matrix
open AutomorphicRepresentationsGL (FiniteAdeles₄ IntegralFiniteAdeles₃)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
theorem uni {ι : Type} [Fintype ι] {P : ℕ → ι → Prop} (m : ∀ e e' i, e ≤ e' → P e i → P e' i) (h : ∀ i, ∃ e, P e i) :
    ∃ e, ∀ i, P e i := by
  choose f hf using h
  exact ⟨∑ i, f i, fun i => m _ _ i (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hf i)⟩
abbrev ExpressionIndex (j : ℕ) := (Fin j × Fin j) ⊕ (Fin j × Fin j) ⊕ Fin (2 * j) ⊕ Unit ⊕ Unit
def ExpressionFamily {A : Type} [CommRing A] {j : ℕ} (p : X A j) : ExpressionIndex j → A :=
  Sum.elim (fun x => CyclicRowMatrix₂ p x.1 x.2) (Sum.elim (fun x => CyclicAdjugateMatrix p x.1 x.2) (Sum.elim (fun i => mm p i.val)
    (Sum.elim (fun _ => D1 p * D2 p) fun _ => D2 p)))
theorem Ex_mem {A : Type} [CommRing A] {j : ℕ} (S : Subring A) (p : X A j) (h : ∀ i, p i ∈ S) (i : ExpressionIndex j) : ExpressionFamily p i ∈ S := by
  obtain ⟨h1, -, h2, h3, h5, h6⟩ := mem_sub S p h
  rcases i with x | x | x | x | x
  · exact h1 _ _
  · exact h2 _ _
  · exact h3 _
  · exact mul_mem h5 h6
  · exact h6
theorem expressionFamily_ringHomMap {A B : Type} [CommRing A] [CommRing B] {j : ℕ} (f : A →+* B) (p : X A j) (i : ExpressionIndex j) : ExpressionFamily (pm f p) i = f (ExpressionFamily p i) := by
  rcases i with x | x | x | x | x
  · show CyclicRowMatrix₂ (pm f p) x.1 x.2 = _; rw [Rm_pm_eq_mapMatrix]; rfl
  · show CyclicAdjugateMatrix (pm f p) x.1 x.2 = _; rw [Wm_pm_eq_mapMatrix]; rfl
  · exact mm_pm_eq_map f p _
  · show D1 (pm f p) * D2 (pm f p) = f (D1 p * D2 p); rw [D1_ringHomMap, D2_ringHomMap, map_mul]
  · exact D2_ringHomMap f p
section arch
variable {B : Type} [NormedCommRing B] {j : ℕ}
def PolynomialGrowthFunctions (j : ℕ) (B : Type) [NormedCommRing B] : Subring (X B j → B) where
  carrier := {f | ∃ e : ℕ, ∀ q, ‖f q‖ ≤ e * (1 + ‖q‖) ^ e}
  mul_mem' := by
    rintro f g ⟨e, he⟩ ⟨e', he'⟩
    refine ⟨e * e' + e + e', fun q => ?_⟩
    have s1 : (1 : ℝ) ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
    have := mul_le_mul (he q) (he' q) (norm_nonneg _) (by positivity)
    refine (norm_mul_le _ _).trans (this.trans ?_)
    have p1 : (1 + ‖q‖) ^ e * (1 + ‖q‖) ^ e' ≤ (1 + ‖q‖) ^ (e * e' + e + e') := by
      rw [← pow_add]; exact pow_le_pow_right₀ s1 (by omega)
    have p2 : ((e : ℝ) * e') ≤ ((e * e' + e + e' : ℕ) : ℝ) := by exact_mod_cast (by omega : e * e' ≤ e * e' + e + e')
    calc _ = ((e : ℝ) * e') * ((1 + ‖q‖) ^ e * (1 + ‖q‖) ^ e') := by ring
      _ ≤ _ := mul_le_mul p2 p1 (by positivity) (by positivity)
  one_mem' := by
    obtain ⟨e, he⟩ := exists_nat_ge ‖(1 : B)‖
    refine ⟨e, fun q => he.trans ?_⟩
    have s1 : (1 : ℝ) ≤ (1 + ‖q‖) ^ e := one_le_pow₀ (by linarith [norm_nonneg q])
    exact le_mul_of_one_le_right (by positivity) s1
  add_mem' := by
    rintro f g ⟨e, he⟩ ⟨e', he'⟩
    refine ⟨e + e', fun q => ?_⟩
    have s1 : (1 : ℝ) ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
    have a1 : (1 + ‖q‖) ^ e ≤ (1 + ‖q‖) ^ (e + e') := pow_le_pow_right₀ s1 (by omega)
    have a2 : (1 + ‖q‖) ^ e' ≤ (1 + ‖q‖) ^ (e + e') := pow_le_pow_right₀ s1 (by omega)
    have b1 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) e)
    have b2 := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg (α := ℝ) e')
    refine (norm_add_le _ _).trans ((add_le_add (he q) (he' q)).trans ?_)
    push_cast
    linarith
  zero_mem' := ⟨0, fun q => by simp⟩
  neg_mem' := by
    rintro f ⟨e, he⟩
    exact ⟨e, fun q => by simpa using he q⟩
theorem inf_bd (j : ℕ) (B : Type) [NormedCommRing B] : ∃ e : ℕ, ∀ (q : X B j) (i : ExpressionIndex j), ‖ExpressionFamily q i‖ ≤ e * (1 + ‖q‖) ^ e := by
  let P : X (X B j → B) j := fun i q => q i
  have hP : ∀ i, P i ∈ PolynomialGrowthFunctions j B := fun i => ⟨1, fun q => by
    have := norm_le_pi_norm q i
    simp only [P, Nat.cast_one, one_mul, pow_one]
    linarith⟩
  have k := fun i => Ex_mem (PolynomialGrowthFunctions j B) P hP i
  obtain ⟨e, he⟩ := uni (P := fun e i => ∀ q, ‖ExpressionFamily P i q‖ ≤ e * (1 + ‖q‖) ^ e) (fun e e' i h h' q => by
    have s1 : (1 : ℝ) ≤ 1 + ‖q‖ := by linarith [norm_nonneg q]
    exact (h' q).trans (mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ s1 h) (by positivity) (by positivity))) k
  refine ⟨e, fun q i => ?_⟩
  have := expressionFamily_ringHomMap (Pi.evalRingHom (fun _ : X B j => B) q) P i
  have e1 : pm (Pi.evalRingHom (fun _ : X B j => B) q) P = q := rfl
  rw [e1] at this
  rw [this]
  exact he i q
end arch
section fin
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
def BoundedDenominatorFunctions (T : Type) (L : ℕ) (K : Type) [Field K] [NumberField K] : Subring (T → FiniteAdeles₄ K) where
  carrier := {f | ∃ e : ℕ, ∀ t, (L : FiniteAdeles₄ K) ^ e * f t ∈ IntegralFiniteAdeles₃ K}
  mul_mem' := by
    rintro f g ⟨e, he⟩ ⟨e', he'⟩
    refine ⟨e + e', fun t => ?_⟩
    have := mul_mem (he t) (he' t)
    rwa [show (L : FiniteAdeles₄ K) ^ e * f t * ((L : FiniteAdeles₄ K) ^ e' * g t) = (L : FiniteAdeles₄ K) ^ (e + e') * (f * g) t by
      rw [pow_add, Pi.mul_apply]; ring] at this
  one_mem' := ⟨0, fun t => by simpa using one_mem _⟩
  add_mem' := by
    rintro f g ⟨e, he⟩ ⟨e', he'⟩
    refine ⟨e + e', fun t => ?_⟩
    have l : (L : FiniteAdeles₄ K) ∈ IntegralFiniteAdeles₃ K := natCast_mem _ _
    have := add_mem (mul_mem (pow_mem l e') (he t)) (mul_mem (pow_mem l e) (he' t))
    rwa [show (L : FiniteAdeles₄ K) ^ e' * ((L : FiniteAdeles₄ K) ^ e * f t) + (L : FiniteAdeles₄ K) ^ e * ((L : FiniteAdeles₄ K) ^ e' * g t) =
      (L : FiniteAdeles₄ K) ^ (e + e') * (f + g) t by rw [pow_add, Pi.add_apply]; ring] at this
  zero_mem' := ⟨0, fun t => by simpa using zero_mem _⟩
  neg_mem' := by
    rintro f ⟨e, he⟩
    exact ⟨e, fun t => by simpa using neg_mem (he t)⟩
theorem fin_bd (K : Type) [Field K] [NumberField K] (j L : ℕ) : ∃ e : ℕ, ∀ (q : X (FiniteAdeles₄ K) j), (∀ i, (L : FiniteAdeles₄ K) * q i ∈ IntegralFiniteAdeles₃ K) →
    ∀ i : ExpressionIndex j, (L : FiniteAdeles₄ K) ^ e * ExpressionFamily q i ∈ IntegralFiniteAdeles₃ K := by
  let T := {q : X (FiniteAdeles₄ K) j // ∀ i, (L : FiniteAdeles₄ K) * q i ∈ IntegralFiniteAdeles₃ K}
  let P : X (T → FiniteAdeles₄ K) j := fun i t => t.1 i
  have hP : ∀ i, P i ∈ BoundedDenominatorFunctions T L K := fun i => ⟨1, fun t => by simpa [P] using t.2 i⟩
  have k := fun i => Ex_mem (BoundedDenominatorFunctions T L K) P hP i
  obtain ⟨e, he⟩ := uni (P := fun e i => ∀ t, (L : FiniteAdeles₄ K) ^ e * ExpressionFamily P i t ∈ IntegralFiniteAdeles₃ K) (fun e e' i h h' t => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := mul_mem (pow_mem (natCast_mem (IntegralFiniteAdeles₃ K) L) d) (h' t)
    rwa [← mul_assoc, ← pow_add, add_comm] at this) k
  refine ⟨e, fun q hq i => ?_⟩
  have := expressionFamily_ringHomMap (Pi.evalRingHom (fun _ : T => FiniteAdeles₄ K) ⟨q, hq⟩) P i
  have e1 : pm (Pi.evalRingHom (fun _ : T => FiniteAdeles₄ K) ⟨q, hq⟩) P = q := rfl
  rw [e1] at this
  rw [this]
  exact he i ⟨q, hq⟩
end fin
end RowColumnOrbits
end CyclicBaseChange.E
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
variable {A B : Type} [CommRing A] [CommRing B] {j : ℕ}
theorem eL_vecMul_apply (x : Matrix (Fin (j + 1)) (Fin (j + 1)) A) (c) : (eL A (j + 1) ᵥ* x) c = x (Fin.last j) c := by
  simp only [vecMul, dotProduct, eL]
  rw [Finset.sum_eq_single (Fin.last j)]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext (by simpa using h))), zero_mul]
  · simp
theorem mulVec_smul_lastBasisVector (x : Matrix (Fin (j + 1)) (Fin (j + 1)) A) (b : A) (c) :
    (x *ᵥ fun r => b * eL A (j + 1) r) c = b * x c (Fin.last j) := by
  simp only [mulVec, dotProduct, eL]
  rw [Finset.sum_eq_single (Fin.last j)]
  · simp [mul_comm]
  · intro d _ hd
    rw [if_neg (fun h => hd (Fin.ext (by simpa using h))), mul_zero, mul_zero]
  · simp
theorem rw_q (x : GL (Fin (j + 1)) A) (a b : Aˣ) (p : X A j) (c) : rw (act x (yd a b p)) c = x.val (Fin.last j) c :=
  eL_vecMul_apply _ c
theorem cl_q (x : GL (Fin (j + 1)) A) (a b : Aˣ) (p : X A j) (c) : cl (act x (yd a b p)) c = b.val * (x⁻¹).val c (Fin.last j) :=
  mulVec_smul_lastBasisVector _ _ c
theorem conj_mt_act_yd (x : GL (Fin (j + 1)) A) (a b : Aˣ) (p : X A j) :
    x.val * mt (act x (yd a b p)) * (x⁻¹).val = mt (yd a b p) := by
  show x.val * ((x⁻¹).val * mt (yd a b p) * x.val) * (x⁻¹).val = _
  simp only [Matrix.mul_assoc]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.one_mul]
theorem mt_yd_last_last (a b : Aˣ) (p : X A j) : mt (yd a b p) (Fin.last j) (Fin.last j) = a.val * (b⁻¹).val := by
  simp [yd, mt, mk]
theorem mt_yd_last_castSucc (a b : Aˣ) (p : X A j) (c : Fin j) : mt (yd a b p) (Fin.last j) c.castSucc = rw p c := by
  simp [yd, mt, mk]
theorem mt_yd_castSucc_last (a b : Aˣ) (p : X A j) (r : Fin j) : mt (yd a b p) r.castSucc (Fin.last j) = cl p r * (b⁻¹).val := by
  simp [yd, mt, mk]
theorem mt_yd_castSucc_castSucc (a b : Aˣ) (p : X A j) (r c : Fin j) :
    mt (yd a b p) r.castSucc c.castSucc = mt p r c + cl p r * rw p c * (a⁻¹).val := by
  simp [yd, mt, mk]
def mX (f : A →+* B) (p : X A j) : X B j := fun i => f (p i)
theorem act_map (f : A →+* B) (x : GL (Fin j) A) (p : X A j) :
    mX f (act x p) = act (GeneralLinearGroup.map f x) (mX f p) := by
  have i : (((GeneralLinearGroup.map f x)⁻¹ : GL (Fin j) B)).val = (x⁻¹).val.map f := by rw [← map_inv]; rfl
  funext q
  rcases q with ⟨a, b⟩ | a | a
  · show f (((x⁻¹).val * mt p * x.val) a b) = (((GeneralLinearGroup.map f x)⁻¹).val * (mt p).map f * (x.val.map f)) a b
    rw [i, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · show f ((rw p ᵥ* x.val) a) = ((f ∘ rw p) ᵥ* x.val.map f) a
    exact RingHom.map_vecMul f _ _ a
  · show f (((x⁻¹).val *ᵥ cl p) a) = (((GeneralLinearGroup.map f x)⁻¹).val *ᵥ (f ∘ cl p)) a
    rw [i]; exact RingHom.map_mulVec f _ _ a
theorem map_eL (f : A →+* B) (n : ℕ) (r) : f (eL A n r) = eL B n r := by
  simp only [eL]; split_ifs <;> simp
theorem mX_yd_eq_yd_map (f : A →+* B) (a b : Aˣ) (p : X A j) : mX f (yd a b p) = yd (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) (mX f p) := by
  funext q
  rcases q with ⟨r, s⟩ | r | r
  · show f (mt (yd a b p) r s) = mt (yd _ _ (mX f p)) r s
    induction r using Fin.lastCases with
    | last =>
      induction s using Fin.lastCases with
      | last => rw [mt_yd_last_last, mt_yd_last_last, map_mul]; simp [← map_inv]
      | cast s => rw [mt_yd_last_castSucc, mt_yd_last_castSucc]; rfl
    | cast r =>
      induction s using Fin.lastCases with
      | last => rw [mt_yd_castSucc_last, mt_yd_castSucc_last, map_mul]; simp [mX, cl]
      | cast s => rw [mt_yd_castSucc_castSucc, mt_yd_castSucc_castSucc]; simp [mX, cl, rw, mt]
  · exact map_eL f _ r
  · show f (b.val * eL A (j + 1) r) = (Units.map f.toMonoidHom b).val * eL B (j + 1) r
    rw [map_mul, map_eL]; rfl
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
