import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TemperedBlocks
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.ArchimedeanHeight
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Assembly
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.BlockStatement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.BlockParameterCone
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
set_option synthInstance.maxHeartbeats 200000
section st
variable {m : ℕ} {k : Fin m → ℕ}
theorem st_cases (k : Fin m → ℕ) (i : Fin m) : (st k i = i ∧ ∀ j : Fin m, j.val + 1 = i.val → k j = 0) ∨
    (0 < k (st k i) ∧ (st k i).val + 1 = i.val) := by
  by_cases h : ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < k j
  · right
    have e := st_snd h.choose_spec.1 h.choose_spec.2
    rw [e]
    exact ⟨h.choose_spec.2, h.choose_spec.1⟩
  · left
    refine ⟨by simp only [st]; rw [dif_neg h], fun j hj => ?_⟩
    by_contra q
    exact h ⟨j, hj, Nat.pos_of_ne_zero q⟩
theorem off_fst {i : Fin m} (h : st k i = i) : off k i = (k i : ℂ) / 2 := by
  simp only [off]; rw [if_pos h]
theorem off_snd {i : Fin m} (h : st k i ≠ i) : off k i = -(k (st k i) : ℂ) / 2 := by
  simp only [off]; rw [if_neg h]
theorem re_nat (x : ℕ) : (-(x : ℂ) / 2).re ≤ 0 := by
  have e : (-(x : ℂ) / 2) = ((-(x : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.ofReal_re]
  have : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  linarith
variable (hb : ∀ i, 0 < k i → ∃ j : Fin m, j.val = i.val + 1 ∧ k j = 0)
include hb
theorem up (i : Fin m) : ∃ i' : Fin m, (i' = i ∨ (i'.val = i.val + 1 ∧ k i' = 0 ∧ 0 < k i ∧ st k i = i)) ∧
    st k i' = st k i ∧ (off k i').re ≤ 0 := by
  rcases st_cases k i with ⟨e, n⟩ | ⟨p, v⟩
  · rcases Nat.eq_zero_or_pos (k i) with z | p
    · exact ⟨i, .inl rfl, rfl, by rw [off_fst e, z]; simp⟩
    · obtain ⟨b, hb1, hb2⟩ := hb i p
      have sb : st k b = i := st_snd hb1.symm p
      have nb : st k b ≠ b := by
        rw [sb]; intro q; have := congrArg Fin.val q; omega
      refine ⟨b, .inr ⟨hb1, hb2, p, e⟩, sb.trans e.symm, ?_⟩
      rw [off_snd nb, sb]
      exact re_nat _
  · have ne : st k i ≠ i := by intro q; rw [q] at v; omega
    refine ⟨i, .inl rfl, rfl, ?_⟩
    rw [off_snd ne]
    exact re_nat _
theorem st_st {t : Fin m} (p : 0 < k t) : st k t = t := by
  rcases st_cases k t with ⟨e, n⟩ | ⟨q, v⟩
  · exact e
  · obtain ⟨b, hb1, hb2⟩ := hb _ q
    obtain rfl : b = t := Fin.ext (by omega)
    omega
theorem dn (j : Fin m) : ∃ t : Fin m, (t = j ∨ (t.val + 1 = j.val ∧ 0 < k t)) ∧ st k j = t ∧ st k t = t ∧ 0 ≤ (off k t).re := by
  rcases st_cases k j with ⟨e, n⟩ | ⟨p, v⟩
  · refine ⟨j, .inl rfl, e, e, ?_⟩
    rw [off_fst e]
    have : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
    simp [Complex.div_re]
    positivity
  · have e := st_st hb p
    refine ⟨st k j, .inr ⟨v, p⟩, rfl, e, ?_⟩
    rw [off_fst e]
    have : (0 : ℝ) ≤ k (st k j) := Nat.cast_nonneg _
    simp [Complex.div_re]
    positivity
theorem cen_lt {c : Fin m → ℂ} (h : ∀ i j : Fin m, i < j → (c (st k j) + off k j).re < (c (st k i) + off k i).re) {i j : Fin m}
    (hij : i < j) (hs : st k i ≠ st k j) : (c (st k j)).re < (c (st k i)).re := by
  obtain ⟨i', hi, si, oi⟩ := up hb i
  obtain ⟨t, ht, sj, st', ot⟩ := dn hb j
  have hlt : i' < t := by
    have hv : i.val < j.val := hij
    rcases hi with rfl | ⟨a1, a2, a3, a4⟩ <;> rcases ht with rfl | ⟨b1, b2⟩
    · exact hij
    · have : i' ≠ t := fun q => hs (by rw [sj, q, st'])
      have : i'.val ≠ t.val := fun q => this (Fin.ext q)
      show i'.val < t.val
      omega
    · have : i' ≠ t := fun q => hs (by rw [sj, ← si, q, st'])
      have : i'.val ≠ t.val := fun q => this (Fin.ext q)
      show i'.val < t.val
      omega
    · have n1 : i ≠ t := fun q => hs (by rw [sj, a4, q])
      have n2 : i.val ≠ t.val := fun q => n1 (Fin.ext q)
      have n3 : i'.val ≠ t.val := fun q => by
        have : i' = t := Fin.ext q
        rw [this] at a2; omega
      show i'.val < t.val
      omega
  have := h i' t hlt
  rw [st', si, Complex.add_re, Complex.add_re] at this
  rw [sj]
  linarith
end st
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem st_zero (i : Fin m) : st (0 : Fin m → ℕ) i = i := by
  rcases st_cases (0 : Fin m → ℕ) i with ⟨e, n⟩ | ⟨p, v⟩
  · exact e
  · simp at p
theorem centreParameter_zero (c : Par K m) : cn 0 c = c := by
  refine Prod.ext (funext fun w => funext fun i => ?_) rfl
  show c.1 w (st ((0 : RP K → Fin m → ℕ) w) i) = _
  rw [show ((0 : RP K → Fin m → ℕ) w) = (0 : Fin m → ℕ) from rfl, st_zero]
theorem blockParameter_zero (c : Par K m) : bp 0 c = c := by
  refine Prod.ext (funext fun w => funext fun i => ?_) rfl
  show c.1 w (st ((0 : RP K → Fin m → ℕ) w) i) + off ((0 : RP K → Fin m → ℕ) w) i = _
  rw [show ((0 : RP K → Fin m → ℕ) w) = (0 : Fin m → ℕ) from rfl, st_zero, off_fst (st_zero i)]
  simp
theorem mem_BCone_of_bp_mem {k : RP K → Fin m → ℕ} (hk : IsDiscreteSeriesBlockData k) {c : Par K m} (h : bp k c ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) : c ∈ BlockParameterCone₂ k := by
  intro i j hij
  refine ⟨fun w hs => ?_, fun w => (h i j hij).2 w⟩
  refine cen_lt (c := c.1 w) (hk w) (fun i j hij => ?_) hij hs
  have := (h i j hij).1 w (by
    rw [show ((0 : RP K → Fin m → ℕ) w) = (0 : Fin m → ℕ) from rfl, st_zero, st_zero]; exact hij.ne)
  rwa [centreParameter_zero] at this
theorem rel {n : ℕ} {ν : Measure (ArchimedeanGL₃ K (n + 1))} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {lN : Measure (ArchUnipotent K (n + 1))} [SFinite lN] {F₀ : ArchimedeanMaximalCompact K (n + 1) → ℂ} {f₁ f₂ : ArchimedeanGL₃ K (n + 1) → ℂ}
    {k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} {a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ} {Fk : ArchimedeanGL₃ K n → ℂ} {e l μ} {B0 Kb C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hkm : Measurable (Function.uncurry k))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (n + 1)).Test a)
    (hkW : ∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
      RightConvolution₃ ν (k g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g)
    (hF₀c : Continuous F₀) (hF₀ : ∀ k, ‖F₀ k‖ ≤ B0) (hKb : ∀ k, ht (kI (K := K) (m := n + 1) k) ≤ Kb)
    (hJ : ∀ f', Sect (K := K) e l μ f' → Continuous (Jac lN f') ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f') ∧ ∃ (C : ℝ) (r : ℕ), ∀ g,
      Integrable (fun u : ArchUnipotent K (n + 1) => f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)) lN ∧
        ∫ u, ‖f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)‖ ∂lN ≤ C * ht g ^ r)
    (hP : ∀ f', Sect (K := K) e l μ f' → (∀ h, Jac lN f' (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f' = 0)
    (h₁ : Sect e l μ f₁) (hb₁ : ∀ g, ‖f₁ g‖ ≤ C₁ * ht g ^ r₁) (h₂ : Sect e l μ f₂) (hb₂ : ∀ g, ‖f₂ g‖ ≤ C₂ * ht g ^ r₂)
    (g g' : ArchimedeanGL₃ K (n + 1)) :
    (∫ x, k g x * cF F₀ f₁ x ∂ν) * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f₂) g' =
      (∫ x, k g' x * cF F₀ f₂ x ∂ν) * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f₁) g := by
  have hkm' : ∀ g, AEStronglyMeasurable (k g) ν := fun g => (hkm.comp measurable_prodMk_left).aestronglyMeasurable
  have hkr : ∀ r g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν := fun r g => by
    obtain ⟨_, _, h⟩ := hkd r; exact (h g).1
  obtain ⟨ham, _⟩ := testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha 0
  have har : ∀ r, Integrable (fun x => ‖a (rI x)‖ * ht x ^ r) ν := fun r => (testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha r).2
  have one : ∀ {f : ArchimedeanGL₃ K (n + 1) → ℂ} {C : ℝ} {r : ℕ}, Sect e l μ f → (∀ g, ‖f g‖ ≤ C * ht g ^ r) → ∀ g h,
      Jac lN (RightConvolution₃ ν (k g) f) (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g := fun hf hfb g h => by
    obtain ⟨Jc, JN, CJ, rJ, hJb⟩ := hJ _ hf
    rw [jac_rk hf.1 hJb (hkm' g) (hkr rJ g), jac_rk hf.1 hJb ham (har rJ)]
    exact hkW _ Jc ⟨CJ, rJ, norm_jacquetIntegral_le_height_pow hJb⟩ JN g h
  have Rs₁ : Sect e l μ (RightConvolution₃ ν (k g) f₁) := rk_sect h₁ hb₁ (hkm' g) (hkr r₁ g)
  have Rs₂ : Sect e l μ (RightConvolution₃ ν (k g') f₂) := rk_sect h₂ hb₂ (hkm' g') (hkr r₂ g')
  set J₁ := Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f₁) g
  set J₂ := Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f₂) g'
  have ii₁ : ∀ y, Integrable (fun u : ArchUnipotent K (n + 1) => RightConvolution₃ ν (k g) f₁ (ArchimedeanAntidiagonal K (n + 1) * u.1 * y)) lN := fun y => by
    obtain ⟨_, _, _, _, h⟩ := hJ _ Rs₁; exact (h y).1
  have ii₂ : ∀ y, Integrable (fun u : ArchUnipotent K (n + 1) => RightConvolution₃ ν (k g') f₂ (ArchimedeanAntidiagonal K (n + 1) * u.1 * y)) lN := fun y => by
    obtain ⟨_, _, _, _, h⟩ := hJ _ Rs₂; exact (h y).1
  have z := hP _ (sect_lin Rs₁ Rs₂ J₂ J₁) fun h => by
    rw [jac_lin (ii₁ _) (ii₂ _), one h₁ hb₁, one h₂ hb₂]; ring
  have z' : ∀ x, J₂ * RightConvolution₃ ν (k g) f₁ x = J₁ * RightConvolution₃ ν (k g') f₂ x := fun x => by
    simpa [sub_eq_zero] using congrFun z x
  rw [fubini_kernel_maximalCompact hkm hF₀c hF₀ hKb h₁.1 hb₁ g (hkr r₁ g), fubini_kernel_maximalCompact hkm hF₀c hF₀ hKb h₂.1 hb₂ g' (hkr r₂ g'),
    mul_comm, ← integral_const_mul, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun κ => ?_)
  show J₂ * (F₀ κ * _) = J₁ * (F₀ κ * _)
  rw [mul_left_comm, z', mul_left_comm]
end UnitaryWhittaker.BlockParameterCone
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
abbrev LL (K : Type) [Field K] [NumberField K] (m : ℕ) := glL (RP K) (CP K) m
theorem der {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b)
    (Y : (LL K m).g) {V : ArchimedeanGL₃ K m → ℂ} (hV : AEStronglyMeasurable V ν) {C : ℝ} {r : ℕ}
    (hVb : ∀ y, ‖V y‖ ≤ C * ht y ^ r) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, b (rI ((LL K m).ex Y t * y)) * V y ∂ν)
      (∫ y, (LL K m).dv Y 0 b (rI ((LL K m).ex Y t * y)) * V y ∂ν) t := by
  set L := glL (RP K) (CP K) m with hL
  have hd := hb.dv Y 0
  obtain ⟨M, hM⟩ := hd.cont.bounded_above_of_compact_support hd.2
  have hCc := ((isCompact_closedBall t 1).image ((LL K m).ex_cont Y)).inv.mul hb.2
  set S := ((LL K m).ex Y '' Metric.closedBall t 1)⁻¹ * tsupport (fun g => b ((LL K m).r g)) with hS
  have c : ∀ {a : ArchimedeanMatrixAlgebra₂ K m → ℂ}, (LL K m).Test a → ∀ s, AEStronglyMeasurable (fun y => a (rI ((LL K m).ex Y s * y)) * V y) ν := fun ha s =>
    (Continuous.aestronglyMeasurable (ha.cont.comp (continuous_const.mul continuous_id))).mul hV
  have mC : ∀ s ∈ Metric.ball t 1, ∀ y ∉ S, (LL K m).ex Y s * y ∉ tsupport fun g => b ((LL K m).r g) := fun s hs y hy e =>
    hy ⟨_, inv_mem_inv.2 ⟨s, Metric.ball_subset_closedBall hs, rfl⟩, _, e, by simp⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hbd : Integrable (S.indicator fun y => M * (C * ht y ^ r)) ν := by
    refine (integrable_indicator_iff hCc.measurableSet).2 ?_
    exact (continuous_const.mul (continuous_const.mul (ht_cont.pow r))).continuousOn.integrableOn_compact hCc
  have hz : ∀ y ∉ S, ∀ s ∈ Metric.ball t 1, b (rI ((LL K m).ex Y s * y)) = 0 := fun y hy s hs =>
    image_eq_zero_of_notMem_tsupport (f := fun g => b ((LL K m).r g)) (mC s hs y hy)
  obtain ⟨Mb, hMb⟩ := hb.cont.bounded_above_of_compact_support hb.2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => b (rI ((LL K m).ex Y s * y)) * V y)
    (F' := fun s y => (LL K m).dv Y 0 b (rI ((LL K m).ex Y s * y)) * V y) (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s => c hb s) ?_ (c hd t) (bound := S.indicator fun y => M * (C * ht y ^ r))
    (.of_forall fun y s hs => ?_) hbd (.of_forall fun y s _ => ?_)).2
  · refine Integrable.mono' (g := S.indicator fun y => Mb * (C * ht y ^ r)) ?_ (c hb t) (.of_forall fun y => ?_)
    · refine (integrable_indicator_iff hCc.measurableSet).2 ?_
      exact (continuous_const.mul (continuous_const.mul (ht_cont.pow r))).continuousOn.integrableOn_compact hCc
    · by_cases e : y ∈ S
      · rw [indicator_of_mem e, norm_mul]
        exact mul_le_mul (hMb _) (hVb y) (norm_nonneg _) ((norm_nonneg _).trans (hMb 1))
      · rw [indicator_of_notMem e, hz y e t (Metric.mem_ball_self one_pos)]; simp
  · by_cases e : y ∈ S
    · rw [indicator_of_mem e, norm_mul]
      exact mul_le_mul (hM _) (hVb y) (norm_nonneg _) M0
    · rw [indicator_of_notMem e, show (LL K m).dv Y 0 b (rI ((LL K m).ex Y s * y)) = 0 from hb.supp Y 0 (mC s hs y e)]; simp
  · have := hb.hd Y 0 y s
    simp only [(LL K m).ex_z, mul_one] at this
    exact this.mul_const _
theorem garding_integration_by_parts {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b)
    (Y : (LL K m).g) {V : ArchimedeanGL₃ K m → ℂ} (hV : AEStronglyMeasurable V ν) {C : ℝ} {r : ℕ}
    (hVb : ∀ y, ‖V y‖ ≤ C * ht y ^ r) (lam : ℝ)
    (hc : ∀ s y, V ((LL K m).ex Y s * y) = Complex.exp (lam * s * Complex.I) * V y) :
    ∫ y, (LL K m).dv Y 0 b (rI y) * V y ∂ν = -(lam * Complex.I) * ∫ y, b (rI y) * V y ∂ν := by
  set L := glL (RP K) (CP K) m with hL
  set R := ∫ y, b (rI y) * V y ∂ν with hR
  have e : ∀ s : ℝ, ∫ y, b (rI ((LL K m).ex Y s * y)) * V y ∂ν = Complex.exp (-(lam * s * Complex.I)) * R := fun s => by
    have h1 : R = Complex.exp (lam * s * Complex.I) * ∫ y, b (rI ((LL K m).ex Y s * y)) * V y ∂ν := by
      rw [hR, ← integral_mul_left_eq_self _ ((LL K m).ex Y s), ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by
        show b _ * V _ = _
        rw [hc]; ring)
    rw [h1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have h1 := der hb Y hV hVb 0
  simp only [(LL K m).ex_zero, one_mul] at h1
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(lam * s * Complex.I)) * R) (-(lam * Complex.I) * R) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ => -((lam : ℂ) * s * Complex.I)) (-((lam : ℂ) * Complex.I)) 0 :=
      ((h0.const_mul (-((lam : ℂ) * Complex.I))).congr_deriv (by ring)).congr_of_eventuallyEq
        (.of_forall fun s => by ring)
    refine ((h3.cexp).mul_const R).congr_deriv ?_
    simp
  exact h1.unique (h2.congr_of_eventuallyEq (.of_forall e))
theorem exp_sq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Algebra ℚ A] {X : A} (h : X * X = 0) :
    NormedSpace.exp X = 1 + X := by
  have h2 : ∀ n, 2 ≤ n → X ^ n = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, h, zero_mul]
  have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have h3 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n)
      (∑ n ∈ Finset.range 2, ((n.factorial : ℝ)⁻¹) • X ^ n) := hasSum_sum_of_ne_finset_zero
    fun n hn => by
      have : 2 ≤ n := by
        simp only [Finset.mem_range, not_lt] at hn; exact hn
      simp [h2 n this]
  rw [this.unique h3]
  simp [Finset.sum_range_succ]
section mat
variable {𝕜 : Type} [RCLike 𝕜]
theorem uni_conj (b : GL (Fin m) 𝕜) (hb : b.val.BlockTriangular id) (i j : Fin m) (hij : j.val = i.val + 1) (z : 𝕜) :
    (∀ p q, q ≤ p → (b.val * (1 + Matrix.single i j z) * (b⁻¹).val) p q = (1 : Matrix (Fin m) (Fin m) 𝕜) p q) ∧
    SymplecticTransfer.supA (b.val * (1 + Matrix.single i j z) * (b⁻¹).val) = z * (b.val i i / b.val j j) := by
  have hi : (b⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular hb
  have hlt : i < j := by rw [Fin.lt_def]; omega
  have hne : i ≠ j := hlt.ne
  set Bi := (b⁻¹).val with hBi
  have hbb : b.val * Bi = 1 := by rw [hBi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : b.val * (1 + Matrix.single i j z) * Bi = 1 + b.val * Matrix.single i j z * Bi := by
    rw [mul_add, mul_one, add_mul, hbb]
  have h1' : ∀ p r, (b.val * Matrix.single i j z) p r = if r = j then b.val p i * z else 0 := fun p r => by
    by_cases h : r = j
    · subst h; simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h]
  have ent : ∀ p q, (b.val * Matrix.single i j z * Bi) p q = b.val p i * z * Bi j q := fun p q => by
    rw [Matrix.mul_apply]
    simp only [h1', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hp : ∀ p, i < p → b.val p i = 0 := fun p h => hb h
  have hq : ∀ q, q < j → Bi j q = 0 := fun q h => hi h
  have cov : ∀ p q : Fin m, p ⋖ q → q.val = p.val + 1 := fun p q h => by
    have h1 : p < q := h.lt
    by_contra c
    have h2 : p.val + 1 < q.val := by
      have : p.val < q.val := h1
      omega
    exact h.2 (c := ⟨p.val + 1, by omega⟩) (by rw [Fin.lt_def]; simp) (by rw [Fin.lt_def]; exact h2)
  have cov' : i ⋖ j := ⟨hlt, fun c h1 h2 => by
    have a1 : i.val < c.val := h1
    have a2 : c.val < j.val := h2
    omega⟩
  refine ⟨fun p q hqp => ?_, ?_⟩
  · rw [e, Matrix.add_apply, ent]
    by_cases h : p ≤ i
    · rw [hq q (lt_of_le_of_lt (hqp.trans h) hlt)]; simp
    · rw [hp p (not_le.1 h)]; simp
  · rw [e, SymplecticTransfer.supA, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [if_pos cov', Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, ent]
      have h1 : b.val j j * Bi j j = 1 := by
        have h3 : (b.val * Bi) j j = 1 := by rw [hbb, Matrix.one_apply_eq]
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at h3
        · exact h3
        · intro r _ hr
          rcases lt_or_gt_of_ne hr with h | h
          · rw [show b.val j r = 0 from hb h, zero_mul]
          · rw [show Bi r j = 0 from hi h, mul_zero]
        · simp
      have h2 : b.val j j ≠ 0 := left_ne_zero_of_mul_eq_one h1
      field_simp
      linear_combination (b.val i i * z) * h1
    · intro q _ hq'
      rw [if_neg]
      intro c
      exact hq' (Fin.ext ((cov i q c).trans hij.symm))
    · simp
    · intro p _ hp'
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases c : p ⋖ q
      · rw [if_pos c, Matrix.add_apply, Matrix.one_apply_ne c.lt.ne, zero_add, ent]
        by_cases h : p ≤ i
        · have : p < i := lt_of_le_of_ne h hp'
          have a1 := cov p q c
          have a2 : p.val < i.val := this
          rw [hq q (by rw [Fin.lt_def]; omega)]; simp
        · rw [hp p (not_le.1 h)]; simp
      · rw [if_neg c]
    · simp
end mat
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem r_ex_sq (X : (LL K m).g) (h : X.1 * X.1 = 0) (s : ℝ) : rI ((LL K m).ex X s) = 1 + s • X.1 := by
  refine ((LL K m).r_ex X s).trans ?_
  exact exp_sq (by rw [smul_mul_smul_comm, h, smul_zero])
theorem ex_Ad (y : ArchimedeanGL₃ K m) (X : (LL K m).g) (h : X.1 * X.1 = 0) (s : ℝ) :
    (LL K m).ex ((LL K m).Ad y X) s = y⁻¹ * (LL K m).ex X s * y := by
  refine (LL K m).emb.injective ?_
  have e1 : rI y * rI y⁻¹ = 1 := (LL K m).rr' y
  have e0 : rI y⁻¹ * rI y = 1 := (LL K m).rr y
  have hY : ((LL K m).Ad y X).1 * ((LL K m).Ad y X).1 = 0 := by
    show rI y⁻¹ * X.1 * rI y * (rI y⁻¹ * X.1 * rI y) = 0
    calc _ = rI y⁻¹ * X.1 * (rI y * rI y⁻¹) * X.1 * rI y := by simp only [mul_assoc]
      _ = rI y⁻¹ * (X.1 * X.1) * rI y := by rw [e1]; simp only [mul_one, mul_assoc]
      _ = 0 := by rw [h]; simp
  show rI _ = rI _
  rw [r_ex_sq _ hY, map_mul, map_mul, r_ex_sq _ h]
  show 1 + s • (rI y⁻¹ * X.1 * rI y) = _
  rw [mul_add, add_mul, mul_one, e0, mul_smul_comm, smul_mul_assoc]
def bs : Module.Basis (Fin (Module.finrank ℝ (ArchimedeanMatrixAlgebra₂ K m))) ℝ (ArchimedeanMatrixAlgebra₂ K m) := Module.finBasis ℝ (ArchimedeanMatrixAlgebra₂ K m)
def LieAlgebraBasisElement (e : Fin (Module.finrank ℝ (ArchimedeanMatrixAlgebra₂ K m))) : (LL K m).g := ⟨bs e, trivial⟩
def dE (e : Fin (Module.finrank ℝ (ArchimedeanMatrixAlgebra₂ K m))) (b : ArchimedeanMatrixAlgebra₂ K m → ℂ) : ArchimedeanMatrixAlgebra₂ K m → ℂ := (LL K m).dv (LieAlgebraBasisElement e) 0 b
theorem test_dE {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b) (e) : (LL K m).Test (dE e b) := hb.dv _ _
theorem dv_eq_sum {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (Y : (LL K m).g) (M : ArchimedeanMatrixAlgebra₂ K m) :
    (LL K m).dv Y 0 b M = ∑ e, (((bs (K := K) (m := m)).repr Y.1 e : ℝ) : ℂ) * dE e b M := by
  have h : Y.1 * M = ∑ e, ((bs (K := K) (m := m)).repr Y.1 e) • (bs e * M) := by
    conv_lhs => rw [← (bs (K := K) (m := m)).sum_repr Y.1]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => smul_mul_assoc _ _ _
  have z0 : ((0 : (LL K m).g) : ArchimedeanMatrixAlgebra₂ K m) = 0 := rfl
  simp only [dE, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.dv, z0, mul_zero, add_zero]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, Complex.real_smul]
  rfl
theorem repr_bd' {A ι : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι]
    (B : Module.Basis ι ℝ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : A) e, |B.repr Z e| ≤ C * ‖Z‖ := by
  let T : ι → (A →L[ℝ] ℝ) := fun e => LinearMap.toContinuousLinearMap (B.coord e)
  refine ⟨∑ e, ‖T e‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun Z e => ?_⟩
  have : |B.repr Z e| = ‖T e Z‖ := rfl
  rw [this]
  exact ((T e).le_opNorm Z).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun e => ‖T e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e)) (norm_nonneg _))
theorem repr_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : ArchimedeanMatrixAlgebra₂ K m) e, |(bs (K := K) (m := m)).repr Z e| ≤ C * ‖Z‖ := repr_bd' _
def IsDecayAdmissible (W : ArchimedeanGL₃ K m → ℂ) : Prop := Measurable W ∧ IsPolynomiallyBounded W ∧ IsArchimedeanUnipotentEquivariant false W
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem rk_int {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b) {V : ArchimedeanGL₃ K m → ℂ} (hV : AEStronglyMeasurable V ν) {C : ℝ} {r : ℕ}
    (hVb : ∀ y, ‖V y‖ ≤ C * ht y ^ r) : Integrable (fun y => b (rI y) * V y) ν := by
  have c0 : 0 ≤ C := ArchimedeanHeightBounds.C_nonneg hVb
  refine ((ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) hb r).2.const_mul C).mono' ((ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) hb r).1.mul hV) (.of_forall fun y => ?_)
  rw [norm_mul]
  calc ‖b (rI y)‖ * ‖V y‖ ≤ ‖b (rI y)‖ * (C * ht y ^ r) := mul_le_mul_of_nonneg_left (hVb y) (norm_nonneg _)
    _ = _ := by ring
theorem measurable_and_growth_of_isDecayAdmissible {W : ArchimedeanGL₃ K m → ℂ} (hW : IsDecayAdmissible W) (h : ArchimedeanGL₃ K m) : AEStronglyMeasurable (fun y => W (h * y)) ν ∧
    ∃ (C : ℝ) (r : ℕ), ∀ y, ‖W (h * y)‖ ≤ C * ht y ^ r := by
  obtain ⟨hm, ⟨C, r, hC⟩, -⟩ := hW
  refine ⟨(hm.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable, C * ht h ^ r, r, fun y => ?_⟩
  have c0 := ArchimedeanHeightBounds.C_nonneg hC
  calc ‖W (h * y)‖ ≤ C * ht (h * y) ^ r := hC _
    _ ≤ C * (ht h * ht y) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _) c0
    _ = _ := by rw [mul_pow]; ring
theorem root_core {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b) {W : ArchimedeanGL₃ K m → ℂ} (hW : IsDecayAdmissible W) (β κ x : ArchimedeanGL₃ K m)
    (X : (LL K m).g) (hX : X.1 * X.1 = 0) (lam : ℝ)
    (hU : ∀ s : ℝ, IsArchimedeanUnitriangular (β * (LL K m).ex X s * β⁻¹) ∧
      cb false (β * (LL K m).ex X s * β⁻¹) = Complex.exp (lam * s * Complex.I)) :
    RightConvolution₃ ν (fun y => (LL K m).dv ((LL K m).Ad (κ * x) X) 0 b (rI y)) W (β * κ * x) =
      -(lam * Complex.I) * RightConvolution₃ ν (fun y => b (rI y)) W (β * κ * x) := by
  obtain ⟨h1, C, r, h2⟩ := measurable_and_growth_of_isDecayAdmissible (ν := ν) hW (β * κ * x)
  refine garding_integration_by_parts hb _ h1 h2 lam fun s y => ?_
  rw [ex_Ad _ _ hX, ← (hU s).2, ← hW.2.2 _ (hU s).1]
  congr 1
  group
theorem root_bd {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b) {W : ArchimedeanGL₃ K m → ℂ} (hW : IsDecayAdmissible W) (β κ x : ArchimedeanGL₃ K m)
    (X : (LL K m).g) (hX : X.1 * X.1 = 0) (lam : ℝ)
    (hU : ∀ s : ℝ, IsArchimedeanUnitriangular (β * (LL K m).ex X s * β⁻¹) ∧
      cb false (β * (LL K m).ex X s * β⁻¹) = Complex.exp (lam * s * Complex.I)) {CB : ℝ}
    (hC : ∀ (Z : ArchimedeanMatrixAlgebra₂ K m) e, |(bs (K := K) (m := m)).repr Z e| ≤ CB * ‖Z‖) :
    |lam| * ‖RightConvolution₃ ν (fun y => b (rI y)) W (β * κ * x)‖ ≤
      CB * ‖((LL K m).Ad (κ * x) X).1‖ * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W (β * κ * x)‖ := by
  have h0 := root_core (ν := ν) hb hW β κ x X hX lam hU
  obtain ⟨h1, C, r, h2⟩ := measurable_and_growth_of_isDecayAdmissible (ν := ν) hW (β * κ * x)
  set Y := (LL K m).Ad (κ * x) X with hY
  have e : RightConvolution₃ ν (fun y => (LL K m).dv Y 0 b (rI y)) W (β * κ * x) =
      ∑ e, (((bs (K := K) (m := m)).repr Y.1 e : ℝ) : ℂ) * RightConvolution₃ ν (fun y => dE e b (rI y)) W (β * κ * x) := by
    simp only [RightConvolution₃, dv_eq_sum, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by ring)
    · intro e _
      exact ((rk_int (test_dE hb e) h1 h2).const_mul (((bs (K := K) (m := m)).repr Y.1 e : ℝ) : ℂ)).congr
        (.of_forall fun y => by
          show _ * (_ * _) = _ * _ * _
          ring_nf)
  rw [e] at h0
  have n1 : |lam| * ‖RightConvolution₃ ν (fun y => b (rI y)) W (β * κ * x)‖ =
      ‖-(lam * Complex.I) * RightConvolution₃ ν (fun y => b (rI y)) W (β * κ * x)‖ := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [n1, ← h0, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _ e) (norm_nonneg _)
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem step_of {a : ArchimedeanGL₃ K m → ℝ} (ha : ∀ g, 0 ≤ a g) (X : (LL K m).g) (hX : X.1 * X.1 = 0) {c Kb : ℝ} (c0 : 0 < c)
    (hs : ∀ g, ∃ (β κ : ArchimedeanGL₃ K m) (lam : ℝ), β * κ = g ∧ ht κ ≤ Kb ∧ c * a g ≤ |lam| ∧ ∀ s : ℝ, IsArchimedeanUnitriangular (β * (LL K m).ex X s * β⁻¹) ∧
      cb false (β * (LL K m).ex X s * β⁻¹) = Complex.exp (lam * s * Complex.I)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, (LL K m).Test b → ∀ W, IsDecayAdmissible W → ∀ g x, a g * ‖RightConvolution₃ ν (fun y => b (rI y)) W (g * x)‖ ≤
      C * ht x ^ 2 * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W (g * x)‖ := by
  obtain ⟨CB, cb0, hC⟩ := repr_bd (K := K) (m := m)
  have Kb1 : 1 ≤ Kb := by
    obtain ⟨β, κ, lam, -, h, -⟩ := hs 1
    exact (one_le_ht κ).trans h
  refine ⟨CB * ‖X.1‖ * Kb ^ 2 / c, by positivity, fun b hb W hW g x => ?_⟩
  obtain ⟨β, κ, lam, rfl, hk, hl, hU⟩ := hs g
  have key := root_bd (ν := ν) hb hW β κ x X hX lam hU hC
  have hy : ht (κ * x) ≤ Kb * ht x :=
    (ht_mul _ _).trans (mul_le_mul_of_nonneg_right hk (ht_pos x).le)
  have h1 : ‖rI (κ * x)‖ ≤ ht (κ * x) := by
    have := norm_nonneg (rI (κ * x)⁻¹)
    unfold ht; linarith
  have h2 : ‖rI (κ * x)⁻¹‖ ≤ ht (κ * x) := by
    have := norm_nonneg (rI (κ * x))
    unfold ht; linarith
  have hY : ‖((LL K m).Ad (κ * x) X).1‖ ≤ ‖X.1‖ * (Kb * ht x) ^ 2 := by
    show ‖rI (κ * x)⁻¹ * X.1 * rI (κ * x)‖ ≤ _
    calc _ ≤ ‖rI (κ * x)⁻¹‖ * ‖X.1‖ * ‖rI (κ * x)‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ht (κ * x) * ‖X.1‖ * ht (κ * x) := mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h1
          (norm_nonneg _) (mul_nonneg (ht_pos _).le (norm_nonneg _))
      _ = ‖X.1‖ * ht (κ * x) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le hy 2) (norm_nonneg _)
  set S := ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W (β * κ * x)‖ with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set R := ‖RightConvolution₃ ν (fun y => b (rI y)) W (β * κ * x)‖ with hR
  have R0 : 0 ≤ R := norm_nonneg _
  have h3 : c * a (β * κ) * R ≤ CB * (‖X.1‖ * (Kb * ht x) ^ 2) * S :=
    (mul_le_mul_of_nonneg_right hl R0).trans (key.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY cb0) S0))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ c0]
  nlinarith [h3]
section loc
variable {𝕜 : Type} [RCLike 𝕜]
theorem loc_uni (b : GL (Fin m) 𝕜) (hb : b.val.BlockTriangular id) (i j : Fin m) (hij : j.val = i.val + 1)
    (d : Fin m → ℝ) (hd : ∀ a, b.val a a = (d a : 𝕜)) (z : 𝕜) :
    (∀ p q, q ≤ p → (b.val * (1 + Matrix.single i j z) * (b⁻¹).val) p q = (1 : Matrix (Fin m) (Fin m) 𝕜) p q) ∧
    SymplecticTransfer.supA (b.val * (1 + Matrix.single i j z) * (b⁻¹).val) = z * ((d i / d j : ℝ) : 𝕜) := by
  obtain ⟨h1, h2⟩ := uni_conj b hb i j hij z
  refine ⟨h1, h2.trans ?_⟩
  rw [hd, hd]; push_cast; rfl
end loc
def RealPlaceMatrixUnit (w : RP K) (i j : Fin m) : (LL K m).g := ⟨(Pi.single w (Matrix.single i j 1), 0), trivial⟩
def ComplexPlaceMatrixUnit (w : CP K) (i j : Fin m) : (LL K m).g := ⟨(0, Pi.single w (Matrix.single i j 1)), trivial⟩
theorem XR_mul_self_eq_zero (w : RP K) {i j : Fin m} (h : i ≠ j) : (RealPlaceMatrixUnit w i j).1 * (RealPlaceMatrixUnit w i j).1 = 0 := by
  refine Prod.ext (funext fun v => ?_) (by simp [RealPlaceMatrixUnit])
  by_cases e : v = w
  · subst e; simp [RealPlaceMatrixUnit, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  · simp [RealPlaceMatrixUnit, e]
theorem XC_mul_self_eq_zero (w : CP K) {i j : Fin m} (h : i ≠ j) : (ComplexPlaceMatrixUnit w i j).1 * (ComplexPlaceMatrixUnit w i j).1 = 0 := by
  refine Prod.ext (by simp [ComplexPlaceMatrixUnit]) (funext fun v => ?_)
  by_cases e : v = w
  · subst e; simp [ComplexPlaceMatrixUnit, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  · simp [ComplexPlaceMatrixUnit, e]
theorem u_val (β : ArchimedeanGL₃ K m) (X : (LL K m).g) (hX : X.1 * X.1 = 0) (s : ℝ) :
    rI (β * (LL K m).ex X s * β⁻¹) = rI β * (1 + s • X.1) * rI β⁻¹ := by
  rw [map_mul, map_mul, r_ex_sq _ hX]
theorem u1 (β : ArchimedeanGL₃ K m) (X : (LL K m).g) (hX : X.1 * X.1 = 0) (s : ℝ) (v : RP K) :
    ((β * (LL K m).ex X s * β⁻¹).1 v).val = (β.1 v).val * (1 + s • X.1.1 v) * ((β.1 v)⁻¹).val :=
  congrArg (fun A : ArchimedeanMatrixAlgebra₂ K m => A.1 v) (u_val β X hX s)
theorem u2 (β : ArchimedeanGL₃ K m) (X : (LL K m).g) (hX : X.1 * X.1 = 0) (s : ℝ) (v : CP K) :
    ((β * (LL K m).ex X s * β⁻¹).2 v).val = (β.2 v).val * (1 + s • X.1.2 v) * ((β.2 v)⁻¹).val :=
  congrArg (fun A : ArchimedeanMatrixAlgebra₂ K m => A.2 v) (u_val β X hX s)
theorem cj (x : ℝ) : conj ((Circle.exp x : Circle) : ℂ) = Complex.exp ((-x : ℝ) * Complex.I) := by
  rw [Circle.coe_exp, ← Complex.exp_conj]
  simp
theorem cb_conj_exp_realPlaceMatrixUnit (β : ArchimedeanGL₃ K m) (w : RP K) {i j : Fin m} (hij : j.val = i.val + 1) (d : Fin m → ℝ)
    (hup : (β.1 w).val.BlockTriangular id) (hd : ∀ a, (β.1 w).val a a = d a) (hne : i ≠ j) (s : ℝ) :
    IsArchimedeanUnitriangular (β * (LL K m).ex (RealPlaceMatrixUnit w i j) s * β⁻¹) ∧ cb false (β * (LL K m).ex (RealPlaceMatrixUnit w i j) s * β⁻¹) =
      Complex.exp ((-(2 * Real.pi * (d i / d j)) : ℝ) * s * Complex.I) := by
  set u := β * (LL K m).ex (RealPlaceMatrixUnit w i j) s * β⁻¹ with hu
  have hX := XR_mul_self_eq_zero (K := K) w hne
  have A : ∀ v, v ≠ w → (u.1 v).val = 1 := fun v hv => by
    rw [hu, u1 _ _ hX]
    simp only [RealPlaceMatrixUnit, Pi.single_eq_of_ne hv, smul_zero, add_zero, mul_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have Bc : ∀ v, (u.2 v).val = 1 := fun v => by
    rw [hu, u2 _ _ hX]
    simp only [RealPlaceMatrixUnit, Pi.zero_apply, Prod.snd_zero, smul_zero, add_zero, mul_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have Cw : (u.1 w).val = (β.1 w).val * (1 + Matrix.single i j s) * ((β.1 w)⁻¹).val := by
    rw [hu, u1 _ _ hX]
    simp [RealPlaceMatrixUnit, Matrix.smul_single]
  obtain ⟨p1, p2⟩ := loc_uni (β.1 w) hup i j hij d hd s
  refine ⟨⟨fun v p q h => ?_, fun v p q h => by rw [Bc]⟩, ?_⟩
  · by_cases e : v = w
    · subst e; rw [Cw]; exact p1 p q h
    · rw [A v e]
  · have e1 : ∑ v, SymplecticTransfer.supA (u.1 v).val = s * (d i / d j) := by
      rw [Finset.sum_eq_single w (fun v _ hv => by rw [A v hv]; simp) (by simp), Cw, p2]
      simp
    have e2 : ∑ v, 2 * (SymplecticTransfer.supA (u.2 v).val).re = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [Bc]; simp
    simp only [cb, Bool.false_eq_true, if_false, LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter, e1, e2, add_zero]
    rw [cj]
    congr 1
    push_cast
    ring
theorem cb_conj_exp_XC (β : ArchimedeanGL₃ K m) (w : CP K) {i j : Fin m} (hij : j.val = i.val + 1) (d : Fin m → ℝ)
    (hup : (β.2 w).val.BlockTriangular id) (hd : ∀ a, (β.2 w).val a a = d a) (hne : i ≠ j) (s : ℝ) :
    IsArchimedeanUnitriangular (β * (LL K m).ex (ComplexPlaceMatrixUnit w i j) s * β⁻¹) ∧ cb false (β * (LL K m).ex (ComplexPlaceMatrixUnit w i j) s * β⁻¹) =
      Complex.exp ((-(4 * Real.pi * (d i / d j)) : ℝ) * s * Complex.I) := by
  set u := β * (LL K m).ex (ComplexPlaceMatrixUnit w i j) s * β⁻¹ with hu
  have hX := XC_mul_self_eq_zero (K := K) w hne
  have A : ∀ v, v ≠ w → (u.2 v).val = 1 := fun v hv => by
    rw [hu, u2 _ _ hX]
    simp only [ComplexPlaceMatrixUnit, Pi.single_eq_of_ne hv, smul_zero, add_zero, mul_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have Bc : ∀ v, (u.1 v).val = 1 := fun v => by
    rw [hu, u1 _ _ hX]
    simp only [ComplexPlaceMatrixUnit, Pi.zero_apply, Prod.fst_zero, smul_zero, add_zero, mul_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have Cw : (u.2 w).val = (β.2 w).val * (1 + Matrix.single i j (s : ℂ)) * ((β.2 w)⁻¹).val := by
    rw [hu, u2 _ _ hX]
    simp [ComplexPlaceMatrixUnit, Matrix.smul_single]
  obtain ⟨p1, p2⟩ := loc_uni (β.2 w) hup i j hij d hd (s : ℂ)
  refine ⟨⟨fun v p q h => by rw [Bc], fun v p q h => ?_⟩, ?_⟩
  · by_cases e : v = w
    · subst e; rw [Cw]; exact p1 p q h
    · rw [A v e]
  · have e1 : ∑ v, 2 * (SymplecticTransfer.supA (u.2 v).val).re = 2 * (s * (d i / d j)) := by
      rw [Finset.sum_eq_single w (fun v _ hv => by rw [A v hv]; simp) (by simp), Cw, p2]
      simp [← Complex.ofReal_mul, -Complex.ofReal_div]
    have e2 : ∑ v, SymplecticTransfer.supA (u.1 v).val = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [Bc]; simp
    simp only [cb, Bool.false_eq_true, if_false, LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter, e1, e2, zero_add]
    rw [cj]
    congr 1
    push_cast
    ring
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
section
variable (ν : Measure (ArchimedeanGL₃ K m)) {I : Type} (Wf : I → ArchimedeanGL₃ K m → ℂ) (Φ : I → ArchimedeanGL₃ K m → ℝ) (X : Set (ArchimedeanGL₃ K m))
def Sg (T : ArchimedeanGL₃ K m → ℝ) : Prop := ∀ b, (LL K m).Test b → ∃ (C : ℝ) (B : ℕ), ∀ i, ∀ x ∈ X, ∀ g,
  ‖RightConvolution₃ ν (fun y => b (rI y)) (Wf i) (g * x)‖ * T g ≤ C * ht x ^ B * Φ i g
def IsBoundMultiplier (a : ArchimedeanGL₃ K m → ℝ) : Prop := (∀ g, 0 ≤ a g) ∧
  ∀ T, (∀ g, 0 ≤ T g) → Sg ν Wf Φ X T → Sg ν Wf Φ X fun g => T g * a g
variable {ν Wf Φ X}
theorem mu_one : IsBoundMultiplier ν Wf Φ X fun _ => 1 := ⟨fun _ => zero_le_one, fun T _ h => by simpa using h⟩
theorem mu_mul {a a' : ArchimedeanGL₃ K m → ℝ} (h : IsBoundMultiplier ν Wf Φ X a) (h' : IsBoundMultiplier ν Wf Φ X a') : IsBoundMultiplier ν Wf Φ X fun g => a g * a' g :=
  ⟨fun g => mul_nonneg (h.1 g) (h'.1 g), fun T hT hS => by
    have := h'.2 _ (fun g => mul_nonneg (hT g) (h.1 g)) (h.2 T hT hS)
    simpa only [mul_assoc] using this⟩
theorem mu_prod {ι : Type*} (s : Finset ι) {F : ι → ArchimedeanGL₃ K m → ℝ} (h : ∀ i ∈ s, IsBoundMultiplier ν Wf Φ X (F i)) :
    IsBoundMultiplier ν Wf Φ X fun g => ∏ i ∈ s, F i g := by
  induction s using Finset.induction_on with
  | empty => simpa using mu_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact mu_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem mu_pow {a : ArchimedeanGL₃ K m → ℝ} (h : IsBoundMultiplier ν Wf Φ X a) (N : ℕ) : IsBoundMultiplier ν Wf Φ X fun g => a g ^ N := by
  induction N with
  | zero => simpa using mu_one
  | succ N ih => simp only [pow_succ]; exact mu_mul ih h
theorem mu_step [ν.IsHaarMeasure] (hW : ∀ i, IsDecayAdmissible (Wf i)) (hΦ : ∀ i g, 0 ≤ Φ i g) {a : ArchimedeanGL₃ K m → ℝ} (ha : ∀ g, 0 ≤ a g)
    (hs : ∃ C : ℝ, 0 ≤ C ∧ ∀ b, (LL K m).Test b → ∀ W, IsDecayAdmissible W → ∀ g x, a g * ‖RightConvolution₃ ν (fun y => b (rI y)) W (g * x)‖ ≤
      C * ht x ^ 2 * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W (g * x)‖) : IsBoundMultiplier ν Wf Φ X fun g => 1 + a g := by
  refine ⟨fun g => add_nonneg zero_le_one (ha g), fun T hT hS b hb => ?_⟩
  obtain ⟨C, c0, hC⟩ := hs
  obtain ⟨C₀, B₀, h₀⟩ := hS b hb
  choose Ce Be he using fun e => hS (dE e b) (test_dE hb e)
  set B := B₀ + (2 + ∑ e, Be e) with hB
  refine ⟨|C₀| + C * ∑ e, |Ce e|, B, fun i x hx g => ?_⟩
  set Hb := ht x ^ B
  set P := Φ i g
  have P0 : 0 ≤ P := hΦ i g
  have h1 : 1 ≤ ht x := one_le_ht x
  have Hb0 : 0 ≤ Hb := pow_nonneg (ht_pos _).le _
  set R := ‖RightConvolution₃ ν (fun y => b (rI y)) (Wf i) (g * x)‖
  have t1 : R * T g ≤ |C₀| * Hb * P := (h₀ i x hx g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg (ht_pos _).le _) (abs_nonneg _)) P0)
  have t2 : ∀ e, ht x ^ 2 * (‖RightConvolution₃ ν (fun y => dE e b (rI y)) (Wf i) (g * x)‖ * T g) ≤ |Ce e| * Hb * P := fun e => by
    have a1 := he e i x hx g
    have a2 : Be e ≤ ∑ e, Be e := Finset.single_le_sum (f := Be) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    calc _ ≤ ht x ^ 2 * (|Ce e| * ht x ^ Be e * P) := mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (ht_pos _).le _)) P0)) (pow_nonneg (ht_pos _).le _)
      _ = |Ce e| * ht x ^ (2 + Be e) * P := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (abs_nonneg _)) P0
  have t3 := hC b hb (Wf i) (hW i) g x
  have t4 : T g * (a g * R) ≤ C * ∑ e, |Ce e| * Hb * P := by
    calc T g * (a g * R) ≤ T g * (C * ht x ^ 2 * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) (Wf i) (g * x)‖) :=
          mul_le_mul_of_nonneg_left t3 (hT g)
      _ = C * ∑ e, ht x ^ 2 * (‖RightConvolution₃ ν (fun y => dE e b (rI y)) (Wf i) (g * x)‖ * T g) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => t2 e) c0
  calc R * (T g * (1 + a g)) = R * T g + T g * (a g * R) := by ring
    _ ≤ |C₀| * Hb * P + C * ∑ e, |Ce e| * Hb * P := add_le_add t1 t4
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
end
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem stR (w : RP K) {i j : Fin m} (hij : j.val = i.val + 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b, (LL K m).Test b → ∀ W, IsDecayAdmissible W → ∀ g x,
    (LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j) * ‖RightConvolution₃ ν (fun y => b (rI y)) W (g * x)‖ ≤
      C * ht x ^ 2 * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W (g * x)‖ := by
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  obtain ⟨Kb, hKb⟩ := ArchimedeanHeightBounds.exists_ht_kI_bound (K := K) (m := m)
  refine step_of (a := fun g => LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j)
    (fun g => div_nonneg (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le) (RealPlaceMatrixUnit w i j) (XR_mul_self_eq_zero w hne)
    (c := 2 * Real.pi) (Kb := Kb) (by positivity) fun g => ?_
  obtain ⟨bb, k, hk, hup, e, hd⟩ := LocalHarmonicAnalysis.Lr.B.exists_iwasawa_diag_eq_dI (g.1 w)
  set κ : ArchimedeanGL₃ K m := kI (Function.update 1 w ⟨k, hk⟩, 1) with hκ
  have κw : κ.1 w = k := by simp [hκ, kI]
  have hβ : (g * κ⁻¹).1 w = bb := by
    show g.1 w * (κ.1 w)⁻¹ = bb
    rw [κw, e]; simp
  refine ⟨g * κ⁻¹, κ, -(2 * Real.pi * (LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j)), by simp, hKb _, ?_, fun s => ?_⟩
  · rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity)
      (div_nonneg (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le))]
  · refine cb_conj_exp_realPlaceMatrixUnit _ w hij (fun a => LocalHarmonicAnalysis.Lr.dI (g.1 w) a) (by rw [hβ]; exact hup) (fun a => ?_) hne s
    rw [hβ, hd]; rfl
theorem stC (w : CP K) {i j : Fin m} (hij : j.val = i.val + 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b, (LL K m).Test b → ∀ W, IsDecayAdmissible W → ∀ g x,
    (LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j) * ‖RightConvolution₃ ν (fun y => b (rI y)) W (g * x)‖ ≤
      C * ht x ^ 2 * ∑ e, ‖RightConvolution₃ ν (fun y => dE e b (rI y)) W (g * x)‖ := by
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  obtain ⟨Kb, hKb⟩ := ArchimedeanHeightBounds.exists_ht_kI_bound (K := K) (m := m)
  refine step_of (a := fun g => LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j)
    (fun g => div_nonneg (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le) (ComplexPlaceMatrixUnit w i j) (XC_mul_self_eq_zero w hne)
    (c := 4 * Real.pi) (Kb := Kb) (by positivity) fun g => ?_
  obtain ⟨bb, k, hk, hup, e, hd⟩ := LocalHarmonicAnalysis.Lr.B.exists_iwasawa_diag_eq_dI (g.2 w)
  set κ : ArchimedeanGL₃ K m := kI (1, Function.update 1 w ⟨k, hk⟩) with hκ
  have κw : κ.2 w = k := by simp [hκ, kI]
  have hβ : (g * κ⁻¹).2 w = bb := by
    show g.2 w * (κ.2 w)⁻¹ = bb
    rw [κw, e]; simp
  refine ⟨g * κ⁻¹, κ, -(4 * Real.pi * (LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j)), by simp, hKb _, ?_, fun s => ?_⟩
  · rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity)
      (div_nonneg (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le))]
  · refine cb_conj_exp_XC _ w hij (fun a => LocalHarmonicAnalysis.Lr.dI (g.2 w) a) (by rw [hβ]; exact hup) (fun a => ?_) hne s
    rw [hβ, hd]; rfl
theorem isBoundMultiplier_rts {I : Type} {Wf : I → ArchimedeanGL₃ K m → ℂ} {Φ : I → ArchimedeanGL₃ K m → ℝ} {X : Set (ArchimedeanGL₃ K m)} (hW : ∀ i, IsDecayAdmissible (Wf i))
    (hΦ : ∀ i g, 0 ≤ Φ i g) : IsBoundMultiplier ν Wf Φ X simpleRootProduct := by
  have : simpleRootProduct = fun g : ArchimedeanGL₃ K m => ∏ i : Fin m, ∏ j : Fin m, if j.val = i.val + 1 then
    (∏ w, (1 + LocalHarmonicAnalysis.Lr.dI (g.1 w) i / LocalHarmonicAnalysis.Lr.dI (g.1 w) j)) * ∏ w, (1 + LocalHarmonicAnalysis.Lr.dI (g.2 w) i / LocalHarmonicAnalysis.Lr.dI (g.2 w) j) else 1 := rfl
  rw [this]
  refine mu_prod _ fun i _ => mu_prod _ fun j _ => ?_
  by_cases h : j.val = i.val + 1
  · simp only [if_pos h]
    exact mu_mul (mu_prod _ fun w _ => mu_step hW hΦ (fun g => div_nonneg (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le)
      (stR w h)) (mu_prod _ fun w _ => mu_step hW hΦ (fun g => div_nonneg (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _).le)
      (stC w h))
  · simp only [if_neg h]
    exact mu_one
theorem sg_rts_pow {I : Type} {Wf : I → ArchimedeanGL₃ K m → ℂ} {Φ : I → ArchimedeanGL₃ K m → ℝ} {X : Set (ArchimedeanGL₃ K m)} (hW : ∀ i, IsDecayAdmissible (Wf i))
    (hΦ : ∀ i g, 0 ≤ Φ i g) (h : Sg ν Wf Φ X fun _ => 1) (N : ℕ) : Sg ν Wf Φ X fun g => simpleRootProduct g ^ N := by
  have := (mu_pow (isBoundMultiplier_rts (ν := ν) (X := X) hW hΦ) N).2 _ (fun _ => zero_le_one) h
  simpa using this
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
section rot
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B HolomorphicParameterIntegrals
variable {a b : Fin m} {θ : ℝ} {r : GL (Fin m) ℝ}
theorem rot_K (hab : a ≠ b) (hr : IsRot a b θ r) : r ∈ MaximalCompactGL ℝ m := by
  refine AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 ?_
  have h2 : AutomorphicRepresentationsGL.Loc.rot a b (-θ) = (AutomorphicRepresentationsGL.Loc.rot a b θ)ᵀ := by
    simp only [AutomorphicRepresentationsGL.Loc.rot, Real.cos_neg, Real.sin_neg, transpose_add, transpose_smul, transpose_sub, transpose_one,
      transpose_single]; module
  rw [AutomorphicRepresentationsGL.Loc.rot_val hab hr, conjTranspose_eq_transpose_of_trivial, ← h2, AutomorphicRepresentationsGL.Loc.rot_mul hab, neg_add_cancel, AutomorphicRepresentationsGL.Loc.rot_zero]
theorem rot_P (hab : b.val = a.val + 1) (hr : IsRot a b θ r) {t : ℕ} (ht : t ≠ b.val) : MemMaximalParabolic t r := fun p q hq hp => by
  have n1 : ¬(p = a ∧ q = b) := by rintro ⟨rfl, rfl⟩; omega
  have n2 : ¬(p = b ∧ q = a) := by rintro ⟨rfl, rfl⟩; omega
  have n3 : p ≠ q := by rintro rfl; omega
  rw [hr p q, if_neg n1, if_neg n2, if_neg n3]
theorem Dl_rotation_mul (hab : b.val = a.val + 1) (hr : IsRot a b θ r) {t : ℕ} (ht : t ≠ b.val) (g : G ℝ m) :
    RowExteriorNorm t (r * g) = RowExteriorNorm t g := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  have h1 := Dl_mul_of_memMaximalParabolic (rot_P hab hr ht) g
  have h2 := Dl_mul_of_memMaximalParabolic (rot_P hab hr ht) (1 : G ℝ m)
  rw [mul_one, Dl_eq_one_of_mem_KK t (rot_K hne hr), Dl_eq_one_of_mem_KK t (one_mem _), mul_one] at h2
  rw [h1, ← h2, one_mul]
theorem pe_rotation_mul {s : Fin m → ℂ} (hab : b.val = a.val + 1) (hs : s a = s b) (hr : IsRot a b θ r) (g : G ℝ m) :
    pe s (r * g) = pe s g := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  have h1 : ∀ c : Fin m, c ≠ a → c ≠ b → dI (r * g) c = dI g c := fun c ca cb => by
    have c1 : c.val ≠ b.val := fun e => cb (Fin.ext e)
    have c2 : c.val + 1 ≠ b.val := fun e => ca (Fin.ext (by omega))
    have e1 := rowExteriorNorm_eq_mul_succ c (r * g)
    rw [Dl_rotation_mul hab hr c1, Dl_rotation_mul hab hr c2, rowExteriorNorm_eq_mul_succ c g] at e1
    exact (mul_right_cancel₀ (zero_lt_rowExteriorNorm _ g).ne' e1).symm
  have h2 : dI (r * g) a * dI (r * g) b = dI g a * dI g b := by
    have e1 := rowExteriorNorm_eq_mul_succ a (r * g)
    have e2 := rowExteriorNorm_eq_mul_succ a g
    have e3 := rowExteriorNorm_eq_mul_succ b (r * g)
    have e4 := rowExteriorNorm_eq_mul_succ b g
    rw [← hab] at e1 e2
    rw [e3, Dl_rotation_mul hab hr (t := a.val) (by omega), e2, e4, Dl_rotation_mul hab hr (t := b.val + 1) (by omega), ← mul_assoc,
      ← mul_assoc] at e1
    exact (mul_right_cancel₀ (zero_lt_rowExteriorNorm _ g).ne' e1).symm
  unfold pe
  have key : ∀ h : G ℝ m, ∏ c, (dI h c : ℂ) ^ ((dk ℝ : ℂ) * s c) =
      (((dI h a * dI h b : ℝ) : ℂ) ^ ((dk ℝ : ℂ) * s a)) *
        ∏ c ∈ (Finset.univ.erase a).erase b, (dI h c : ℂ) ^ ((dk ℝ : ℂ) * s c) := fun h => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ b⟩), ← mul_assoc,
      ← hs, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (iwasawaDiag_pos h a).le (iwasawaDiag_pos h b).le]
  rw [key, key, h2]
  congr 1
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [h1 c (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)]
theorem jR_fst_eq_mulSingle (w : RP K) (x : GL (Fin m) ℝ) : ((jR w x : G K m).1) = (Pi.mulSingle w x, 1) := rfl
theorem Ph_jR_rotation_mul {d : Par K m} (w : RP K) (hab : b.val = a.val + 1) (hs : d.1 w a = d.1 w b) (hr : IsRot a b θ r)
    (g : ArchimedeanGL₃ K m) : HolomorphicParameterIntegrals.ArchimedeanSphericalPower d ((jR w r : G K m).1 * g) = HolomorphicParameterIntegrals.ArchimedeanSphericalPower d g := by
  unfold HolomorphicParameterIntegrals.ArchimedeanSphericalPower
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases e : v = w
    · subst e
      simp only [jR_fst_eq_mulSingle, Prod.fst_mul, Pi.mul_apply, Pi.mulSingle_eq_same]
      exact pe_rotation_mul hab hs hr _
    · simp [jR_fst_eq_mulSingle, e]
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp [jR_fst_eq_mulSingle]
end rot
theorem blk_twist {k : RP K → Fin m → ℕ} {f : ArchimedeanGL₃ K m → ℂ} {d : Par K m} (hb : Blk k f)
    (hd : ∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → d.1 w i = d.1 w j) : Blk k fun g => f g * HolomorphicParameterIntegrals.ArchimedeanSphericalPower d g := by
  intro w i j hk hij r hr p g hp
  have e : ∀ θ : ℝ, f ((jR w (r θ)).1 * g) * HolomorphicParameterIntegrals.ArchimedeanSphericalPower d ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) =
      HolomorphicParameterIntegrals.ArchimedeanSphericalPower d g * (f ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I))) := fun θ => by
    rw [Ph_jR_rotation_mul w hij (hd w i j hk hij) (hr θ)]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, hb w i j hk hij r hr p g hp, mul_zero]
theorem r_cont {a b : Fin m} (hab : a ≠ b) {r : ℝ → GL (Fin m) ℝ} (hr : ∀ θ, IsRot a b θ (r θ)) : Continuous r := by
  refine LocalHarmonicAnalysis.NumberFieldFlath.val_emb.continuous_iff.2 ?_
  have : (Units.val ∘ r) = fun θ => AutomorphicRepresentationsGL.Loc.rot a b θ := funext fun θ => AutomorphicRepresentationsGL.Loc.rot_val hab (hr θ)
  rw [this]
  unfold AutomorphicRepresentationsGL.Loc.rot
  fun_prop
theorem continuous_jR₂ (w : RP K) : Continuous fun x : GL (Fin m) ℝ => ((jR w x : G K m).1 : ArchimedeanGL₃ K m) := by
  simp only [jR_fst_eq_mulSingle]
  refine Continuous.prodMk (continuous_pi fun v => ?_) continuous_const
  by_cases e : v = w
  · subst e; simp only [Pi.mulSingle_eq_same]; exact continuous_id'
  · simpa [e] using continuous_const
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem blk_rk {k : RP K → Fin m → ℕ} {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) (hb : Blk k f) {a : ArchimedeanMatrixAlgebra₂ K m → ℂ}
    (ha : (LL K m).Test a) : Blk k (RightConvolution₃ ν (fun x => a (rI x)) f) := by
  intro w i j hk hij r hr p g hp
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  have rc := r_cont hne hr
  have tp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set E : ℝ → ℂ := fun θ => Complex.exp (-(p * θ * Complex.I)) with hE
  have Ec : Continuous E := by fun_prop
  have En : ∀ θ, ‖E θ‖ = 1 := fun θ => by
    rw [hE]; simp only [Complex.norm_exp]; simp
  have ac : Continuous fun x : ArchimedeanGL₃ K m => a (rI x) := ha.cont
  have hS : IsCompact (tsupport fun x : ArchimedeanGL₃ K m => a (rI x)) := ha.2
  have hKc : IsCompact ((LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ m : Set (GL (Fin m) ℝ)) ×ˢ tsupport fun x : ArchimedeanGL₃ K m => a (rI x)) :=
    AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact.prod hS
  have cG : Continuous fun q : GL (Fin m) ℝ × ArchimedeanGL₃ K m => f ((jR w q.1 : G K m).1 * g * q.2) :=
    hf.comp ((((continuous_jR₂ w).comp continuous_fst).mul continuous_const).mul continuous_snd)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn cG.continuousOn
  set H : ℝ × ArchimedeanGL₃ K m → ℂ := fun q => a (rI q.2) * f ((jR w (r q.1) : G K m).1 * g * q.2) * E q.1 with hH
  have Hc : Continuous H := (((ac.comp continuous_snd)).mul (cG.comp ((rc.comp continuous_fst).prodMk continuous_snd))).mul
    (Ec.comp continuous_fst)
  have Hi : Integrable H ((volume.restrict (Ioc 0 (2 * Real.pi))).prod ν) := by
    refine (((integrable_const (1 : ℝ)).mul_prod (ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha 0).2).mul_const M).mono'
      Hc.aestronglyMeasurable (.of_forall fun q => ?_)
    simp only [hH, norm_mul, En, mul_one, pow_zero, one_mul]
    by_cases e : q.2 ∈ tsupport fun x : ArchimedeanGL₃ K m => a (rI x)
    · have h3 : ‖f ((jR w (r q.1) : G K m).1 * g * q.2)‖ ≤ M :=
        hM (r q.1, q.2) (Set.mk_mem_prod (rot_K hne (hr q.1)) e)
      exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport (f := fun x : ArchimedeanGL₃ K m => a (rI x)) e]; simp
  have e1 : ∀ θ : ℝ, RightConvolution₃ ν (fun x => a (rI x)) f ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) =
      ∫ x, H (θ, x) ∂ν := fun θ => by
    simp only [RightConvolution₃, hH, hE]
    rw [← integral_mul_const]
  simp only [e1]
  rw [intervalIntegral.integral_of_le tp, integral_integral_swap Hi]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have := hb w i j hk hij r hr p (g * x) hp
  rw [intervalIntegral.integral_of_le tp] at this
  show ∫ θ in Ioc 0 (2 * Real.pi), H (θ, x) = 0
  simp only [hH, mul_assoc]
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ this
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem ev_le {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (x : X) : ∀ᶠ y in 𝓝 x, f y ≤ f x + 1 :=
  (hf.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
structure Fa (F : Par K m → ArchimedeanGL₃ K m → ℂ) : Prop where
  hol : ∀ g, Differentiable ℂ fun μ => F μ g
  cont : Continuous (Function.uncurry F)
  bd : ∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖F μ g‖ ≤ C * ht g ^ r
def IsRapidDecayKernel (ν : Measure (ArchimedeanGL₃ K m)) (κ : ArchimedeanGL₃ K m → ℂ) : Prop :=
  AEStronglyMeasurable κ ν ∧ ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) ν
theorem Fa.c1 {F : Par K m → ArchimedeanGL₃ K m → ℂ} (h : Fa F) (μ : Par K m) : Continuous (F μ) :=
  h.cont.comp (continuous_const.prodMk continuous_id)
theorem Fa.b1 {F : Par K m → ArchimedeanGL₃ K m → ℂ} (h : Fa F) (μ : Par K m) : ∃ (C : ℝ) (r : ℕ), ∀ g, ‖F μ g‖ ≤ C * ht g ^ r := by
  obtain ⟨C, r, hC⟩ := h.bd ‖μ‖
  exact ⟨C, r, hC μ le_rfl⟩
theorem isRapidDecayKernel_of_test {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {a : ArchimedeanMatrixAlgebra₂ K m → ℂ} (ha : (LL K m).Test a) :
    IsRapidDecayKernel ν fun x => a (rI x) := ⟨(ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha 0).1, fun r => (ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha r).2⟩
open HolomorphicParameterIntegrals in
theorem fa_section_mul_Ph {e l} {μ₀ : Par K m} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect e l μ₀ f) : Fa fun μ g => f g * ArchimedeanSphericalPower (μ - μ₀) g := by
  refine ⟨fun g => ?_, ?_, fun R => ?_⟩
  · exact (differentiable_const _).mul ((differentiable_Ph g).comp (differentiable_id.sub_const μ₀))
  · exact (hf.1.comp continuous_snd).mul (continuous_archimedeanIwasawaPower_comp (continuous_fst.sub continuous_const) continuous_snd)
  · obtain ⟨B, N₀, B0, hB⟩ := sect_bd hf
    obtain ⟨C, C1, hC⟩ := exists_ok_mul_ht (K := K) (m := m)
    set N := ⌈2 * (R + ‖μ₀‖)⌉₊ with hN
    have hN' : 2 * (R + ‖μ₀‖) ≤ N := Nat.le_ceil _
    refine ⟨B * C ^ (N₀ + TotalPlaceExponent K m N), N₀ + TotalPlaceExponent K m N, fun μ hμ g => ?_⟩
    have T1 : 1 ≤ C * ht g := by nlinarith [one_le_ht g]
    have a := hB _ g T1 (hC g)
    have b : ‖ArchimedeanSphericalPower (μ - μ₀) g‖ ≤ (C * ht g) ^ TotalPlaceExponent K m N := norm_archimedeanIwasawaPower_le T1 (hC g) (by
      have := norm_sub_le μ μ₀
      linarith)
    rw [norm_mul]
    calc _ ≤ (B * (C * ht g) ^ N₀) * (C * ht g) ^ TotalPlaceExponent K m N := mul_le_mul a b (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add, mul_pow, mul_assoc]
open HolomorphicParameterIntegrals in
theorem sect_mul_Ph {e l} {μ₀ : Par K m} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect e l μ₀ f) (μ : Par K m) :
    Sect e l μ fun g => f g * ArchimedeanSphericalPower (μ - μ₀) g := by
  refine ⟨hf.1.mul (continuous_archimedeanIwasawaPower_comp continuous_const continuous_id), fun b g hb => ?_⟩
  have := borelCharacter_add e l μ₀ (μ - μ₀) hb
  rw [add_sub_cancel] at this
  simp only
  rw [hf.2 b g hb, archimedeanIwasawaPower_borel_mul _ hb, this]
  ring
theorem fa_right_translate {F : Par K m → ArchimedeanGL₃ K m → ℂ} (h : Fa F) (x : ArchimedeanGL₃ K m) : Fa fun μ g => F μ (g * x) := by
  refine ⟨fun g => h.hol _, h.cont.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const)), fun R => ?_⟩
  obtain ⟨C, r, hC⟩ := h.bd R
  refine ⟨C * ht x ^ r, r, fun μ hμ g => ?_⟩
  have c0 := ArchimedeanHeightBounds.C_nonneg (hC μ hμ)
  calc ‖F μ (g * x)‖ ≤ C * ht (g * x) ^ r := hC μ hμ _
    _ ≤ C * (ht g * ht x) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _) c0
    _ = _ := by rw [mul_pow]; ring
variable {ν : Measure (ArchimedeanGL₃ K m)} [SFinite ν]
theorem isHolomorphicPolyGrowthFamily_Rk {F : Par K m → ArchimedeanGL₃ K m → ℂ} (h : Fa F) {κ : ArchimedeanGL₃ K m → ℂ} (hκ : IsRapidDecayKernel ν κ) : Fa fun μ => RightConvolution₃ ν κ (F μ) := by
  refine ⟨fun g => ?_, ?_, fun R => ?_⟩
  · have := ArchimedeanWhittakerTheory.holInt (ν := ν) isOpen_univ (fun μ x => κ x * F μ (g * x))
      (.of_forall fun x => ((h.hol _).const_mul _).differentiableOn)
      (fun μ _ => hκ.1.mul ((h.c1 μ).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      fun μ₀ _ => by
        obtain ⟨C, r, hC⟩ := h.bd (‖μ₀‖ + 1)
        exact ⟨_, Metric.ball_mem_nhds μ₀ one_pos, fun x => (C * ht g ^ r) * (‖κ x‖ * ht x ^ r),
          (hκ.2 r).const_mul _, .of_forall fun x μ hμ => ArchimedeanHeightBounds.bd_mul (hC μ (ArchimedeanHeightBounds.norm_ball hμ)) g x⟩
    exact fun μ => this.differentiableAt (isOpen_univ.mem_nhds (mem_univ μ))
  · refine continuous_iff_continuousAt.2 fun p₀ => ?_
    obtain ⟨μ₀, g₀⟩ := p₀
    obtain ⟨C, r, hC⟩ := h.bd (‖μ₀‖ + 1)
    have ev1 : ∀ᶠ p : Par K m × ArchimedeanGL₃ K m in 𝓝 (μ₀, g₀), ‖p.1‖ ≤ ‖μ₀‖ + 1 :=
      ev_le (f := fun p : Par K m × ArchimedeanGL₃ K m => ‖p.1‖) continuous_fst.norm (μ₀, g₀)
    have ev2 : ∀ᶠ p : Par K m × ArchimedeanGL₃ K m in 𝓝 (μ₀, g₀), ht p.2 ≤ ht g₀ + 1 :=
      ev_le (f := fun p : Par K m × ArchimedeanGL₃ K m => ht p.2) (ht_cont.comp continuous_snd) (μ₀, g₀)
    show ContinuousAt (fun p : Par K m × ArchimedeanGL₃ K m => ∫ x, κ x * F p.1 (p.2 * x) ∂ν) (μ₀, g₀)
    refine continuousAt_of_dominated (bound := fun x => C * (ht g₀ + 1) ^ r * (‖κ x‖ * ht x ^ r))
      (.of_forall fun p => hκ.1.mul ((h.c1 p.1).comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
      ((hκ.2 r).const_mul _) (.of_forall fun x => (continuous_const.mul (h.cont.comp
        (continuous_fst.prodMk (continuous_snd.mul continuous_const)))).continuousAt)
    filter_upwards [ev1, ev2] with p h1 h2
    refine .of_forall fun x => (ArchimedeanHeightBounds.bd_mul (hC p.1 h1) p.2 x).trans ?_
    have c0 := ArchimedeanHeightBounds.C_nonneg (hC p.1 h1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le h2 r) c0)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (ht_pos x).le r))
  · obtain ⟨C, r, hC⟩ := h.bd R
    refine ⟨C * ∫ x, ‖κ x‖ * ht x ^ r ∂ν, r, fun μ hμ g => ?_⟩
    exact (ArchimedeanHeightBounds.rk_bd (hC μ hμ) (hκ.2 r) g).trans_eq (by ring)
section st
variable {k₁ : Fin m → ℕ}
theorem st_spec (k₁ : Fin m → ℕ) (i : Fin m) : (st k₁ i = i ∧ ∀ j : Fin m, j.val + 1 = i.val → k₁ j = 0) ∨
    ((st k₁ i).val + 1 = i.val ∧ 0 < k₁ (st k₁ i)) := by
  unfold st
  split_ifs with h
  · exact Or.inr h.choose_spec
  · refine Or.inl ⟨rfl, fun j hj => ?_⟩
    by_contra c
    exact h ⟨j, hj, Nat.pos_of_ne_zero c⟩
theorem st_pos (hk : ∀ i, 0 < k₁ i → ∃ j : Fin m, j.val = i.val + 1 ∧ k₁ j = 0) {i j : Fin m} (h0 : 0 < k₁ i)
    (hij : j.val = i.val + 1) : st k₁ i = i ∧ st k₁ j = i ∧ k₁ j = 0 := by
  have kj : k₁ j = 0 := by
    obtain ⟨j', a, b⟩ := hk i h0
    rwa [show j = j' from Fin.ext (hij.trans a.symm)]
  refine ⟨?_, ?_, kj⟩
  · rcases st_spec k₁ i with h | ⟨h1, h2⟩
    · exact h.1
    · obtain ⟨j', a, b⟩ := hk _ h2
      rw [show j' = i from Fin.ext (a.trans h1)] at b
      omega
  · rcases st_spec k₁ j with h | ⟨h1, h2⟩
    · have := h.2 i hij.symm; omega
    · exact Fin.ext (by omega)
theorem st_st (hk : ∀ i, 0 < k₁ i → ∃ j : Fin m, j.val = i.val + 1 ∧ k₁ j = 0) (i : Fin m) : st k₁ (st k₁ i) = st k₁ i := by
  rcases st_spec k₁ i with h | ⟨h1, h2⟩
  · rw [h.1, h.1]
  · exact (st_pos hk h2 h1.symm).1
theorem off_of {i : Fin m} (h : st k₁ i = i) : off k₁ i = (k₁ i : ℂ) / 2 := by rw [off, if_pos h]
theorem off_ne {i : Fin m} (h : st k₁ i ≠ i) : off k₁ i = -(k₁ (st k₁ i) : ℂ) / 2 := by rw [off, if_neg h]
end st
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem st_zero (i : Fin m) : st (0 : Fin m → ℕ) i = i := by
  rcases st_spec (0 : Fin m → ℕ) i with h | ⟨h1, h2⟩
  · exact h.1
  · simp at h2
theorem blockParameter_zero_blocks (c : Par K m) : bp (0 : RP K → Fin m → ℕ) c = c := by
  refine Prod.ext (funext fun w => funext fun i => ?_) rfl
  show c.1 w (st (0 : Fin m → ℕ) i) + off (0 : Fin m → ℕ) i = _
  rw [off_of (st_zero i), st_zero]; simp
theorem centreParameter_zero_blocks (c : Par K m) : cn (0 : RP K → Fin m → ℕ) c = c := by
  refine Prod.ext (funext fun w => funext fun i => ?_) rfl
  show c.1 w (st (0 : Fin m → ℕ) i) = _
  rw [st_zero]
theorem bd_zero : IsDiscreteSeriesBlockData (0 : RP K → Fin m → ℕ) := fun w i h => by simp at h
theorem mem_B0 {μ : Par K m} : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) ↔ ∀ i j : Fin m, i < j →
    (∀ w, (μ.1 w j).re < (μ.1 w i).re) ∧ ∀ w, (μ.2 w j).re < (μ.2 w i).re := by
  unfold BlockParameterCone₂
  simp only [mem_setOf_eq, centreParameter_zero_blocks]
  refine forall₂_congr fun i j => imp_congr_right fun h => and_congr_left fun _ => forall_congr' fun w => ?_
  have : st ((0 : RP K → Fin m → ℕ) w) i ≠ st ((0 : RP K → Fin m → ℕ) w) j := by
    show st (0 : Fin m → ℕ) i ≠ st (0 : Fin m → ℕ) j
    rw [st_zero, st_zero]; exact h.ne
  exact ⟨fun q => q this, fun q _ => q⟩
theorem cone_B0 {c : ℝ} (c0 : 0 < c) {μ : Par K m} (h : Cone c μ) : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) :=
  mem_B0.2 fun i j hij => ⟨fun w => by linarith [(h i j hij).1 w], fun w => by linarith [(h i j hij).2 w]⟩
theorem continuous_cn (k : RP K → Fin m → ℕ) : Continuous (cn k : Par K m → Par K m) := by
  unfold cn
  refine Continuous.prodMk (continuous_pi fun w => continuous_pi fun i => ?_) continuous_snd
  fun_prop
theorem differentiable_bp (k : RP K → Fin m → ℕ) : Differentiable ℂ (bp k : Par K m → Par K m) := by
  unfold bp
  refine Differentiable.prodMk (differentiable_pi.2 fun w => differentiable_pi.2 fun i => ?_) differentiable_snd
  fun_prop
theorem isOpen_BCone₂ (k : RP K → Fin m → ℕ) : IsOpen (BlockParameterCone₂ k) := by
  have : BlockParameterCone₂ k = ⋂ (i : Fin m) (j : Fin m), {c : Par K m | i < j →
      (∀ w, st (k w) i ≠ st (k w) j → ((cn k c).1 w j).re < ((cn k c).1 w i).re) ∧ ∀ w, (c.2 w j).re < (c.2 w i).re} := by
    ext c; simp [BlockParameterCone₂]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i < j
  · simp only [h, true_imp_iff, setOf_and, setOf_forall]
    refine IsOpen.inter (isOpen_iInter_of_finite fun w => ?_) (isOpen_iInter_of_finite fun w => ?_)
    · by_cases e : st (k w) i ≠ st (k w) j
      · have c1 : ∀ t, Continuous fun c : Par K m => ((cn k c).1 w t).re := fun t => Complex.continuous_re.comp
          ((continuous_apply t).comp ((continuous_apply w).comp (continuous_fst.comp (continuous_cn k))))
        simpa [e] using isOpen_lt (c1 j) (c1 i)
      · simp [e]
    · have c2 : ∀ t, Continuous fun c : Par K m => (c.2 w t).re := fun t => Complex.continuous_re.comp
        ((continuous_apply t).comp ((continuous_apply w).comp continuous_snd))
      exact isOpen_lt (c2 j) (c2 i)
  · simp [h]
theorem cvx {x x' y y' a b : ℝ} (h : x' < x) (h' : y' < y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ab : a + b = 1) :
    a * x' + b * y' < a * x + b * y := by
  rcases a0.eq_or_lt with e | e
  · have : b = 1 := by linarith
    subst e; subst this; simpa using h'
  · have := mul_lt_mul_of_pos_left h e
    have := mul_le_mul_of_nonneg_left h'.le b0
    linarith
theorem convex_BCone (k : RP K → Fin m → ℕ) : Convex ℝ (BlockParameterCone₂ k) := by
  intro c hc c' hc' a b a0 b0 ab i j hij
  refine ⟨fun w hne => ?_, fun w => ?_⟩
  · have h1 := (hc i j hij).1 w hne
    have h2 := (hc' i j hij).1 w hne
    simpa [cn] using cvx h1 h2 a0 b0 ab
  · have h1 := (hc i j hij).2 w
    have h2 := (hc' i j hij).2 w
    simpa using cvx h1 h2 a0 b0 ab
theorem gen_nz {C S : Set (Par K m)} (hC : IsOpen C) (hc : Convex ℝ C) {φ : Par K m → ℂ} (hφ : DifferentiableOn ℂ φ C)
    {p : Par K m} (hp : p ∈ C) (h0 : φ p ≠ 0) (hS : ∀ c ∈ C, φ c ≠ 0 → c ∈ S) : Gen C S := by
  intro V hVC hV hne
  refine ⟨V ∩ φ ⁻¹' {0}ᶜ, inter_subset_left, (hφ.continuousOn.mono hVC).isOpen_inter_preimage hV isOpen_compl_singleton, ?_,
    fun c hc' => hS c (hVC hc'.1) hc'.2⟩
  by_contra e
  exact h0 (ArchimedeanWhittakerTheory.idThm hC hc hφ hV hne hVC (fun c hc' => by
    by_contra q
    exact e ⟨c, hc', q⟩) p hp)
theorem mem_BCone_of_bp_mem_BCone_zero {k : RP K → Fin m → ℕ} (hk : IsDiscreteSeriesBlockData k) {c : Par K m} (h : bp k c ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) :
    c ∈ BlockParameterCone₂ k := by
  have h0 := mem_B0.1 h
  intro i j hij
  refine ⟨fun w hne => ?_, fun w => (h0 i j hij).2 w⟩
  set k₁ := k w with hk₁
  have hb : ∀ t, 0 < k₁ t → ∃ j : Fin m, j.val = t.val + 1 ∧ k₁ j = 0 := hk w
  set x : Fin m → ℝ := fun t => (c.1 w t).re with hx
  set o : Fin m → ℝ := fun t => (off k₁ t).re with ho
  set b : Fin m → ℝ := fun t => x (st k₁ t) + o t with hbd
  have hdec : ∀ s t : Fin m, s < t → b t < b s := fun s t hst => by
    have := (h0 s t hst).1 w
    simpa [bp, hbd, hx, ho, Complex.add_re] using this
  have hnum : ∀ n : ℕ, ((n : ℂ) / 2).re = (n : ℝ) / 2 := fun n => by simp
  have hnum' : ∀ n : ℕ, (-(n : ℂ) / 2).re = -(n : ℝ) / 2 := fun n => by simp
  have n0 : ∀ t, (0 : ℝ) ≤ (k₁ t : ℝ) / 2 := fun t => by positivity
  have L1 : x (st k₁ j) ≤ b (st k₁ j) := by
    have e := st_st hb j
    simp only [hbd, hx, ho, e, off_of e, hnum]
    linarith [n0 (st k₁ j)]
  have L2 : ∃ e, b e ≤ x (st k₁ i) ∧ e < st k₁ j := by
    have sj : (j.val = (st k₁ j).val ∧ st k₁ j = j) ∨ ((st k₁ j).val + 1 = j.val ∧ 0 < k₁ (st k₁ j)) := by
      rcases st_spec k₁ j with q | q
      · exact Or.inl ⟨by rw [q.1], q.1⟩
      · exact Or.inr q
    have ijv : i.val < j.val := hij
    rcases st_spec k₁ i with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · by_cases z : k₁ i = 0
      · refine ⟨i, ?_, ?_⟩
        · simp only [hbd, ho, q1, off_of q1, z, hnum]
          simp
        · rw [Fin.lt_def]
          rcases sj with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · omega
          · have : (st k₁ j).val ≠ i.val := fun e => by
              rw [show st k₁ j = i from Fin.ext e] at a2; omega
            omega
      · obtain ⟨i₁, e1, e2⟩ := hb i (Nat.pos_of_ne_zero z)
        obtain ⟨p1, p2, p3⟩ := st_pos hb (Nat.pos_of_ne_zero z) e1
        have ne : st k₁ i₁ ≠ i₁ := by
          rw [p2]; intro e; rw [e] at e1; omega
        refine ⟨i₁, ?_, ?_⟩
        · simp only [hbd, ho, off_ne ne, p2, hnum', q1]
          linarith [n0 i]
        · rw [Fin.lt_def]
          have jne : j ≠ i₁ := fun e => by
            rw [e, p2, q1] at hne
            exact hne rfl
          have : i₁.val < j.val := by
            have : i₁.val ≠ j.val := fun e => jne (Fin.ext e.symm)
            omega
          rcases sj with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · omega
          · have : (st k₁ j).val ≠ i₁.val := fun e => by
              rw [show st k₁ j = i₁ from Fin.ext e] at a2; omega
            omega
    · have ne : st k₁ i ≠ i := fun e => by rw [e] at q1; omega
      refine ⟨i, ?_, ?_⟩
      · simp only [hbd, ho, off_ne ne, hnum']
        linarith [n0 (st k₁ i)]
      · rw [Fin.lt_def]
        obtain ⟨p1, p2, p3⟩ := st_pos hb q2 q1.symm
        rcases sj with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · omega
        · have : (st k₁ j).val ≠ i.val := fun e => by
            rw [show st k₁ j = i from Fin.ext e] at a2; omega
          omega
  obtain ⟨e, e1, e2⟩ := L2
  have := hdec e _ e2
  show x (st k₁ j) < x (st k₁ i)
  linarith
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
section ph
open LocalHarmonicAnalysis.Lr
theorem ph_eq_norm_pe_add_rho {𝕜 : Type} [RCLike 𝕜] (ν' : Fin m → ℝ) (g : G 𝕜 m) :
    ph ν' g = ‖HolomorphicParameterIntegrals.pe (fun a => ((ν' a + (rhoB m a).re : ℝ) : ℂ)) g‖ := by
  unfold ph HolomorphicParameterIntegrals.pe
  rw [norm_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a)]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
def dP (c : Par K m) : Par K m := (fun w a => (((c.1 w a.rev).re + (rhoB m a).re : ℝ) : ℂ),
  fun w a => (((c.2 w a.rev).re + (rhoB m a).re : ℝ) : ℂ))
theorem phI_eq_norm_Ph (c : Par K m) (g : ArchimedeanGL₃ K m) : phI c g = ‖HolomorphicParameterIntegrals.ArchimedeanSphericalPower (dP c) g‖ := by
  unfold phI HolomorphicParameterIntegrals.ArchimedeanSphericalPower
  rw [norm_mul, norm_prod, norm_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => ph_eq_norm_pe_add_rho _ _
  · exact Finset.prod_congr rfl fun w _ => ph_eq_norm_pe_add_rho _ _
end ph
theorem phI_nonneg (c : Par K m) (g : ArchimedeanGL₃ K m) : 0 ≤ phI c g := by rw [phI_eq_norm_Ph]; exact norm_nonneg _
theorem phI_le_ht_pow (c : Par K m) : ∃ (C : ℝ) (r : ℕ), ∀ g, phI c g ≤ C * ht g ^ r := by
  obtain ⟨C, C1, hC⟩ := HolomorphicParameterIntegrals.exists_ok_mul_ht (K := K) (m := m)
  refine ⟨C ^ HolomorphicParameterIntegrals.TotalPlaceExponent K m ⌈2 * ‖dP c‖⌉₊, HolomorphicParameterIntegrals.TotalPlaceExponent K m ⌈2 * ‖dP c‖⌉₊, fun g => ?_⟩
  have T1 : 1 ≤ C * ht g := by nlinarith [one_le_ht g]
  rw [phI_eq_norm_Ph, ← mul_pow]
  exact HolomorphicParameterIntegrals.norm_archimedeanIwasawaPower_le T1 (hC g) (Nat.le_ceil _)
theorem exists_bound_on_maximalCompact {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) : ∃ M : ℝ, ∀ κ, ‖f (kI κ)‖ ≤ M := by
  obtain ⟨M, h⟩ := (isCompact_range (hf.norm.comp (ArchimedeanHeightBounds.continuous_maximalCompactInclusion₂ (K := K) (m := m)))).bddAbove
  exact ⟨M, fun k => h (mem_range_self k)⟩
variable {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure]
theorem jac_bd (hJ0 : JacquetGindikinKarpelevichOpenCone) (lN : Measure (ArchUnipotent K m)) [lN.IsHaarMeasure] {μ : Par K m}
    (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) : ∃ C : ℝ, ∀ e l f (M : ℝ), Sect e l μ f → (∀ κ, ‖f (kI κ)‖ ≤ M) → ∀ g,
      Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧ ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * M * phI μ g := by
  obtain ⟨C, h⟩ := hJ0 K m lN inferInstance μ hμ
  exact ⟨C, h.self_of_nhds⟩
theorem jac_le {f : ArchimedeanGL₃ K m → ℂ} {g : ArchimedeanGL₃ K m} (h : Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN) :
    ‖Jac lN f g‖ ≤ ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN :=
  norm_integral_le_of_norm_le h.norm (.of_forall fun u => by
    rw [norm_mul, Complex.norm_conj, LocalIntegrandEulerProduct.norm_archimedeanCharacter, mul_one])
theorem jac_pol (hJ0 : JacquetGindikinKarpelevichOpenCone) {μ : Par K m} (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) {e l} {f : ArchimedeanGL₃ K m → ℂ}
    (hf : Sect e l μ f) : ∃ (C : ℝ) (r : ℕ), ∀ g, Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧
      ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * ht g ^ r := by
  obtain ⟨C, hC⟩ := jac_bd hJ0 lN hμ
  obtain ⟨M, hM⟩ := exists_bound_on_maximalCompact hf.1
  obtain ⟨Cp, r, hp⟩ := phI_le_ht_pow μ
  refine ⟨|C * M| * Cp, r, fun g => ⟨(hC e l f M hf hM g).1, (hC e l f M hf hM g).2.trans ?_⟩⟩
  calc C * M * phI μ g ≤ |C * M| * phI μ g := mul_le_mul_of_nonneg_right (le_abs_self _) (phI_nonneg _ _)
    _ ≤ |C * M| * (Cp * ht g ^ r) := mul_le_mul_of_nonneg_left (hp g) (abs_nonneg _)
    _ = _ := by ring
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
theorem jac_comm (hJ0 : JacquetGindikinKarpelevichOpenCone) {μ : Par K m} (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) {e l} {f : ArchimedeanGL₃ K m → ℂ}
    (hf : Sect e l μ f) {κ : ArchimedeanGL₃ K m → ℂ} (hκ : IsRapidDecayKernel ν κ) (g : ArchimedeanGL₃ K m) :
    Jac lN (RightConvolution₃ ν κ f) g = RightConvolution₃ ν κ (Jac lN f) g := by
  obtain ⟨C, r, h⟩ := jac_pol (lN := lN) hJ0 hμ hf
  exact ArchimedeanHeightBounds.jac_rk hf.1 h hκ.1 (hκ.2 r) g
theorem sect_t {e l} {μ : Par K m} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect e l μ f) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b) :
    Sect e l μ (RightConvolution₃ ν (fun x => b (rI x)) f) := ArchimedeanWhittakerTheory.Coef.section_smoothing ν hf hb
theorem norm_Rk_jac_le_phI (hJ0 : JacquetGindikinKarpelevichOpenCone) {μ : Par K m} (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) {e l} {f : ArchimedeanGL₃ K m → ℂ}
    (hf : Sect e l μ f) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b) (x₀ : ArchimedeanGL₃ K m) :
    ∃ C : ℝ, ∀ g, ‖RightConvolution₃ ν (fun x => b (rI x)) (Jac lN f) (g * x₀)‖ ≤ C * phI μ g := by
  have s1 := sect_t (ν := ν) hf hb
  have s2 := ArchimedeanHeightBounds.section_rightTranslate s1 1 x₀
  obtain ⟨C, hC⟩ := jac_bd hJ0 lN hμ
  obtain ⟨M, hM⟩ := exists_bound_on_maximalCompact s2.1
  refine ⟨C * M, fun g => ?_⟩
  have h := hC e l _ M s2 hM g
  rw [← jac_comm hJ0 hμ hf (isRapidDecayKernel_of_test hb)]
  have e1 := ArchimedeanHeightBounds.jacquetIntegral_const_mul_rightTranslate lN (RightConvolution₃ ν (fun x => b (rI x)) f) 1 x₀ g
  rw [one_mul] at e1
  rw [← e1]
  exact (jac_le h.1).trans h.2
theorem ai (hJ0 : JacquetGindikinKarpelevichOpenCone) {μ : Par K m} (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) {e l} {f : ArchimedeanGL₃ K m → ℂ}
    (hf : Sect e l μ f) {g : ArchimedeanGL₃ K m} (h : Jac lN f g ≠ 0) :
    ∃ b, (LL K m).Test b ∧ Jac lN (RightConvolution₃ ν (fun x => b (rI x)) f) g ≠ 0 := by
  obtain ⟨C, hC⟩ := jac_bd hJ0 lN hμ
  have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  set P := phI μ g with hP
  have P0 : 0 ≤ P := phI_nonneg _ _
  have hn : 0 < ‖Jac lN f g‖ := norm_pos_iff.2 h
  have D0 : 0 < 2 * (|C| * P + 1) := by positivity
  set δ := ‖Jac lN f g‖ / (2 * (|C| * P + 1)) with hδ
  have δ0 : 0 < δ := div_pos hn D0
  have hU : {x : ArchimedeanGL₃ K m | ∀ κ, ‖f (kI κ * x) - f (kI κ)‖ ≤ δ} ∈ 𝓝 (1 : ArchimedeanGL₃ K m) := by
    have cc : Continuous fun z : ArchimedeanGL₃ K m × ArchimedeanMaximalCompact K m => ‖f (kI z.2 * z.1) - f (kI z.2)‖ :=
      ((hf.1.comp ((ArchimedeanHeightBounds.continuous_maximalCompactInclusion₂.comp continuous_snd).mul continuous_fst)).sub (hf.1.comp (ArchimedeanHeightBounds.continuous_maximalCompactInclusion₂.comp continuous_snd))).norm
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : ArchimedeanGL₃ K m)) (K := (univ : Set (ArchimedeanMaximalCompact K m)))
      (P := fun x κ => ‖f (kI κ * x) - f (kI κ)‖ < δ) fun κ _ => by
        refine cc.continuousAt.eventually (gt_mem_nhds ?_)
        simpa using δ0
    exact this.mono fun x hx κ => (hx κ (mem_univ _)).le
  obtain ⟨a, t, a0, a1, a2⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx (LL K m) ν hU
  refine ⟨_, t, fun hz => ?_⟩
  set b : ArchimedeanMatrixAlgebra₂ K m → ℂ := fun M => ((a M : ℝ) : ℂ) with hb
  have sR := sect_t (ν := ν) hf t
  have sd := ArchimedeanHeightBounds.sect_lin sR hf 1 1
  have aI1 : ∫ x, b (rI x) ∂ν = 1 := by
    simp only [hb]
    rw [integral_complex_ofReal]
    exact_mod_cast a1
  have bd : ∀ κ, ‖1 * RightConvolution₃ ν (fun x => b (rI x)) f (kI κ) - 1 * f (kI κ)‖ ≤ δ := fun κ => by
    have c1 : Continuous fun x : ArchimedeanGL₃ K m => b (rI x) := t.cont
    have I1 : Integrable (fun x => b (rI x) * f (kI κ * x)) ν :=
      (c1.mul (hf.1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport t.2.mul_right
    have I2 : Integrable (fun x => b (rI x) * f (kI κ)) ν :=
      (c1.mul continuous_const).integrable_of_hasCompactSupport t.2.mul_right
    have e1 : 1 * RightConvolution₃ ν (fun x => b (rI x)) f (kI κ) - 1 * f (kI κ) = ∫ x, b (rI x) * (f (kI κ * x) - f (kI κ)) ∂ν := by
      simp only [mul_sub]
      rw [integral_sub I1 I2, integral_mul_const, aI1]
      simp [RightConvolution₃]
    rw [e1]
    have ia : Integrable (fun x => a (rI x)) ν := by
      refine (c1.integrable_of_hasCompactSupport t.2 : Integrable _ ν).re.congr (.of_forall fun x => ?_)
      simp [hb]
    refine (norm_integral_le_of_norm_le (ia.mul_const δ) (.of_forall fun x => ?_)).trans_eq (by
      rw [integral_mul_const]
      rw [show ∫ x, a (rI x) ∂ν = 1 from a1, one_mul])
    rw [norm_mul]
    simp only [hb]
    rw [Complex.norm_real, Real.norm_of_nonneg (a0 _)]
    by_cases e : a (rI x) = 0
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (a2 x e κ) (a0 _)
  have hd := hC e l _ δ sd bd g
  obtain ⟨M1, hM1⟩ := exists_bound_on_maximalCompact sR.1
  obtain ⟨M2, hM2⟩ := exists_bound_on_maximalCompact hf.1
  have j1 := ArchimedeanHeightBounds.jac_lin (hC e l _ M1 sR hM1 g).1 (hC e l _ M2 hf hM2 g).1 1 1
  rw [hz] at j1
  have e2 : ‖Jac lN f g‖ ≤ C * δ * P := by
    have := (jac_le (f := fun x => 1 * RightConvolution₃ ν (fun x => b (rI x)) f x - 1 * f x) hd.1).trans hd.2
    rw [j1] at this
    simpa using this
  have e3 : C * δ * P ≤ |C| * P * δ := by
    have : C * (δ * P) ≤ |C| * (δ * P) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    nlinarith
  have e4 : (|C| * P) * δ < ‖Jac lN f g‖ := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ D0]
    nlinarith [mul_nonneg (abs_nonneg C) P0]
  linarith
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem ev_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (x : X) {U : Set Y}
    (hU : U ∈ 𝓝 (f x)) : ∀ᶠ y in 𝓝 x, f y ∈ U := hf.continuousAt hU
section sm
variable {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {W0 : Par K m → ArchimedeanGL₃ K m → ℂ}
theorem differentiable_Rk_family (hd : ∀ g, Differentiable ℂ fun μ => W0 μ g) (hm : ∀ μ, Measurable (W0 μ))
    (hb : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ}
    (t : (LL K m).Test b) (g : ArchimedeanGL₃ K m) : Differentiable ℂ fun μ => RightConvolution₃ ν (fun x => b (rI x)) (W0 μ) g := by
  have := ArchimedeanWhittakerTheory.holInt (ν := ν) isOpen_univ (fun μ x => b (rI x) * W0 μ (g * x))
    (.of_forall fun x => ((hd _).const_mul _).differentiableOn)
    (fun μ _ => (isRapidDecayKernel_of_test t).1.mul ((hm μ).comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable)
    fun μ₀ _ => by
      obtain ⟨C, r, hC⟩ := hb (‖μ₀‖ + 1)
      exact ⟨_, Metric.ball_mem_nhds μ₀ one_pos, fun x => (C * ht g ^ r) * (‖b (rI x)‖ * ht x ^ r),
        ((isRapidDecayKernel_of_test t).2 r).const_mul _, .of_forall fun x μ hμ => ArchimedeanHeightBounds.bd_mul (κ := fun x => b (rI x)) (hC μ (ArchimedeanHeightBounds.norm_ball hμ)) g x⟩
  exact fun μ => this.differentiableAt (isOpen_univ.mem_nhds (mem_univ μ))
theorem continuous_uncurry_Rk_family (hd : ∀ g, Differentiable ℂ fun μ => W0 μ g) (hm : ∀ μ, Measurable (W0 μ))
    (hb : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ}
    (t : (LL K m).Test b) : Continuous (Function.uncurry fun μ => RightConvolution₃ ν (fun x => b (rI x)) (W0 μ)) := by
  have e : (Function.uncurry fun μ => RightConvolution₃ ν (fun x => b (rI x)) (W0 μ)) =
      fun p : Par K m × ArchimedeanGL₃ K m => ∫ y, b (rI (p.2⁻¹ * y)) * W0 p.1 y ∂ν := funext fun p => by
    rw [← integral_mul_left_eq_self _ p.2]
    simp only [inv_mul_cancel_left]
    rfl
  rw [e]
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨μ₀, g₀⟩ := p₀
  obtain ⟨Kg, hKc, hKn⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, r, hC⟩ := hb (‖μ₀‖ + 1)
  obtain ⟨Mb, hMb⟩ := t.cont.bounded_above_of_compact_support t.2
  have M0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 1)
  have hQc := hKc.mul t.2
  set Q := Kg * tsupport (fun x : ArchimedeanGL₃ K m => b ((LL K m).r x)) with hQ
  have hz : ∀ g ∈ Kg, ∀ y ∉ Q, b (rI (g⁻¹ * y)) = 0 := fun g hg y hy =>
    image_eq_zero_of_notMem_tsupport (f := fun x : ArchimedeanGL₃ K m => b ((LL K m).r x)) fun h => hy ⟨g, hg, _, h, by simp⟩
  have ev1 : ∀ᶠ p : Par K m × ArchimedeanGL₃ K m in 𝓝 (μ₀, g₀), ‖p.1‖ ≤ ‖μ₀‖ + 1 :=
    ev_le (f := fun p : Par K m × ArchimedeanGL₃ K m => ‖p.1‖) continuous_fst.norm (μ₀, g₀)
  have ev2 : ∀ᶠ p : Par K m × ArchimedeanGL₃ K m in 𝓝 (μ₀, g₀), p.2 ∈ Kg :=
    ev_mem (f := fun p : Par K m × ArchimedeanGL₃ K m => p.2) continuous_snd (μ₀, g₀) hKn
  have hbI : Integrable (Q.indicator fun y => Mb * (C * ht y ^ r)) ν := by
    refine (integrable_indicator_iff hQc.measurableSet).2 ?_
    exact (continuous_const.mul (continuous_const.mul (ht_cont.pow r))).continuousOn.integrableOn_compact hQc
  refine continuousAt_of_dominated (bound := Q.indicator fun y => Mb * (C * ht y ^ r))
    (.of_forall fun p => (Continuous.aestronglyMeasurable (t.cont.comp (continuous_const.mul continuous_id))).mul
      (hm p.1).aestronglyMeasurable) ?_ hbI (.of_forall fun y => ?_)
  · filter_upwards [ev1, ev2] with p h1 h2
    refine .of_forall fun y => ?_
    by_cases q : y ∈ Q
    · rw [indicator_of_mem q, norm_mul]
      exact mul_le_mul (hMb _) (hC p.1 h1 y) (norm_nonneg _) M0
    · rw [indicator_of_notMem q, hz p.2 h2 y q]; simp
  · have c1 : Continuous fun p : Par K m × ArchimedeanGL₃ K m => b (rI (p.2⁻¹ * y)) :=
      t.cont.comp (continuous_snd.inv.mul continuous_const)
    have c2 : Continuous fun p : Par K m × ArchimedeanGL₃ K m => W0 p.1 y := (hd y).continuous.comp continuous_fst
    exact (c1.mul c2).continuousAt
theorem norm_Rk_mul_rts_pow_le {W : ArchimedeanGL₃ K m → ℂ} (hW : IsDecayAdmissible W) {Φ : ArchimedeanGL₃ K m → ℝ} (hΦ : ∀ g, 0 ≤ Φ g) (x : ArchimedeanGL₃ K m)
    (base : ∀ b, (LL K m).Test b → ∃ C : ℝ, ∀ g, ‖RightConvolution₃ ν (fun y => b (rI y)) W (g * x)‖ ≤ C * Φ g) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ}
    (hb : (LL K m).Test b) (N : ℕ) : ∃ C : ℝ, ∀ g, ‖RightConvolution₃ ν (fun y => b (rI y)) W (g * x)‖ * simpleRootProduct g ^ N ≤ C * Φ g := by
  have h := sg_rts_pow (ν := ν) (I := Unit) (Wf := fun _ => W) (Φ := fun _ => Φ) (X := {x}) (fun _ => hW) (fun _ g => hΦ g)
    (fun b hb => by
      obtain ⟨C, hC⟩ := base b hb
      refine ⟨C, 0, fun _ x' hx' g => ?_⟩
      rw [mem_singleton_iff.1 hx']
      simpa using hC g) N
  obtain ⟨C, B, hC⟩ := h b hb
  exact ⟨C * ht x ^ B, fun g => hC () x rfl g⟩
end sm
section cen
variable (z : IdeleGroup₃ K)
theorem sc1 (w : RP K) : ((scA (ι := Fin m) z).1.1 w).val = ((z.1.1 w : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j; simp [scA, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
theorem sc2 (w : CP K) : ((scA (ι := Fin m) z).1.2 w).val = ((z.1.2 w : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext i j; simp [scA, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
theorem sc_comm (g : ArchimedeanGL₃ K m) : (scA (ι := Fin m) z).1 * g = g * (scA (ι := Fin m) z).1 := by
  refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)
  · simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, sc1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · simp only [Prod.snd_mul, Pi.mul_apply, Units.val_mul, sc2, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem inB_scA : InArchimedeanBorel (scA (ι := Fin m) z).1 := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rw [sc1]; intro i j h
    simp [Matrix.one_apply_ne (ne_of_gt (show j < i from h))]
  · rw [sc2]; intro i j h
    simp [Matrix.one_apply_ne (ne_of_gt (show j < i from h))]
theorem parameterSection_apply_one (d : Par K m) : HolomorphicParameterIntegrals.ArchimedeanSphericalPower d 1 = 1 := by
  have h : ∀ {𝕜 : Type} [RCLike 𝕜] (ν : Fin m → ℂ), HolomorphicParameterIntegrals.pe ν (1 : LocalHarmonicAnalysis.Lr.G 𝕜 m) = 1 := fun ν => by
    unfold HolomorphicParameterIntegrals.pe
    simp [LocalHarmonicAnalysis.Lr.B.dI_eq_one_of_mem_maximalCompact (one_mem (LocalHarmonicAnalysis.Lr.MaximalCompactGL _ m))]
  simp [HolomorphicParameterIntegrals.ArchimedeanSphericalPower, h]
theorem differentiable_cZ (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) : Differentiable ℂ fun μ : Par K m => cZ e l μ z := by
  have h : (fun μ : Par K m => cZ e l μ z) = fun μ => cZ e l 0 z * HolomorphicParameterIntegrals.ArchimedeanSphericalPower μ (scA (ι := Fin m) z).1 := funext fun μ => by
    have a1 := HolomorphicParameterIntegrals.borelCharacter_add e l 0 μ (inB_scA (m := m) z)
    have a2 := HolomorphicParameterIntegrals.archimedeanIwasawaPower_borel_mul μ (inB_scA (m := m) z) 1
    rw [mul_one, parameterSection_apply_one, mul_one] at a2
    rw [zero_add] at a1
    rw [a2]; exact a1
  rw [h]
  exact (HolomorphicParameterIntegrals.differentiable_Ph _).const_mul _
theorem jac_cen {lN : Measure (ArchUnipotent K m)} {e l μ} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect (K := K) e l μ f) (g : ArchimedeanGL₃ K m) :
    Jac lN f ((scA (ι := Fin m) z).1 * g) = cZ e l μ z * Jac lN f g := by
  simp only [Jac, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show f _ * _ = _
  rw [show ArchimedeanAntidiagonal K m * u.1 * ((scA (ι := Fin m) z).1 * g) = (scA (ι := Fin m) z).1 * (ArchimedeanAntidiagonal K m * u.1 * g) by
    rw [← mul_assoc, ← sc_comm z (ArchimedeanAntidiagonal K m * u.1), mul_assoc], hf.2 _ _ (inB_scA z), mul_assoc]
  rfl
end cen
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def Fl (f : ArchimedeanGL₃ K m → ℂ) (μ₀ μ : Par K m) (g : ArchimedeanGL₃ K m) : ℂ := f g * HolomorphicParameterIntegrals.ArchimedeanSphericalPower (μ - μ₀) g
def SmoothedFlatTwist (ν : Measure (ArchimedeanGL₃ K m)) (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (f : ArchimedeanGL₃ K m → ℂ) (μ₀ μ : Par K m) : ArchimedeanGL₃ K m → ℂ :=
  RightConvolution₃ ν (fun x => a (rI x)) (Fl f μ₀ μ)
theorem sect_rt' {e l μ} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect (K := K) e l μ f) (x : ArchimedeanGL₃ K m) : Sect e l μ fun g => f (g * x) :=
  ⟨hf.1.comp (continuous_mul_const x), fun b g hb => by simp only [mul_assoc, hf.2 b _ hb]⟩
theorem jac_rt' (lN : Measure (ArchUnipotent K m)) (f : ArchimedeanGL₃ K m → ℂ) (x g : ArchimedeanGL₃ K m) :
    Jac lN (fun g => f (g * x)) g = Jac lN f (g * x) := by
  simp only [Jac, mul_assoc]
theorem blk_right_translate {k : RP K → Fin m → ℕ} {f : ArchimedeanGL₃ K m → ℂ} (hb : Blk k f) (x : ArchimedeanGL₃ K m) : Blk k fun g => f (g * x) :=
  fun w i j hk hij r hr p g hp => by
    have := hb w i j hk hij r hr p (g * x) hp
    simpa only [mul_assoc] using this
theorem blk_flatTwist {k : RP K → Fin m → ℕ} (hk : IsDiscreteSeriesBlockData k) {f : ArchimedeanGL₃ K m → ℂ} (hB : Blk k f) (c₀ c : Par K m) :
    Blk k (Fl f (bp k c₀) (bp k c)) := by
  refine blk_twist hB fun w i j hi hij => ?_
  obtain ⟨p1, p2, -⟩ := st_pos (hk w) hi hij
  show (c.1 w (st (k w) i) + off (k w) i) - (c₀.1 w (st (k w) i) + off (k w) i) =
    (c.1 w (st (k w) j) + off (k w) j) - (c₀.1 w (st (k w) j) + off (k w) j)
  rw [p2, p1]
  ring
section
variable {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {μ₀ c₀ : Par K m} {f : ArchimedeanGL₃ K m → ℂ}
  {a : ArchimedeanMatrixAlgebra₂ K m → ℂ}
theorem fa_Aa_of_section_of_test (hf : Sect e l μ₀ f) (ha : (LL K m).Test a) : Fa (SmoothedFlatTwist ν a f μ₀) := isHolomorphicPolyGrowthFamily_Rk (fa_section_mul_Ph hf) (isRapidDecayKernel_of_test ha)
theorem sect_smoothedFlatTwist (hf : Sect e l μ₀ f) (ha : (LL K m).Test a) (μ : Par K m) : Sect e l μ (SmoothedFlatTwist ν a f μ₀ μ) :=
  sect_t (sect_mul_Ph hf μ) ha
theorem blk_smoothedFlatTwist (hk : IsDiscreteSeriesBlockData k) (hf : Sect e l (bp k c₀) f) (hB : Blk k f) (ha : (LL K m).Test a) (c : Par K m) :
    Blk k (SmoothedFlatTwist ν a f (bp k c₀) (bp k c)) := blk_rk (sect_mul_Ph hf _).1 (blk_flatTwist hk hB c₀ c) ha
theorem differentiableOn_jacquet_integral_BCone (hJB : BlockJacquetIntegralOfParity) {F : Par K m → ArchimedeanGL₃ K m → ℂ} (hF : Fa F) (hS : ∀ μ, Sect e l μ (F μ)) (g : ArchimedeanGL₃ K m) :
    DifferentiableOn ℂ (fun μ => Jac lN (F μ) g) (BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) := by
  obtain ⟨J, h1, h2, -⟩ := hJB K m lN e l 0 F inferInstance bd_zero (fun w i j h => (Nat.not_lt_zero _ h).elim)
    (fun c => ⟨by rw [blockParameter_zero_blocks]; exact hS c, fun w i j h => (Nat.not_lt_zero _ h).elim⟩) hF.hol hF.cont
  refine (h1 g).congr fun c hc => ?_
  rw [h2 c hc (by rwa [blockParameter_zero_blocks])]
theorem s1 (hJB : BlockJacquetIntegralOfParity) (hf : Sect e l μ₀ f) (ha : (LL K m).Test a) {W0 : Par K m → ArchimedeanGL₃ K m → ℂ}
    (hd : ∀ g, Differentiable ℂ fun μ => W0 μ g)
    (deep : ∃ c : ℝ, ∀ μ, Cone c μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g) {μ : Par K m}
    (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) (g g₂ : ArchimedeanGL₃ K m) :
    W0 μ g * Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g₂ = W0 μ g₂ * Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g := by
  obtain ⟨c, h⟩ := deep
  have hJ := fun g => differentiableOn_jacquet_integral_BCone (lN := lN) hJB (fa_Aa_of_section_of_test (ν := ν) hf ha) (sect_smoothedFlatTwist hf ha) g
  have D : DifferentiableOn ℂ (fun μ => W0 μ g * Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g₂ - W0 μ g₂ * Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g)
      (BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) :=
    ((hd g).differentiableOn.mul (hJ g₂)).sub ((hd g₂).differentiableOn.mul (hJ g))
  have hsub : ∀ μ' ∈ Metric.ball (ArchimedeanHeightBounds.μs (K := K) (m := m) (|max c 1| + 2)) 1, Cone (max c 1) μ' := fun μ' h' =>
    ArchimedeanHeightBounds.ball_cone _ h'
  have := ArchimedeanWhittakerTheory.idThm (isOpen_BCone₂ 0) (convex_BCone 0) D Metric.isOpen_ball ⟨_, Metric.mem_ball_self one_pos⟩
    (fun μ' h' => cone_B0 (lt_of_lt_of_le one_pos (le_max_right _ _)) (hsub μ' h')) (fun μ' h' => by
      obtain ⟨t, ht⟩ := h μ' (ArchimedeanHeightBounds.cone_mono (hsub μ' h') (le_max_left _ _))
      simp only [ht]
      ring) μ hμ
  exact sub_eq_zero.1 this
theorem w_jac (hJB : BlockJacquetIntegralOfParity) (hf : Sect e l μ₀ f) (ha : (LL K m).Test a) {W0 : Par K m → ArchimedeanGL₃ K m → ℂ}
    (hd : ∀ g, Differentiable ℂ fun μ => W0 μ g)
    (deep : ∃ c : ℝ, ∀ μ, Cone c μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g) {μ : Par K m}
    (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) {g₁ : ArchimedeanGL₃ K m} (h0 : Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g₁ ≠ 0) :
    ∃ t : ℂ, t = W0 μ g₁ / Jac lN (SmoothedFlatTwist ν a f μ₀ μ) g₁ ∧ W0 μ = Jac lN fun x => t * SmoothedFlatTwist ν a f μ₀ μ x :=
  ⟨_, rfl, funext fun g => by
    rw [ArchimedeanHeightBounds.jac_smul]
    have := s1 hJB hf ha hd deep hμ g g₁
    field_simp
    exact this⟩
theorem rk_rel {W J : ArchimedeanGL₃ K m → ℂ} {κ : ArchimedeanGL₃ K m → ℂ} {s t : ℂ} (h : ∀ y, W y * s = t * J y) (g : ArchimedeanGL₃ K m) :
    RightConvolution₃ ν κ W g * s = t * RightConvolution₃ ν κ J g := by
  simp only [RightConvolution₃]
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show κ y * W _ * s = t * (κ y * J _)
  rw [mul_assoc, h]; ring
theorem s2 (hJB : BlockJacquetIntegralOfParity) (hJ0 : JacquetGindikinKarpelevichOpenCone) (hk : IsDiscreteSeriesBlockData k)
    (par : ∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0)
    (hf : Sect e l (bp k c₀) f) (hB : Blk k f) (ha : (LL K m).Test a) {W0 : Par K m → ArchimedeanGL₃ K m → ℂ}
    (hd : ∀ g, Differentiable ℂ fun μ => W0 μ g) (hm : ∀ μ, Measurable (W0 μ))
    (hbd : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N)
    (deep : ∃ c : ℝ, ∀ μ, Cone c μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g)
    {c₁ : Par K m} (hc₁ : bp k c₁ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) :
    ∃ J : Par K m → ArchimedeanGL₃ K m → ℂ, (∀ g, DifferentiableOn ℂ (fun c => J c g) (BlockParameterCone₂ k)) ∧
      (∀ c ∈ BlockParameterCone₂ k, bp k c ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) → J c = Jac lN (SmoothedFlatTwist ν a f (bp k c₀) (bp k c))) ∧
      ∀ g₁ (b : ArchimedeanMatrixAlgebra₂ K m → ℂ), (LL K m).Test b → ∀ x₀ : ArchimedeanGL₃ K m, ∀ c ∈ BlockParameterCone₂ k, J c g₁ ≠ 0 →
        ∃ C : ℝ, ∀ g, ‖RightConvolution₃ ν (fun y => b (rI y)) (W0 (bp k c)) (g * x₀)‖ ≤ C * phI (cn k c) g := by
  have A := fa_Aa_of_section_of_test (ν := ν) (μ₀ := bp k c₀) hf ha
  have bc : Continuous (bp k : Par K m → Par K m) := (differentiable_bp k).continuous
  have fam : ∀ {F : Par K m → ArchimedeanGL₃ K m → ℂ}, Fa F → (∀ g, Differentiable ℂ fun c => F (bp k c) g) ∧
      Continuous (Function.uncurry fun c => F (bp k c)) := fun hF =>
    ⟨fun g => (hF.hol g).comp (differentiable_bp k), hF.cont.comp ((bc.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨J, j1, j2, -⟩ := hJB K m lN e l k (fun c => SmoothedFlatTwist ν a f (bp k c₀) (bp k c)) inferInstance hk par
    (fun c => ⟨sect_smoothedFlatTwist hf ha _, blk_smoothedFlatTwist hk hf hB ha c⟩) (fam A).1 (fam A).2
  refine ⟨J, j1, j2, fun g₁ b hb x₀ c hc hz => ?_⟩
  have Fb : Fa fun μ g => RightConvolution₃ ν (fun y => b (rI y)) (SmoothedFlatTwist ν a f (bp k c₀) μ) (g * x₀) := fa_right_translate (isHolomorphicPolyGrowthFamily_Rk A (isRapidDecayKernel_of_test hb)) x₀
  obtain ⟨Jb, b1, b2, b3⟩ := hJB K m lN e l k
    (fun c g => RightConvolution₃ ν (fun y => b (rI y)) (SmoothedFlatTwist ν a f (bp k c₀) (bp k c)) (g * x₀)) inferInstance hk par
    (fun c => ⟨sect_rt' (sect_t (sect_smoothedFlatTwist hf ha _) hb) x₀, blk_right_translate (blk_rk (sect_smoothedFlatTwist hf ha _).1 (blk_smoothedFlatTwist hk hf hB ha c) hb) x₀⟩)
    (fam Fb).1 (fam Fb).2
  obtain ⟨C, hC⟩ := b3 c hc
  have U0 : IsOpen (bp k ⁻¹' BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) := (isOpen_BCone₂ 0).preimage bc
  have key : ∀ g, RightConvolution₃ ν (fun y => b (rI y)) (W0 (bp k c)) (g * x₀) * J c g₁ = W0 (bp k c) g₁ * Jb c g := fun g => by
    have D : DifferentiableOn ℂ (fun c => RightConvolution₃ ν (fun y => b (rI y)) (W0 (bp k c)) (g * x₀) * J c g₁ - W0 (bp k c) g₁ * Jb c g)
        (BlockParameterCone₂ k) :=
      ((((differentiable_Rk_family hd hm hbd hb _).comp (differentiable_bp k)).differentiableOn).mul (j1 g₁)).sub
        ((((hd g₁).comp (differentiable_bp k)).differentiableOn).mul (b1 g))
    have := ArchimedeanWhittakerTheory.idThm (isOpen_BCone₂ k) (convex_BCone k) D U0 ⟨c₁, hc₁⟩ (fun c' h' => mem_BCone_of_bp_mem_BCone_zero hk h') (fun c' h' => ?_) c hc
    · exact sub_eq_zero.1 this
    · have hc' : c' ∈ BlockParameterCone₂ k := mem_BCone_of_bp_mem_BCone_zero hk h'
      have hs := sect_smoothedFlatTwist (ν := ν) (μ₀ := bp k c₀) hf ha (bp k c')
      show _ * J c' g₁ - _ * Jb c' g = 0
      rw [j2 c' hc' h', b2 c' hc' h', jac_rt', jac_comm hJ0 h' hs (isRapidDecayKernel_of_test hb)]
      exact sub_eq_zero.2 (rk_rel (fun y => s1 hJB hf ha hd deep h' y g₁) _)
  refine ⟨‖W0 (bp k c) g₁ / J c g₁‖ * C, fun g => ?_⟩
  have e1 : RightConvolution₃ ν (fun y => b (rI y)) (W0 (bp k c)) (g * x₀) = W0 (bp k c) g₁ / J c g₁ * Jb c g := by
    field_simp
    exact key g
  rw [e1, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)
end
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure]
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c₀ : Par K m} {f : ArchimedeanGL₃ K m → ℂ}
  {a : ArchimedeanMatrixAlgebra₂ K m → ℂ}
theorem wf_core (hJ0 : JacquetGindikinKarpelevichOpenCone) (hJP : JacquetIntegralConeConvergence) (hJB : BlockJacquetIntegralOfParity) (hk : IsDiscreteSeriesBlockData k)
    (par : ∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0)
    (hf : Sect e l (bp k c₀) f) (hB : Blk k f) (ha : (LL K m).Test a) {b : ArchimedeanMatrixAlgebra₂ K m → ℂ} (hb : (LL K m).Test b)
    {W0 : Par K m → ArchimedeanGL₃ K m → ℂ} (hd : ∀ g, Differentiable ℂ fun μ => W0 μ g) (hm : ∀ μ, Measurable (W0 μ))
    (hbd : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N)
    (deep : ∃ c : ℝ, ∀ μ, Cone c μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g)
    {c₁ : Par K m} (hc₁ : bp k c₁ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) {g₁ : ArchimedeanGL₃ K m}
    (nz : Jac lN (SmoothedFlatTwist ν a f (bp k c₀) (bp k c₁)) g₁ ≠ 0) :
    EntireWhittakerFamily₂ lN ν e l k fun μ => RightConvolution₃ ν (fun x => b (rI x)) (W0 μ) := by
  obtain ⟨c₂, hc₂⟩ := hJP K m lN inferInstance
  have deep' := deep
  obtain ⟨c, hdeep⟩ := deep
  have hC1 : ∀ μ, Cone (max c c₂) μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g := fun μ h =>
    hdeep μ (ArchimedeanHeightBounds.cone_mono h (le_max_left _ _))
  have NEw : ∀ μ, IsArchimedeanUnipotentEquivariant false (W0 μ) := fun μ v hv g => by
    refine sub_eq_zero.1 (ArchimedeanHeightBounds.ext_cone (c := max c c₂) (D := fun μ => W0 μ (v * g) - cb false v * W0 μ g)
      ((hd _).sub ((hd _).const_mul _)) (fun μ hμ => ?_) μ)
    obtain ⟨t, ht⟩ := hC1 μ hμ
    simp only [ht]
    rw [(hc₂ e l μ _ (ArchimedeanHeightBounds.cone_mono hμ (le_max_right _ _)) (sect_smoothedFlatTwist hf ha μ)).2.1 v hv g]
    ring
  have CEN : ∀ μ z g, W0 μ ((scA (ι := Fin m) z).1 * g) = cZ e l μ z * W0 μ g := fun μ z g => by
    refine sub_eq_zero.1 (ArchimedeanHeightBounds.ext_cone (c := max c c₂)
      (D := fun μ => W0 μ ((scA (ι := Fin m) z).1 * g) - cZ e l μ z * W0 μ g)
      ((hd _).sub ((differentiable_cZ z e l).mul (hd _))) (fun μ hμ => ?_) μ)
    obtain ⟨t, ht⟩ := hC1 μ hμ
    simp only [ht]
    rw [jac_cen z (sect_smoothedFlatTwist hf ha μ)]
    ring
  have WCw : ∀ μ, IsDecayAdmissible (W0 μ) := fun μ => ⟨hm μ, by
    obtain ⟨C, N, hC⟩ := hbd ‖μ‖
    exact ⟨C, N, hC μ le_rfl⟩, NEw μ⟩
  have Ac := fa_Aa_of_section_of_test (ν := ν) (μ₀ := bp k c₀) hf ha
  obtain ⟨J, j1, j2, j3⟩ := s2 hJB hJ0 hk par hf hB ha hd hm hbd deep' hc₁
  have hc₁k := mem_BCone_of_bp_mem_BCone_zero hk hc₁
  refine ⟨differentiable_Rk_family hd hm hbd hb, continuous_uncurry_Rk_family hd hm hbd hb, fun μ v hv g => ?_, fun μ z g => ?_, fun R => ?_, ?_, ?_⟩
  · simp only [RightConvolution₃, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show b _ * W0 μ _ = cb false v * (b _ * W0 μ _)
    rw [mul_assoc, NEw μ v hv]; ring
  · simp only [RightConvolution₃, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show b _ * W0 μ _ = cZ e l μ z * (b _ * W0 μ _)
    rw [mul_assoc, CEN]; ring
  · obtain ⟨C, N, hC⟩ := hbd R
    refine ⟨N, fun N' => ?_⟩
    have h := sg_rts_pow (ν := ν) (I := {μ : Par K m // ‖μ‖ ≤ R}) (Wf := fun i => W0 i.1) (Φ := fun _ g => ht g ^ N)
      (X := univ) (fun i => WCw i.1) (fun _ g => pow_nonneg (ht_pos g).le _) (fun b' hb' => by
        refine ⟨C * ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν, N, fun i x _ g => ?_⟩
        have c0 := ArchimedeanHeightBounds.C_nonneg (hC i.1 i.2)
        have I0 : 0 ≤ ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν :=
          integral_nonneg fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (ht_pos x).le _)
        have h1 := ArchimedeanHeightBounds.rk_bd (hC i.1 i.2) ((isRapidDecayKernel_of_test (ν := ν) hb').2 N) (g * x)
        rw [mul_one]
        refine h1.trans ?_
        have h2 : ht (g * x) ^ N ≤ (ht g * ht x) ^ N := pow_le_pow_left₀ (ht_pos _).le (ht_mul _ _) _
        calc C * ht (g * x) ^ N * ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν
            ≤ C * (ht g * ht x) ^ N * ∫ x, ‖b' (rI x)‖ * ht x ^ N ∂ν :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 c0) I0
          _ = _ := by rw [mul_pow]; ring) N'
    obtain ⟨C', B, h'⟩ := h b hb
    refine ⟨C', B, fun μ hμ g x => ?_⟩
    have := h' ⟨μ, hμ⟩ x (mem_univ _) g
    exact this.trans_eq (by ring)
  · refine gen_nz (isOpen_BCone₂ 0) (convex_BCone 0) (differentiableOn_jacquet_integral_BCone hJB Ac (sect_smoothedFlatTwist hf ha) g₁) hc₁ nz fun μ hμ hφ => ?_
    obtain ⟨t, -, ht⟩ := w_jac hJB hf ha hd deep' hμ hφ
    have sT := ArchimedeanHeightBounds.sect_smul (sect_smoothedFlatTwist (ν := ν) (μ₀ := bp k c₀) hf ha μ) t
    refine ⟨b, fun x => t * SmoothedFlatTwist ν a f (bp k c₀) μ x, hb, sT,
      funext fun g => ?_, fun N x => ?_⟩
    · show RightConvolution₃ ν (fun x => b (rI x)) (W0 μ) g = _
      rw [ht, jac_comm hJ0 hμ sT (isRapidDecayKernel_of_test hb)]
    · exact norm_Rk_mul_rts_pow_le (WCw μ) (phI_nonneg μ) x (fun b' hb' => by rw [ht]; exact norm_Rk_jac_le_phI hJ0 hμ sT hb' x) hb N
  · refine gen_nz (isOpen_BCone₂ k) (convex_BCone k) (j1 g₁) hc₁k (by rw [j2 c₁ hc₁k hc₁]; exact nz) fun c hc hφ => ?_
    intro N x
    exact norm_Rk_mul_rts_pow_le (WCw _) (phI_nonneg _) x (fun b' hb' => j3 g₁ b' hb' x c hc hφ) hb N
end UnitaryWhittaker.SectionKernelFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SectionKernelFamily
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [NumberField K]
theorem deep_k {n : ℕ} {ν : Measure (ArchimedeanGL₃ K (n + 1))} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {lN : Measure (ArchUnipotent K (n + 1))} [SFinite lN] {f : ArchimedeanGL₃ K (n + 1) → ℂ} {C : ℝ} {r : ℕ}
    {k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} {a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ} {Fk : ArchimedeanGL₃ K n → ℂ} {e l μ}
    (hkm : Measurable (Function.uncurry k))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (n + 1)).Test a)
    (hkW : ∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
      RightConvolution₃ ν (k g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g)
    (hJ : ∀ f', Sect (K := K) e l μ f' → Continuous (Jac lN f') ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f') ∧ ∃ (C : ℝ) (r : ℕ), ∀ g,
      Integrable (fun u : ArchUnipotent K (n + 1) => f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)) lN ∧
        ∫ u, ‖f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)‖ ∂lN ≤ C * ht g ^ r)
    (hP : ∀ f', Sect (K := K) e l μ f' → (∀ h, Jac lN f' (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f' = 0)
    (hf : Sect e l μ f) (hfb : ∀ g, ‖f g‖ ≤ C * ht g ^ r) :
    (∀ g h, Jac lN (RightConvolution₃ ν (k g) f) (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g) ∧
    (∀ g g1 x, Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g1 * RightConvolution₃ ν (k g) f x =
      Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g * RightConvolution₃ ν (k g1) f x) ∧
    ((∀ g, Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g = 0) → ∀ g, RightConvolution₃ ν (k g) f = 0) := by
  obtain ⟨Jc, JN, CJ, rJ, hJb⟩ := hJ f hf
  have hkm' : ∀ g, AEStronglyMeasurable (k g) ν := fun g => (hkm.comp measurable_prodMk_left).aestronglyMeasurable
  have hkr : ∀ r g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν := fun r g => by
    obtain ⟨_, _, h⟩ := hkd r; exact (h g).1
  obtain ⟨ham, _⟩ := ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha 0
  have har : ∀ r, Integrable (fun x => ‖a (rI x)‖ * ht x ^ r) ν := fun r => (ArchimedeanHeightBounds.testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha r).2
  have Rs : ∀ g, Sect e l μ (RightConvolution₃ ν (k g) f) := fun g => ArchimedeanHeightBounds.rk_sect hf hfb (hkm' g) (hkr r g)
  have jg : ∀ g y, Jac lN (RightConvolution₃ ν (k g) f) y = RightConvolution₃ ν (k g) (Jac lN f) y := fun g y =>
    ArchimedeanHeightBounds.jac_rk hf.1 hJb (hkm' g) (hkr rJ g) y
  have ja : ∀ y, Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) y = RightConvolution₃ ν (fun x => a (rI x)) (Jac lN f) y := fun y =>
    ArchimedeanHeightBounds.jac_rk hf.1 hJb ham (har rJ) y
  have k1 : ∀ g h, Jac lN (RightConvolution₃ ν (k g) f) (archimedeanEmbedding (Nat.le_succ n) h) =
      Fk h * Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g := fun g h => by
    rw [jg, ja, hkW _ Jc ⟨CJ, rJ, ArchimedeanHeightBounds.norm_jacquetIntegral_le_height_pow hJb⟩ JN]
  have ii : ∀ g y, Integrable (fun u : ArchUnipotent K (n + 1) => RightConvolution₃ ν (k g) f (ArchimedeanAntidiagonal K (n + 1) * u.1 * y)) lN := fun g y => by
    obtain ⟨_, _, _, _, h⟩ := hJ _ (Rs g); exact (h y).1
  refine ⟨k1, fun g g1 x => ?_, fun hz g => hP _ (Rs g) fun h => by rw [k1, hz g, mul_zero]⟩
  have := hP _ (ArchimedeanHeightBounds.sect_lin (Rs g) (Rs g1) (Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g1) (Jac lN (RightConvolution₃ ν (fun x => a (rI x)) f) g))
    fun h => by
      rw [ArchimedeanHeightBounds.jac_lin (ii g _) (ii g1 _), k1, k1]; ring
  simpa [sub_eq_zero] using congrFun this x
theorem rk_smul {m : ℕ} {ν : Measure (ArchimedeanGL₃ K m)} (κ F : ArchimedeanGL₃ K m → ℂ) (t : ℂ) (g : ArchimedeanGL₃ K m) :
    RightConvolution₃ ν κ (fun x => t * F x) g = t * RightConvolution₃ ν κ F g := by
  simp only [RightConvolution₃, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)
theorem kernelFamily_of_jacquet (hK : KirillovOperatorKernel) (hJP : JacquetIntegralConeConvergence) (hIP : PrincipalSeriesKirillovFaithful) (hJ0 : JacquetGindikinKarpelevichOpenCone) (hJB : BlockJacquetIntegralOfParity) (hNz : NzB) : SectionKernelFamily₂ := by
  intro K _ _ n lN ν e l k hlN hν hk par
  haveI := hlN
  haveI := hν
  obtain ⟨c₀, f, hμ₀, hf, hB, hJf⟩ := hNz K (n + 1) lN e l k hlN hk par
  obtain ⟨g₁, hg₁⟩ := Function.ne_iff.1 hJf
  have hg₁' : Jac lN f g₁ ≠ 0 := hg₁
  obtain ⟨a, ha, hJa⟩ := ai (ν := ν) hJ0 hμ₀ hf hg₁'
  obtain ⟨Fk, F1, hker⟩ := hK K n false ν hν
  obtain ⟨kk, hkm, hkd, hkW⟩ := hker a ha
  have Fl0 : Fl f (bp k c₀) (bp k c₀) = f := funext fun g => by simp [Fl, HolomorphicParameterIntegrals.archimedeanIwasawaPower_zero]
  have hnz : Jac lN (SmoothedFlatTwist ν a f (bp k c₀) (bp k c₀)) g₁ ≠ 0 := by rw [SmoothedFlatTwist, Fl0]; exact hJa
  have KDk : ∀ g, IsRapidDecayKernel ν (kk g) := fun g => ⟨(hkm.comp measurable_prodMk_left).aestronglyMeasurable, fun r => by
    obtain ⟨_, _, h⟩ := hkd r; exact (h g).1⟩
  have FF := fa_section_mul_Ph hf
  have FK : ∀ g, Fa fun μ => RightConvolution₃ ν (kk g) (Fl f (bp k c₀) μ) := fun g => isHolomorphicPolyGrowthFamily_Rk FF (KDk g)
  have FB : ∀ μ, ∃ (C : ℝ) (r : ℕ), ∀ g, ‖Fl f (bp k c₀) μ g‖ ≤ C * ht g ^ r := fun μ => FF.b1 μ
  have SK : ∀ g μ, Sect e l μ (RightConvolution₃ ν (kk g) (Fl f (bp k c₀) μ)) := fun g μ => by
    obtain ⟨C, r, h⟩ := FB μ
    exact ArchimedeanHeightBounds.rk_sect (sect_mul_Ph hf μ) h (KDk g).1 ((KDk g).2 r)
  obtain ⟨c₁, hc₁⟩ := hJP K (n + 1) lN hlN
  obtain ⟨c₂, hc₂⟩ := hIP K n lN hlN
  have DK : ∀ μ, Cone (max c₁ c₂) μ →
      (∀ g h, Jac lN (RightConvolution₃ ν (kk g) (Fl f (bp k c₀) μ)) (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g) ∧
      (∀ g g1 x, Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g1 * RightConvolution₃ ν (kk g) (Fl f (bp k c₀) μ) x =
        Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g * RightConvolution₃ ν (kk g1) (Fl f (bp k c₀) μ) x) ∧
      ((∀ g, Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g = 0) → ∀ g, RightConvolution₃ ν (kk g) (Fl f (bp k c₀) μ) = 0) := fun μ hμ => by
    obtain ⟨C, r, h⟩ := FB μ
    exact deep_k (ν := ν) (lN := lN) (f := Fl f (bp k c₀) μ) hkm hkd ha hkW
      (fun f' s => hc₁ e l μ f' (ArchimedeanHeightBounds.cone_mono hμ (le_max_left _ _)) s)
      (fun f' s => hc₂ e l μ f' (ArchimedeanHeightBounds.cone_mono hμ (le_max_right _ _)) s) (sect_mul_Ph hf μ) h
  have hAf := fa_Aa_of_section_of_test (ν := ν) (μ₀ := bp k c₀) hf ha
  have id1 : ∀ g, ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ),
      Jac lN (RightConvolution₃ ν (kk g) (Fl f (bp k c₀) μ)) 1 = Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g := fun g μ hμ => by
    have D := (differentiableOn_jacquet_integral_BCone (lN := lN) hJB (FK g) (SK g) 1).sub (differentiableOn_jacquet_integral_BCone (lN := lN) hJB hAf (sect_smoothedFlatTwist hf ha) g)
    have hsub : ∀ μ' ∈ Metric.ball (ArchimedeanHeightBounds.μs (K := K) (m := n + 1) (|max (max c₁ c₂) 1| + 2)) 1, Cone (max (max c₁ c₂) 1) μ' :=
      fun μ' h' => ArchimedeanHeightBounds.ball_cone _ h'
    refine sub_eq_zero.1 (ArchimedeanWhittakerTheory.idThm (isOpen_BCone₂ 0) (convex_BCone 0) D Metric.isOpen_ball ⟨_, Metric.mem_ball_self one_pos⟩
      (fun μ' h' => cone_B0 (lt_of_lt_of_le one_pos (le_max_right _ _)) (hsub μ' h')) (fun μ' h' => ?_) μ hμ)
    have := (DK μ' (ArchimedeanHeightBounds.cone_mono (hsub μ' h') (le_max_left _ _))).1 g 1
    rw [ArchimedeanHeightBounds.archimedeanEmbedding_one₂, F1, one_mul] at this
    exact sub_eq_zero.2 this
  have hne : Jac lN (RightConvolution₃ ν (kk g₁) (Fl f (bp k c₀) (bp k c₀))) 1 ≠ 0 := by rw [id1 g₁ _ hμ₀]; exact hnz
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, RightConvolution₃ ν (kk g₁) (Fl f (bp k c₀) (bp k c₀)) y₀ ≠ 0 := by
    by_contra c
    push Not at c
    refine hne ?_
    rw [show RightConvolution₃ ν (kk g₁) (Fl f (bp k c₀) (bp k c₀)) = 0 from funext c]
    simp [Jac]
  set W0 : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ := fun μ g => RightConvolution₃ ν (kk g) (Fl f (bp k c₀) μ) y₀ with hW0
  have hd : ∀ g, Differentiable ℂ fun μ => W0 μ g := fun g => (FK g).hol y₀
  have hm : ∀ μ, Measurable (W0 μ) := fun μ => ArchimedeanHeightBounds.w_meas (ν := ν) hkm (c := fun x => Fl f (bp k c₀) μ (y₀ * x))
    ((FF.c1 μ).comp (continuous_const.mul continuous_id))
  have hbd : ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖W0 μ g‖ ≤ C * ht g ^ N := fun R => by
    obtain ⟨C, r, h⟩ := FF.bd R
    obtain ⟨C', N, h'⟩ := hkd r
    refine ⟨C * ht y₀ ^ r * C', N, fun μ hμ g => ?_⟩
    have c0 := ArchimedeanHeightBounds.C_nonneg (h μ hμ)
    refine (ArchimedeanHeightBounds.rk_bd (h μ hμ) (h' g).1 y₀).trans ?_
    rw [mul_assoc (C * ht y₀ ^ r)]
    exact mul_le_mul_of_nonneg_left (h' g).2 (mul_nonneg c0 (pow_nonneg (ht_pos _).le _))
  have deep : ∃ c : ℝ, ∀ μ, Cone c μ → ∃ t : ℂ, ∀ g, W0 μ g = t * Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g :=
    ⟨max c₁ c₂, fun μ hμ => by
      obtain ⟨-, k2, k3⟩ := DK μ hμ
      by_cases hz : ∃ g', Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g' ≠ 0
      · obtain ⟨g', h'⟩ := hz
        refine ⟨W0 μ g' / Jac lN (SmoothedFlatTwist ν a f (bp k c₀) μ) g', fun g => ?_⟩
        have := k2 g g' y₀
        field_simp
        linear_combination this
      · push Not at hz
        refine ⟨0, fun g => ?_⟩
        have := k3 hz g
        simp [hW0, this]⟩
  obtain ⟨b, hb, hJb⟩ := ai (ν := ν) hJ0 hμ₀ (sect_smoothedFlatTwist hf ha (bp k c₀)) hnz
  have wf := wf_core (ν := ν) (lN := lN) hJ0 hJP hJB hk par hf hB ha hb hd hm hbd deep hμ₀ hnz
  refine ⟨_, c₀, wf, fun h0 => ?_⟩
  obtain ⟨t, ht1, ht⟩ := w_jac hJB hf ha hd deep hμ₀ hnz
  have t0 : t ≠ 0 := by
    rw [ht1]
    exact div_ne_zero hy₀ hnz
  have sA := sect_smoothedFlatTwist (ν := ν) (μ₀ := bp k c₀) hf ha (bp k c₀)
  have sT := ArchimedeanHeightBounds.sect_smul sA t
  have e1 := congrFun h0 g₁
  simp only [Pi.zero_apply] at e1
  rw [ht, ← jac_comm hJ0 hμ₀ sT (isRapidDecayKernel_of_test hb)] at e1
  rw [show RightConvolution₃ ν (fun x => b (rI x)) (fun x => t * SmoothedFlatTwist ν a f (bp k c₀) (bp k c₀) x) =
    fun x => t * RightConvolution₃ ν (fun x => b (rI x)) (SmoothedFlatTwist ν a f (bp k c₀) (bp k c₀)) x from funext (rk_smul _ _ t),
    ArchimedeanHeightBounds.jac_smul] at e1
  exact (mul_ne_zero t0 hJb) e1
end UnitaryWhittaker.SectionKernelFamily
namespace UnitaryWhittaker
open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
theorem kernelFamily_of_section : ArchimedeanWhittakerTheory.R.SectionKernelFamilyOfJacquet := fun hK hJP hIP hJ0 hJB hNz => SectionKernelFamily.kernelFamily_of_jacquet hK hJP hIP hJ0
  (fun K _ _ m lN e l k F hl hk _ => hJB K m lN e l k F hl hk) hNz
theorem famK_of_blockJacquetIntegralOfParity : KirillovOperatorKernel → JacquetIntegralConeConvergence → PrincipalSeriesKirillovFaithful → JacquetGindikinKarpelevichOpenCone → BlockJacquetIntegralOfParity → NzB → SectionKernelFamily₂ := SectionKernelFamily.kernelFamily_of_jacquet
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.BlockParameterCone
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.ArchimedeanHeightBounds ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular glL)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem jb0 (hB : BlockJacquetIntegralOfParity) {m : ℕ} {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {lN : Measure (ArchUnipotent K m)} (hlN : lN.IsHaarMeasure) {e l}
    {F : Par K m → ArchimedeanGL₃ K m → ℂ} (hs : ∀ μ, Sect e l μ (F μ)) (hF : Fa F) {a : ArchimedeanMatrixAlgebra₂ K m → ℂ} (ha : (glL (RP K) (CP K) m).Test a) :
    ∃ J : Par K m → ArchimedeanGL₃ K m → ℂ, (∀ g, DifferentiableOn ℂ (fun μ => J μ g) (BlockParameterCone₂ (0 : RP K → Fin m → ℕ))) ∧
      ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ), J μ = Jac lN (RightConvolution₃ ν (fun x => a (rI x)) (F μ)) := by
  have hR := isHolomorphicPolyGrowthFamily_Rk (ν := ν) hF (isRapidDecayKernel_of_test ha)
  obtain ⟨J, h1, h2, -⟩ := hB K m lN e l 0 (fun μ => RightConvolution₃ ν (fun x => a (rI x)) (F μ)) hlN (fun w i h => by simp at h)
    (fun w i j h => by simp at h) (fun c => ⟨by
      rw [SectionKernelFamily.blockParameter_zero_blocks]
      obtain ⟨C, r, hC⟩ := hF.b1 c
      exact rk_sect (hs c) hC (testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha 0).1 (testFunction_measurable_and_integrable_mul_height_pow (ν := ν) ha r).2, fun w i j h => by simp at h⟩) hR.hol hR.cont
  exact ⟨J, h1, fun μ hμ => h2 μ hμ (by rwa [SectionKernelFamily.blockParameter_zero_blocks])⟩
theorem nz (hB : BlockJacquetIntegralOfParity) {ν : Measure (ArchimedeanGL₃ K (n + 1))} [ν.IsHaarMeasure] {lN : Measure (ArchUnipotent K (n + 1))} (hlN : lN.IsHaarMeasure)
    {e l} {k : RP K → Fin (n + 1) → ℕ} (hBD : IsDiscreteSeriesBlockData k) {c₀ c₁ : Par K (n + 1)} {f v₀ : ArchimedeanGL₃ K (n + 1) → ℂ}
    (hf : Sect e l (bp k c₀) f) (hv : Sect e l (bp k c₁) v₀) (hbp : bp k c₁ ∈ BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ))
    {kr : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ} {a : ArchimedeanMatrixAlgebra₂ K (n + 1) → ℂ} {Fk : ArchimedeanGL₃ K n → ℂ} {F₀ : ArchimedeanMaximalCompact K (n + 1) → ℂ}
    (hkm : Measurable (Function.uncurry kr))
    (hkd : ∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖kr g x‖ * ht x ^ r) ν ∧
      ∫ x, ‖kr g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N)
    (ha : (glL (RP K) (CP K) (n + 1)).Test a)
    (hkW : ∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant false W → ∀ g h,
      RightConvolution₃ ν (kr g) W (archimedeanEmbedding (Nat.le_succ n) h) = Fk h * RightConvolution₃ ν (fun x => a (rI x)) W g) (hF₀c : Continuous F₀)
    (hd : ∃ c : ℝ, ∀ μ, Cone c μ → (∀ f', Sect (K := K) e l μ f' → Continuous (Jac lN f') ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f') ∧ ∃ (C : ℝ) (r : ℕ), ∀ g,
      Integrable (fun u : ArchUnipotent K (n + 1) => f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)) lN ∧
        ∫ u, ‖f' (ArchimedeanAntidiagonal K (n + 1) * u.1 * g)‖ ∂lN ≤ C * ht g ^ r) ∧
      ∀ f', Sect (K := K) e l μ f' → (∀ h, Jac lN f' (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f' = 0)
    {g₀ : ArchimedeanGL₃ K (n + 1)} (hv0 : Jac lN (RightConvolution₃ ν (fun x => a (rI x)) v₀) g₀ ≠ 0)
    {g₂ : ArchimedeanGL₃ K (n + 1)} (hw : ∫ x, kr g₂ x * cF F₀ f x ∂ν ≠ 0) :
    ∃ c₂ ∈ BlockParameterCone₂ k, bp k c₂ ∈ BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ) ∧ ∃ g₁,
      Jac lN (RightConvolution₃ ν (fun x => a (rI x)) fun x => f x * ArchimedeanSphericalPower (bp k c₂ - bp k c₀) x) g₁ ≠ 0 := by
  obtain ⟨B0, hB0⟩ := F0_bd hF₀c
  obtain ⟨Kb, hKb⟩ := exists_ht_kI_bound (K := K) (m := n + 1)
  set F : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ := fun μ g => f g * ArchimedeanSphericalPower (μ - bp k c₀) g with hFd
  set V : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ := fun μ g => v₀ g * ArchimedeanSphericalPower (μ - bp k c₁) g with hVd
  have sF : ∀ μ, Sect e l μ (F μ) := sect_mul_Ph hf
  have sV : ∀ μ, Sect e l μ (V μ) := sect_mul_Ph hv
  have aF : Fa F := fa_section_mul_Ph hf
  have aV : Fa V := fa_section_mul_Ph hv
  obtain ⟨JF, dF, eF⟩ := jb0 (ν := ν) hB hlN sF aF ha
  obtain ⟨JV, dV, eV⟩ := jb0 (ν := ν) hB hlN sV aV ha
  have holW : ∀ {G : Par K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ}, Fa G → ∀ g, Differentiable ℂ fun μ => ∫ x, kr g x * cF F₀ (G μ) x ∂ν :=
    fun {G} h g => w_hol hkm hkd h.hol h.c1 h.bd hF₀c hB0 hKb g
  obtain ⟨c, hc⟩ := hd
  set c' := max c 1 with hc'
  have ball_in : ∀ μ ∈ Metric.ball (μs (K := K) (m := n + 1) (|c'| + 2)) 1, Cone c μ ∧ μ ∈ BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ) :=
    fun μ hμ => ⟨cone_mono (ball_cone c' hμ) (le_max_left _ _),
      cone_B0 one_pos (cone_mono (ball_cone c' hμ) (le_max_right _ _))⟩
  have R : ∀ g g', ∀ μ ∈ BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ),
      (∫ x, kr g x * cF F₀ (F μ) x ∂ν) * JV μ g' - (∫ x, kr g' x * cF F₀ (V μ) x ∂ν) * JF μ g = 0 := fun g g' =>
    idThm (isOpen_BCone₂ 0) (convex_BCone 0)
      ((((holW aF g).differentiableOn).mul (dV g')).sub (((holW aV g').differentiableOn).mul (dF g)))
      Metric.isOpen_ball ⟨_, Metric.mem_ball_self one_pos⟩ (fun μ hμ => (ball_in μ hμ).2) (fun μ hμ => by
        obtain ⟨h1, h2⟩ := ball_in μ hμ
        obtain ⟨C₁, r₁, b₁⟩ := aF.b1 μ
        obtain ⟨C₂, r₂, b₂⟩ := aV.b1 μ
        rw [eV μ h2, eF μ h2]
        exact sub_eq_zero.2 (rel hkm hkd ha hkW hF₀c hB0 hKb (hc μ h1).1 (hc μ h1).2 (sF μ) b₁ (sV μ) b₂ g g'))
  by_contra hno
  push Not at hno
  have hc₁ : V (bp k c₁) = v₀ := funext fun g => by simp [hVd, archimedeanIwasawaPower_zero]
  have φ₁ : JV (bp k c₁) g₀ ≠ 0 := by rw [eV _ hbp, hc₁]; exact hv0
  have hO : IsOpen (BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ) ∩ (fun μ => JV μ g₀) ⁻¹' {0}ᶜ) :=
    (dV g₀).continuousOn.isOpen_inter_preimage (isOpen_BCone₂ 0) isOpen_compl_singleton
  set U : Set (Par K (n + 1)) := bp k ⁻¹' (BlockParameterCone₂ (0 : RP K → Fin (n + 1) → ℕ) ∩ (fun μ => JV μ g₀) ⁻¹' {0}ᶜ) with hU
  have Uo : IsOpen U := hO.preimage (differentiable_bp k).continuous
  have U1 : c₁ ∈ U := ⟨hbp, φ₁⟩
  have Z : ∀ c ∈ U, ∫ x, kr g₂ x * cF F₀ (F (bp k c)) x ∂ν = 0 := fun c hcU => by
    have h0 : JF (bp k c) g₂ = 0 := by
      rw [eF _ hcU.1]
      exact hno c (mem_BCone_of_bp_mem hBD hcU.1) hcU.1 g₂
    have := R g₂ g₀ (bp k c) hcU.1
    rw [h0, mul_zero, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hcU.2
  have E := idThm isOpen_univ convex_univ (((holW aF g₂).comp (differentiable_bp k)).differentiableOn) Uo ⟨c₁, U1⟩ (subset_univ _)
    (fun c hcU => Z c hcU) c₀ (mem_univ _)
  have hc₀ : F (bp k c₀) = f := funext fun g => by simp [hFd, archimedeanIwasawaPower_zero]
  exact hw (by simpa [Function.comp, hc₀] using E)
end UnitaryWhittaker.BlockParameterCone
end
end
