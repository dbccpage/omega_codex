import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.BurnsideCommutant
import Mathlib
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
structure IsSymmetricBump (S : Sym G A ι κ) (a : G → ℝ) : Prop where
  sm : IsLocallySmooth S.toLG fun x => (a x : ℂ)
  cs : HasCompactSupport a
  nn : ∀ x, 0 ≤ a x
  sym : ∀ x, a x⁻¹ = a x
variable {a : G → ℝ} (h : IsSymmetricBump S a)
include h
theorem IsSymmetricBump.cont : Continuous a := by
  have : Continuous fun x => ((a x : ℂ)).re := Complex.continuous_re.comp h.sm.cont
  simpa using this
theorem IsSymmetricBump.int : Integrable (fun x => (a x : ℂ)) μ :=
  (h.sm.cont).integrable_of_hasCompactSupport (h.cs.comp_left (g := Complex.ofReal) rfl)
def IsSymmetricBump.op (π : UnitaryContinuousRep G) : π.E →L[ℂ] π.E := π.op μ (h.int μ)
theorem IsSymmetricBump.op_ap (v : π.E) : h.op μ π v = ∫ x, (a x : ℂ) • π.ρ x v ∂μ := rfl
theorem IsSymmetricBump.op_mem_smoothVectors (v : π.E) : h.op μ π v ∈ SmoothVectors₄ S π := by
  have := SymplecticTransfer.haar_inv_of_right μ
  obtain ⟨t, t1, t2⟩ := IsLocallySmooth.test h.sm (h.cs.comp_left (g := Complex.ofReal) rfl)
  have cf : Continuous fun g : G => π.ρ g⁻¹ v := (π.cont v).comp continuous_inv
  have e : (fun y => π.ρ y (h.op μ π v)) = fun y => ∫ g, t (S.r (g * y)) • π.ρ g⁻¹ v ∂μ := funext fun y => by
    rw [IsSymmetricBump.op_ap, ← π.L_apply, ← (π.L y).integral_comp_comm (π.op_int (h.int μ) v),
      ← integral_inv_eq_self, ← integral_mul_right_eq_self _ y]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : t (S.r (g * y)) = (a (g * y) : ℂ) := (congrFun t2 _).symm
    simp only [this, map_smul, UnitaryContinuousRep.L_apply, ← π.mul, h.sym]
    simp [_root_.mul_inv_rev]
  show IsLocallySmooth _ _
  rw [e]; exact IsLocallySmooth.locallySmooth_gardingIntegral μ t1 cf
theorem IsSymmetricBump.op_sa (v u : π.E) : ⟪h.op μ π v, u⟫_ℂ = ⟪v, h.op μ π u⟫_ℂ := by
  have := SymplecticTransfer.haar_inv_of_right μ
  have i1 := π.op_int (h.int μ) v
  have i2 := π.op_int (h.int μ) u
  rw [← inner_conj_symm, IsSymmetricBump.op_ap, IsSymmetricBump.op_ap, ← integral_inner i1, ← integral_inner i2, ← integral_conj,
    ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm, h.sym, π.adj, inv_inv]
theorem IsSymmetricBump.Cas_op_comm (v : SmoothVectors₄ S π) : (CasimirOnSmoothVectors S π ⟨_, h.op_mem_smoothVectors μ v.1⟩).1 = h.op μ π (CasimirOnSmoothVectors S π v).1 :=
  (CasimirAdjointGraph.sm ⟨_, h.op_mem_smoothVectors μ v.1⟩).uniq μ (CasimirAdjointGraph.int μ (CasimirAdjointGraph.sm v) (f := id) fun v => π.op_int (h.int μ) v)
theorem IsSymmetricBump.op_conj (k : G) (hk : ∀ x, a (k * x * k⁻¹) = a x) (v : π.E) : π.ρ k (h.op μ π v) = h.op μ π (π.ρ k v) := by
  have e : ∫ x, (a x : ℂ) • π.ρ x (π.ρ k v) ∂μ = ∫ x, (a (k * x * k⁻¹) : ℂ) • π.ρ (k * x * k⁻¹) (π.ρ k v) ∂μ := by
    rw [← integral_mul_left_eq_self (fun x => (a x : ℂ) • π.ρ x (π.ρ k v)) k,
      ← integral_mul_right_eq_self (fun x => (a (k * x) : ℂ) • π.ρ (k * x) (π.ρ k v)) k⁻¹]
    simp only [mul_assoc]
  rw [IsSymmetricBump.op_ap, IsSymmetricBump.op_ap, e, ← π.L_apply, ← (π.L k).integral_comp_comm (π.op_int (h.int μ) v)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  beta_reduce
  rw [hk, ← π.mul, inv_mul_cancel_right, map_smul, UnitaryContinuousRep.L_apply, π.mul]
theorem IsSymmetricBump.op_near (v : π.E) {ε : ℝ} (h1 : ∫ x, a x ∂μ = 1) (h2 : ∀ x, a x ≠ 0 → ‖π.ρ x v - v‖ ≤ ε) :
    ‖h.op μ π v - v‖ ≤ ε := by
  have ia : Integrable a μ := by simpa using (h.int μ).re
  have : ∫ g, ((a g : ℝ) : ℂ) • π.ρ g v ∂μ - v = ∫ g, ((a g : ℝ) : ℂ) • (π.ρ g v - v) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub (π.op_int (h.int μ) v) ((h.int μ).smul_const v), integral_smul_const, integral_complex_ofReal, h1]
    simp
  rw [IsSymmetricBump.op_ap, this]
  refine (norm_integral_le_of_norm_le (ia.mul_const ε) (.of_forall fun g => ?_)).trans_eq (by
    rw [integral_mul_const, h1, one_mul])
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h.nn _)]
  by_cases e : a g = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (h2 g e) (h.nn _)
end TwistedTraceFormula.BumpSmoothing
end
end
section
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem res_abs (C : Submodule ℂ H) (hC : IsClosed (C : Set H)) (D : Submodule ℂ H) (hD : D ≤ C) (T : D →ₗ[ℂ] H)
    (hT : ∀ c, T c ∈ C) (sym : ∀ c c' : D, ⟪T c, (c' : H)⟫_ℂ = ⟪(c : H), T c'⟫_ℂ)
    (pos : ∀ c : D, ‖(c : H)‖ ^ 2 ≤ RCLike.re ⟪(c : H), T c⟫_ℂ)
    (den : ∀ v ∈ C, (∀ c : D, ⟪v, T c⟫_ℂ = 0) → v = 0) :
    ∃ R : H →L[ℂ] H, IsSelfAdjoint R ∧ (∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ) ∧ ‖R‖ ≤ 1 ∧ (∀ c, R c ∈ C) ∧
      (∀ c, (∀ c' ∈ C, ⟪c', c⟫_ℂ = 0) → R c = 0) ∧ (∀ c : D, R (T c) = c) ∧
      ∀ A : H →L[ℂ] H, (∀ c ∈ C, A c ∈ C) → (∀ c c' : D, ⟪A (T c), (c' : H)⟫_ℂ = ⟪A c, T c'⟫_ℂ) →
        ∀ c ∈ C, R (A c) = A (R c) := by
  have : CompleteSpace C := hC.completeSpace_coe
  let T' : D →ₗ[ℂ] C := T.codRestrict C hT
  let v' : D →ₗ[ℂ] C := Submodule.inclusion hD
  have hTc : ∀ c, ((T' c : C) : H) = T c := fun _ => rfl
  have hvc : ∀ c, ((v' c : C) : H) = c := fun _ => rfl
  have dn : DenseRange T' := by
    have : (LinearMap.range T').topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro x hx
      have := den x x.2 fun c => by
        have := (Submodule.mem_orthogonal _ _).1 hx (T' c) ⟨c, rfl⟩
        rw [Submodule.coe_inner, hTc] at this
        rw [← inner_conj_symm, this, map_zero]
      exact Subtype.ext this
    have h2 := congrArg (fun s : Submodule ℂ C => (s : Set C)) this
    rw [DenseRange, dense_iff_closure_eq, ← LinearMap.coe_range]
    simpa [Submodule.topologicalClosure_coe] using h2
  have bd : ∀ c : D, ‖v' c‖ ≤ 1 * ‖T' c‖ := fun c => by
    have h1 := pos c
    have h2 : RCLike.re ⟪(c : H), T c⟫_ℂ ≤ ‖(c : H)‖ * ‖T c‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    show ‖(c : H)‖ ≤ 1 * ‖T c‖
    rw [one_mul]
    by_contra e
    push Not at e
    nlinarith [norm_nonneg (T c), norm_nonneg (c : H)]
  let R₁ : C →L[ℂ] C := v'.extendOfNorm T'
  have e1 : ∀ c, R₁ (T' c) = v' c := LinearMap.extendOfNorm_eq dn ⟨1, bd⟩
  have n1 : ∀ x, ‖R₁ x‖ ≤ 1 * ‖x‖ := LinearMap.norm_extendOfNorm_apply_le dn _ bd
  have s1 : ∀ x y : C, ⟪R₁ x, y⟫_ℂ = ⟪x, R₁ y⟫_ℂ := fun x y => by
    refine dn.induction_on₂ (p := fun x y => ⟪R₁ x, y⟫_ℂ = ⟪x, R₁ y⟫_ℂ) ?_ ?_ x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a b
      rw [e1, e1, Submodule.coe_inner, Submodule.coe_inner, hTc, hTc, hvc, hvc, sym]
  have p1 : ∀ x : C, 0 ≤ RCLike.re ⟪R₁ x, x⟫_ℂ := fun x => by
    refine dn.induction_on (p := fun x => 0 ≤ RCLike.re ⟪R₁ x, x⟫_ℂ) x ?_ ?_
    · exact isClosed_le continuous_const (RCLike.continuous_re.comp (by fun_prop))
    · intro a
      rw [e1, Submodule.coe_inner, hTc, hvc]
      exact (by positivity : (0 : ℝ) ≤ ‖(a : H)‖ ^ 2).trans (pos a)
  let ι : C →L[ℂ] H := C.subtypeL
  let P : H →L[ℂ] C := ContinuousLinearMap.adjoint ι
  have hP : ∀ y (a : C), ⟪P y, a⟫_ℂ = ⟪y, (a : H)⟫_ℂ := fun y a => ContinuousLinearMap.adjoint_inner_left ι a y
  have hP' : ∀ (a : C) y, ⟪(a : H), y⟫_ℂ = ⟪a, P y⟫_ℂ := fun a y => (ContinuousLinearMap.adjoint_inner_right ι a y).symm
  have nP : ∀ y, ‖P y‖ ≤ ‖y‖ := fun y => by
    have h := hP y (P y)
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖P y‖ ^ 2 ≤ ‖y‖ * ‖P y‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) y ((P y : C) : H)
      rw [← h] at this
      simpa using this
    by_contra e
    push Not at e
    nlinarith [norm_nonneg y, norm_nonneg (P y)]
  have eP : ∀ a : C, P (a : H) = a := fun a => by
    refine ext_inner_right ℂ fun b => ?_
    rw [hP]; rfl
  let R : H →L[ℂ] H := ι ∘L R₁ ∘L P
  have hR : ∀ x, R x = (R₁ (P x) : H) := fun _ => rfl
  have sR : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := fun x y => by
    rw [hR, hR, hP', s1, ← hP]
  have eT : ∀ c : D, R (T c) = c := fun c => by
    have : P (T c) = T' c := eP (T' c)
    rw [hR, this, e1]; rfl
  refine ⟨R, ?_, fun c => ?_, ?_, fun c => (R₁ (P c)).2, fun c h => ?_, eT, fun A hA hw c hc => ?_⟩
  · exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun x y => sR x y
  · rw [hR, hP']; exact p1 _
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [hR, one_mul]
    exact ((n1 _).trans_eq (one_mul _)).trans (nP x)
  · have : P c = 0 := by
      have := hP' (P c) c
      rw [h _ (P c).2] at this
      exact inner_self_eq_zero.1 this.symm
    rw [hR, this, map_zero]; rfl
  · let cc : C := ⟨c, hc⟩
    have key : ∀ x : C, R (A x) = A (R x) := fun x => by
      refine dn.induction_on (p := fun x : C => R (A x) = A (R x)) x ?_ ?_
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · intro a
        have h0 : R (A (T a)) - A a = 0 := den _ (C.sub_mem (R₁ _).2 (hA _ (hD a.2))) fun c' => by
          rw [inner_sub_left, sR, eT, hw, sub_self]
        show R (A (T a)) = A (R (T a))
        rw [eT, sub_eq_zero.1 h0]
    exact key cc
end TwistedTraceFormula.BumpSmoothing
end
end
section
open Filter Topology Set Polynomial
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
namespace SpectralPartitionOfUnity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma spec_sub (R : H →L[ℂ] H) (hs : IsSelfAdjoint R) (hp : ∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ)
    (hn : ‖R‖ ≤ 1) : spectrum ℝ R ⊆ Icc 0 1 := by
  intro x hx
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : Subsingleton (H →L[ℂ] H) := inferInstance
    simp [spectrum.of_subsingleton] at hx
  have h0 : 0 ≤ R := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    exact ⟨hs, fun c => by simpa [ContinuousLinearMap.reApplyInnerSelf] using hp c⟩
  refine ⟨spectrum_nonneg_of_nonneg h0 hx, ?_⟩
  have h1 := spectrum.norm_le_norm_of_mem hx
  have h2 : ‖x‖ ≤ 1 := h1.trans hn
  exact (le_abs_self x).trans (by simpa using h2)

lemma aeval_mem_and_commute_of_invariant (R L : H →L[ℂ] H) (C : Submodule ℂ H) (hRC : ∀ c ∈ C, R c ∈ C)
    (hLC : ∀ c ∈ C, L c ∈ C) (hcomm : ∀ c ∈ C, R (L c) = L (R c)) (p : ℝ[X]) :
    ∀ c ∈ C, (aeval R p) c ∈ C ∧ L ((aeval R p) c) = (aeval R p) (L c) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro c hc
    have e : ∀ v : H, (aeval R (Polynomial.C a)) v = (a : ℂ) • v := by
      intro v
      simp [Algebra.algebraMap_eq_smul_one]
    rw [e, e]
    exact ⟨C.smul_mem _ hc, by simp⟩
  | add p q hp hq =>
    intro c hc
    obtain ⟨a1, a2⟩ := hp c hc
    obtain ⟨b1, b2⟩ := hq c hc
    simp only [map_add, ContinuousLinearMap.add_apply]
    exact ⟨C.add_mem a1 b1, by rw [a2, b2]⟩
  | monomial n a ih =>
    intro c hc
    have e : ∀ v : H, (aeval R (Polynomial.C a * X ^ (n + 1))) v
        = (aeval R (Polynomial.C a * X ^ n)) (R v) := by
      intro v
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      rfl
    rw [e, e]
    obtain ⟨a1, a2⟩ := ih (R c) (hRC c hc)
    exact ⟨a1, by rw [a2, hcomm c hc]⟩

lemma approx (R : H →L[ℂ] H) (hs : IsSelfAdjoint R) (hspec : spectrum ℝ R ⊆ Icc 0 1)
    (χ : ℝ → ℝ) (hχ : Continuous χ) :
    ∃ p : ℕ → ℝ[X], Tendsto (fun n => aeval R (p n)) atTop (𝓝 (cfc χ R)) := by
  have h : ∀ n : ℕ, ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - χ x| < 1 / ((n : ℝ) + 1) :=
    fun n => exists_polynomial_near_of_continuousOn 0 1 χ hχ.continuousOn _ (by positivity)
  choose p hp using h
  refine ⟨p, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [← cfc_polynomial (p n) R hs, ← cfc_sub (fun x => (p n).eval x) χ R (by fun_prop) hχ.continuousOn]
  refine norm_cfc_le (by positivity) (fun x hx => ?_)
  exact (hp n x (hspec hx)).le

lemma part1 (R L : H →L[ℂ] H) (C : Submodule ℂ H) (hs : IsSelfAdjoint R)
    (hspec : spectrum ℝ R ⊆ Icc 0 1) (hC : IsClosed (C : Set H)) (hRC : ∀ c ∈ C, R c ∈ C)
    (hLC : ∀ c ∈ C, L c ∈ C) (hcomm : ∀ c ∈ C, R (L c) = L (R c)) (χ : ℝ → ℝ)
    (hχ : Continuous χ) (c : H) (hc : c ∈ C) : cfc χ R c ∈ C ∧ L (cfc χ R c) = cfc χ R (L c) := by
  obtain ⟨p, hp⟩ := approx R hs hspec χ hχ
  have ev : ∀ v : H, Tendsto (fun n => (aeval R (p n)) v) atTop (𝓝 (cfc χ R v)) := fun v =>
    ((ContinuousLinearMap.apply ℂ H v).continuous.tendsto _).comp hp
  have ok := fun n => aeval_mem_and_commute_of_invariant R L C hRC hLC hcomm (p n) c hc
  refine ⟨hC.mem_of_tendsto (ev c) (Eventually.of_forall fun n => (ok n).1), ?_⟩
  have t1 : Tendsto (fun n => L ((aeval R (p n)) c)) atTop (𝓝 (L (cfc χ R c))) :=
    (L.continuous.tendsto _).comp (ev c)
  refine tendsto_nhds_unique t1 ?_
  simp_rw [fun n => (ok n).2]
  exact ev (L c)

lemma core {ι : Type} (s : Finset ι) (P : ι → H →L[ℂ] H) (hP : ∀ j, IsSelfAdjoint (P j))
    (A : H →L[ℂ] H) (hsum : ∑ j ∈ s, P j * P j * A = A) (w : H) :
    ∑ j ∈ s, ‖P j (A w)‖ ^ 2 = ‖A w‖ ^ 2 := by
  have e : ∀ j, ‖P j (A w)‖ ^ 2 = RCLike.re ⟪P j (P j (A w)), A w⟫_ℂ := by
    intro j
    rw [@norm_sq_eq_re_inner ℂ]
    exact congrArg _ ((hP j).isSymmetric (P j (A w)) (A w)).symm
  have h2 : ∑ j ∈ s, P j (P j (A w)) = A w := by
    have := congrArg (fun F : H →L[ℂ] H => F w) hsum
    simpa [ContinuousLinearMap.sum_apply] using this
  simp_rw [e]
  rw [← map_sum, ← sum_inner, h2, @norm_sq_eq_re_inner ℂ]

lemma bound {ι : Type} (s : Finset ι) (P : ι → H →L[ℂ] H) (hP : ∀ j, IsSelfAdjoint (P j))
    (A : H →L[ℂ] H) (hsum : ∑ j ∈ s, P j * P j * A = A) (L : H →L[ℂ] H) (c : H) (B : ℝ)
    (hB : 0 ≤ B) (hLA : L (A c) = A (L c)) (hcomm : ∀ j, L (P j (A c)) = P j (L (A c)))
    (hb : ∀ j ∈ s, ‖L (P j (A c))‖ ≤ B * ‖P j (A c)‖) : ‖L (A c)‖ ≤ B * ‖A c‖ := by
  have h1 := core s P hP A hsum (L c)
  have h2 := core s P hP A hsum c
  rw [← hLA] at h1
  have h3 : ‖L (A c)‖ ^ 2 ≤ (B * ‖A c‖) ^ 2 := by
    rw [← h1, mul_pow, ← h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← hcomm j, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb j hj) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

lemma exists_sq_partition_of_unity (T : Set ℝ) (hT : IsCompact T) (U : ℝ → Set ℝ) (hU : ∀ t ∈ T, U t ∈ 𝓝 t) :
    ∃ (ι : Type) (_ : Fintype ι) (ρ : ι → ℝ → ℝ), (∀ j, Continuous (ρ j)) ∧
      (∀ j, ∃ t ∈ T, ∀ u, ρ j u ≠ 0 → u ∈ U t) ∧ ∀ u ∈ T, ∑ j, ρ j u * ρ j u = 1 := by
  obtain ⟨t, htT, hcov⟩ := hT.elim_nhds_subcover (fun x => interior (U x))
    (fun x hx => interior_mem_nhds.2 (hU x hx))
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate hT.isClosed
    (fun i : t => interior (U i)) (fun _ => isOpen_interior) (by
      intro x hx
      have := hcov hx
      simpa [mem_iUnion] using this)
  refine ⟨t, inferInstance, fun i u => √(f i u), fun i => (f i).continuous.sqrt, ?_, ?_⟩
  · intro j
    refine ⟨j, htT j j.2, fun u hu => ?_⟩
    have h0 : f j u ≠ 0 := fun h => hu (by simp [h])
    exact interior_subset (hf j (subset_tsupport _ h0))
  · intro u hu
    have := f.sum_eq_one hu
    rw [finsum_eq_sum_of_fintype] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (f.nonneg i u)

end SpectralPartitionOfUnity
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Matrix.Norms.Operator InnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange
variable {N : ℕ}
abbrev SquareComplexMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
theorem gc_right (μ : Measure (GC N)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have h1 : (LocalHarmonicAnalysis.Lr.A.νG (𝕜 := ℂ) (n := N) (Measure.addHaar : Measure (Fin N → Fin N → ℂ))).IsHaarMeasure := LocalHarmonicAnalysis.Lr.A.νG_haar _
  have h2 : (LocalHarmonicAnalysis.Lr.A.νG (𝕜 := ℂ) (n := N) (Measure.addHaar : Measure (Fin N → Fin N → ℂ))).IsMulRightInvariant := LocalHarmonicAnalysis.Lr.A.νG_right _
  rw [Measure.isMulLeftInvariant_eq_smul μ (LocalHarmonicAnalysis.Lr.A.νG (𝕜 := ℂ) (n := N) (Measure.addHaar : Measure (Fin N → Fin N → ℂ)))]
  infer_instance
def qF (M : SquareComplexMatrix N) : ℝ := (trace ((M - 1)ᴴ * (M - 1))).re
theorem qF_eq_sum_norm_sq (M : SquareComplexMatrix N) : qF M = ∑ i, ∑ j, ‖(M - 1) i j‖ ^ 2 := by
  rw [qF, trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _
theorem norm_sub_one_apply_sq_le_qF (M : SquareComplexMatrix N) (i j) : ‖(M - 1) i j‖ ^ 2 ≤ qF M := by
  rw [qF_eq_sum_norm_sq]
  refine (Finset.single_le_sum (f := fun j => ‖(M - 1) i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖(M - 1) i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
theorem auxQuadraticFunction_one : qF (1 : SquareComplexMatrix N) = 0 := by simp [qF]
theorem qF_nonneg (M : SquareComplexMatrix N) : 0 ≤ qF M := by rw [qF_eq_sum_norm_sq]; positivity
theorem contDiff_qF : ContDiff ℝ (⊤ : ℕ∞) (qF (N := N)) := by
  have e : qF (N := N) = fun M => ∑ i, ∑ j, ‖(M - 1) i j‖ ^ 2 := funext qF_eq_sum_norm_sq
  rw [e]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have l : ContDiff ℝ (⊤ : ℕ∞) fun M : SquareComplexMatrix N => M i j :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff
  have : ContDiff ℝ (⊤ : ℕ∞) fun M : SquareComplexMatrix N => (M - 1) i j := by simpa [Matrix.sub_apply] using l.sub contDiff_const
  exact this.norm_sq ℝ
theorem qF_conj_of_mem_K {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) (x : GC N) : qF ((k * x * k⁻¹ : GC N) : SquareComplexMatrix N) = qF (x : SquareComplexMatrix N) := by
  have h1 : (k : SquareComplexMatrix N)ᴴ * k = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  have h2 : ((k⁻¹ : GC N) : SquareComplexMatrix N) = (k : SquareComplexMatrix N)ᴴ := Units.inv_eq_of_mul_eq_one_left h1
  have h3 : (k : SquareComplexMatrix N) * (k : SquareComplexMatrix N)ᴴ = 1 := mul_eq_one_comm.1 h1
  have e : ((k * x * k⁻¹ : GC N) : SquareComplexMatrix N) - 1 = (k : SquareComplexMatrix N) * ((x : SquareComplexMatrix N) - 1) * (k : SquareComplexMatrix N)ᴴ := by
    rw [Units.val_mul, Units.val_mul, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h3]
  have e2 : ((k : SquareComplexMatrix N) * ((x : SquareComplexMatrix N) - 1) * (k : SquareComplexMatrix N)ᴴ)ᴴ * ((k : SquareComplexMatrix N) * ((x : SquareComplexMatrix N) - 1) * (k : SquareComplexMatrix N)ᴴ) =
      (k : SquareComplexMatrix N) * (((x : SquareComplexMatrix N) - 1)ᴴ * ((x : SquareComplexMatrix N) - 1)) * (k : SquareComplexMatrix N)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (k : SquareComplexMatrix N)ᴴ (k : SquareComplexMatrix N), h1, Matrix.one_mul]
  rw [qF, qF, e, e2, trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
theorem isCompact_qF_le (ε : ℝ) : IsCompact {M : SquareComplexMatrix N | qF M ≤ ε} := by
  have hb : IsCompact (Set.pi univ fun i : Fin N => Set.pi univ fun j : Fin N =>
      Metric.closedBall ((1 : SquareComplexMatrix N) i j) (Real.sqrt ε)) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset hb (isClosed_le contDiff_qF.continuous continuous_const) fun M hM i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact Real.le_sqrt_of_sq_le ((norm_sub_one_apply_sq_le_qF M i j).trans hM)
theorem q_near {U : Set (GC N)} (hU : U ∈ 𝓝 (1 : GC N)) : ∃ ε : ℝ, 0 < ε ∧ ∀ x : GC N, qF (x : SquareComplexMatrix N) < ε → x ∈ U := by
  obtain ⟨V, hV, s⟩ := mem_comap.1 ((SymmetricComplexGL N).emb.isInducing.nhds_eq_comap 1 ▸ hU)
  have e : (SymmetricComplexGL N).r 1 = 1 := map_one _
  rw [e] at hV
  have hc : Continuous fun f : Fin N → Fin N → ℂ => (of f : SquareComplexMatrix N) := continuous_id
  have hV' : (fun f : Fin N → Fin N → ℂ => (of f : SquareComplexMatrix N)) ⁻¹' V ∈ 𝓝 (of.symm (1 : SquareComplexMatrix N)) :=
    hc.continuousAt.preimage_mem_nhds (by rw [Equiv.apply_symm_apply]; exact hV)
  obtain ⟨δ, d0, hδ⟩ := Metric.mem_nhds_iff.1 hV'
  refine ⟨δ ^ 2, by positivity, fun x hx => s ?_⟩
  have : of.symm (x : SquareComplexMatrix N) ∈ Metric.ball (of.symm (1 : SquareComplexMatrix N)) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff d0]
    intro i
    rw [dist_pi_lt_iff d0]
    intro j
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 d0.le ((norm_sub_one_apply_sq_le_qF (x : SquareComplexMatrix N) i j).trans_lt hx)
  have h3 := hδ this
  rw [Set.mem_preimage, Equiv.apply_symm_apply] at h3
  exact h3
def bq (ε : ℝ) (M : SquareComplexMatrix N) : ℝ := Real.smoothTransition (1 - qF M / ε)
theorem contDiff_bq (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bq (N := N) ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_qF.div_const _))
theorem qF_lt_of_bq_ne_zero {ε : ℝ} (h : 0 < ε) {M : SquareComplexMatrix N} (e : bq ε M ≠ 0) : qF M < ε := by
  by_contra c
  exact e (Real.smoothTransition.zero_of_nonpos (by
    have : 1 ≤ qF M / ε := (one_le_div h).2 (not_lt.1 c)
    linarith))
def bs (ε : ℝ) (x : GC N) : ℝ := bq ε (x : SquareComplexMatrix N) * bq ε ((x⁻¹ : GC N) : SquareComplexMatrix N)
theorem smooth_bs (ε : ℝ) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x : GC N => (bs ε x : ℂ) := by
  have h1 : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x : GC N => bq ε (x : SquareComplexMatrix N) := (smooth_r₂ (L := (SymmetricComplexGL N).toLG)).comp (contDiff_bq ε)
  have h2 := (h1.prod h1.inv).comp (f := fun p : ℝ × ℝ => ((p.1 * p.2 : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_snd))
  exact h2
theorem hasCompactSupport_bs {ε : ℝ} (h : 0 < ε) : HasCompactSupport (bs (N := N) ε) := by
  have hQ := isCompact_qF_le (N := N) ε
  have hC := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hQ.prod (hQ.image MulOpposite.continuous_op))
  refine HasCompactSupport.intro hC fun x hx => ?_
  by_contra e
  exact hx ⟨(qF_lt_of_bq_ne_zero h (left_ne_zero_of_mul e)).le, ((x⁻¹ : GC N) : SquareComplexMatrix N), (qF_lt_of_bq_ne_zero h (right_ne_zero_of_mul e)).le, rfl⟩
theorem bump (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {U : Set (GC N)} (hU : U ∈ 𝓝 (1 : GC N)) :
    ∃ a : GC N → ℝ, IsSymmetricBump (SymmetricComplexGL N) a ∧ (∀ k ∈ (SymmetricComplexGL N).K, ∀ x, a (k * x * k⁻¹) = a x) ∧ ∫ x, a x ∂μ = 1 ∧ ∀ x, a x ≠ 0 → x ∈ U := by
  obtain ⟨ε, e0, hε⟩ := q_near hU
  have hc : Continuous (bs (N := N) ε) := by
    have : Continuous fun x => ((bs (N := N) ε x : ℂ)).re := Complex.continuous_re.comp (smooth_bs ε).cont
    simpa using this
  have nn : ∀ x, 0 ≤ bs (N := N) ε x := fun x => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have p : 0 < ∫ x, bs (N := N) ε x ∂μ := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) hc (hasCompactSupport_bs e0)
    nn (by simp [bs, bq, auxQuadraticFunction_one, Real.smoothTransition.one])
  set c := ∫ x, bs (N := N) ε x ∂μ
  have hin : ∀ x, ((x⁻¹ : GC N)⁻¹ : GC N) = x := inv_inv
  refine ⟨fun x => c⁻¹ * bs ε x, ⟨?_, ?_, fun x => mul_nonneg (inv_pos.2 p).le (nn x), fun x => ?_⟩, fun k hk x => ?_, ?_, fun x hx => ?_⟩
  · have := (smooth_bs (N := N) ε).comp (f := fun z : ℂ => ((c⁻¹ : ℝ) : ℂ) * z) (contDiff_const.mul contDiff_id)
    have t : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x : GC N => ((c⁻¹ * bs ε x : ℝ) : ℂ) := by simpa using this
    exact t
  · exact (hasCompactSupport_bs e0).mul_left
  · simp only [bs, inv_inv, mul_comm (bq ε ((x : GC N) : SquareComplexMatrix N))]
  · have h1 := qF_conj_of_mem_K hk x
    have h2 := qF_conj_of_mem_K hk x⁻¹
    have e : (k * x * k⁻¹)⁻¹ = k * x⁻¹ * k⁻¹ := by group
    simp only [bs, bq, e, h1, h2]
  · rw [integral_const_mul, inv_mul_cancel₀ p.ne']
  · exact hε x (qF_lt_of_bq_ne_zero e0 (left_ne_zero_of_mul (right_ne_zero_of_mul hx)))
end TwistedTraceFormula.BumpSmoothing
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (π : UnitaryContinuousRep (GC N))
  (Z : Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π))
structure IsSymmetricCommuting : Prop where
  sym : ∀ u v, ⟪(Z u).1, v.1⟫_ℂ = ⟪u.1, (Z v).1⟫_ℂ
  rho : ∀ (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) g, (Z ⟨π.ρ g v, rho_mem v.2 g⟩).1 = π.ρ g (Z v).1
variable (δ) in
def smD : Submodule ℂ (CH π δ) where
  carrier := {c | ∀ p, c p ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π}
  add_mem' h h' p := (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π).add_mem (h p) (h' p)
  zero_mem' p := (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π).zero_mem
  smul_mem' z c h p := (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π).smul_mem z (h p)
def DD : Submodule ℂ (CH π δ) := CoK w π ⊓ smD δ π
def TT : DD w π →ₗ[ℂ] CH π δ where
  toFun c := (WithLp.equiv 2 _).symm fun p => (Z ⟨c.1 p, c.2.2 p⟩).1
  map_add' a b := by
    ext p
    show (Z ⟨a.1 p + b.1 p, _⟩).1 = (Z ⟨a.1 p, _⟩).1 + (Z ⟨b.1 p, _⟩).1
    rw [← Submodule.coe_add, ← map_add]; rfl
  map_smul' z a := by
    ext p
    show (Z ⟨z • a.1 p, _⟩).1 = z • (Z ⟨a.1 p, _⟩).1
    rw [← Submodule.coe_smul, ← map_smul]; rfl
theorem TT_ap (c : DD w π) (p) : TT w π Z c p = (Z ⟨c.1 p, c.2.2 p⟩).1 := rfl
variable {π Z} (hZ : IsSymmetricCommuting π Z)
include hZ
theorem TT_mem (c : DD w π) : TT w π Z c ∈ CoK w π := fun g hg p => by
  have hc := c.2.1 g hg
  have e : (⟨c.1 p, c.2.2 p⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) = ∑ q, kA w g p q • (⟨π.ρ g (c.1 q), rho_mem (c.2.2 q) g⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :=
    Subtype.ext (by simp [hc p])
  rw [TT_ap, e, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
  exact Finset.sum_congr rfl fun q _ => congrArg _ (hZ.rho ⟨c.1 q, c.2.2 q⟩ g).symm
theorem TT_sym (c c' : DD w π) : ⟪TT w π Z c, (c' : CH π δ)⟫_ℂ = ⟪(c : CH π δ), TT w π Z c'⟫_ℂ := by
  simp only [PiLp.inner_apply, TT_ap]
  exact Finset.sum_congr rfl fun p _ => hZ.sym ⟨c.1 p, c.2.2 p⟩ ⟨c'.1 p, c'.2.2 p⟩
omit hZ
theorem DD_coe_mem_Cs (c : DD w π) : (fun p => (⟨c.1 p, c.2.2 p⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)) ∈ SmoothInvariantCochains π w :=
  (mem_Co w).2 fun k hk => funext fun p => c.2.1 k hk p
theorem TT_pos (hp : ∀ y ∈ SmoothInvariantCochains π w, ∑ p, ‖y p‖ ^ 2 ≤ (ip y (PP _ _ Z y)).re) (c : DD w π) :
    ‖(c : CH π δ)‖ ^ 2 ≤ RCLike.re ⟪(c : CH π δ), TT w π Z c⟫_ℂ := by
  have h := hp _ (DD_coe_mem_Cs w c)
  have n : ‖(c : CH π δ)‖ ^ 2 = ∑ p, ‖(⟨c.1 p, c.2.2 p⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  rw [n]
  refine h.trans_eq ?_
  congr 1
  simp only [PiLp.inner_apply, TT_ap, ip_eq_sum_inner, PP_apply₂]
  rfl
theorem isClosed_CoK : IsClosed (CoK w π : Set (CH π δ)) := by
  have : (CoK w π : Set (CH π δ)) = ⋂ g ∈ (SymmetricComplexGL N).K, ⋂ p, {c : CH π δ | ∑ q, kA w g p q • π.ρ g (c q) = c p} := by
    ext c
    simp only [mem_iInter]
    rfl
  rw [this]
  refine isClosed_biInter fun g _ => isClosed_iInter fun p => isClosed_eq ?_ (by fun_prop)
  refine continuous_finsetSum _ fun q _ => ?_
  exact ((π.L g).continuous.comp (by fun_prop)).const_smul _
end TwistedTraceFormula.BumpSmoothing
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {π : UnitaryContinuousRep (GC N)}
  {Z : Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)} (hZ : IsSymmetricCommuting π Z) (μ : Measure (GC N)) [μ.IsHaarMeasure]
include hZ
theorem op_weak {α : GC N → ℂ} (hα : Integrable α μ) (u v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    ⟪π.op μ hα (Z u).1, v.1⟫_ℂ = ⟪π.op μ hα u.1, (Z v).1⟫_ℂ := by
  have h : ⟪v.1, π.op μ hα (Z u).1⟫_ℂ = ⟪(Z v).1, π.op μ hα u.1⟫_ℂ := by
    show ⟪v.1, ∫ x, α x • π.ρ x (Z u).1 ∂μ⟫_ℂ = ⟪(Z v).1, ∫ x, α x • π.ρ x u.1 ∂μ⟫_ℂ
    rw [← integral_inner (π.op_int hα _), ← integral_inner (π.op_int hα _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e := hZ.sym v ⟨π.ρ x u.1, rho_mem u.2 x⟩
    rw [hZ.rho] at e
    simp only [inner_smul_right]
    rw [show ⟪(Z v).1, π.ρ x u.1⟫_ℂ = ⟪v.1, π.ρ x (Z u).1⟫_ℂ from e]
  rw [← inner_conj_symm, h, inner_conj_symm]
variable [μ.IsMulRightInvariant] {a : GC N → ℝ} (h : IsSymmetricBump (SymmetricComplexGL N) a)
theorem op_comm_on_smoothVectors (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : (Z ⟨_, h.op_mem_smoothVectors μ v.1⟩).1 = h.op μ π (Z v).1 := by
  set e := (Z ⟨_, h.op_mem_smoothVectors μ v.1⟩).1 - h.op μ π (Z v).1 with he
  have : e ∈ {u | ⟪u, e⟫_ℂ = 0} := closure_minimal (fun u hu => by
    have h1 := hZ.sym ⟨_, h.op_mem_smoothVectors μ v.1⟩ ⟨u, hu.2⟩
    have h2 : ⟪h.op μ π (Z v).1, u⟫_ℂ = ⟪h.op μ π v.1, (Z ⟨u, hu.2⟩).1⟫_ℂ := op_weak hZ μ (h.int μ) v ⟨u, hu.2⟩
    show ⟪u, e⟫_ℂ = 0
    rw [← inner_conj_symm, he, inner_sub_left, h2]
    simp only at h1
    rw [h1, sub_self, map_zero]) (isClosed_eq (by fun_prop) continuous_const)
    (mem_closure_smooth_vectors (SymmetricComplexGL N) μ (W := ⊤) ⟨isClosed_univ, fun _ _ _ => trivial⟩ trivial)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
omit hZ
def bc (c : CH π δ) : CH π δ := (WithLp.equiv 2 _).symm fun p => h.op μ π (c p)
theorem bc_apply₂ (c : CH π δ) (p) : bc μ h c p = h.op μ π (c p) := rfl
theorem bc_mem_smD (c : CH π δ) : bc μ h c ∈ smD δ π := fun p => h.op_mem_smoothVectors μ _
theorem bc_mem_CoK (hK : ∀ k ∈ (SymmetricComplexGL N).K, ∀ x, a (k * x * k⁻¹) = a x) {c : CH π δ} (hc : c ∈ CoK w π) : bc μ h c ∈ CoK w π :=
  fun g hg p => by
    have := hc g hg p
    simp only [bc_apply₂, h.op_conj μ g (hK g hg)]
    rw [← this, map_sum]
    simp only [map_smul]
theorem inner_bc_symm (c c' : CH π δ) : ⟪bc μ h c, c'⟫_ℂ = ⟪c, bc μ h c'⟫_ℂ := by
  simp only [PiLp.inner_apply, bc_apply₂]
  exact Finset.sum_congr rfl fun p _ => h.op_sa μ _ _
include μ in
theorem bc_zero {v : CH π δ} (key : ∀ (a : GC N → ℝ) (h : IsSymmetricBump (SymmetricComplexGL N) a), (∀ k ∈ (SymmetricComplexGL N).K, ∀ x, a (k * x * k⁻¹) = a x) → bc μ h v = 0) :
    v = 0 := by
  ext p
  show v p = 0
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε e0 => ?_) (norm_nonneg _))
  have hU : {x : GC N | ‖π.ρ x (v p) - v p‖ ≤ ε} ∈ 𝓝 (1 : GC N) :=
    (((π.cont (v p)).sub continuous_const).norm.tendsto' 1 0 (by simp [π.one])).eventually_le_const e0
  obtain ⟨a, a1, a2, a3, a4⟩ := bump μ hU
  have h1 := a1.op_near μ (v p) a3 a4
  have h2 : a1.op μ π (v p) = 0 := by
    have := congrArg (fun c : CH π δ => c p) (key a a1 a2)
    exact this
  rw [h2, zero_sub, norm_neg] at h1
  linarith
include hZ μ
theorem segal (hp : ∀ y ∈ SmoothInvariantCochains π w, ∑ p, ‖y p‖ ^ 2 ≤ (ip y (PP _ _ Z y)).re) {v : CH π δ} (hv : v ∈ CoK w π)
    (ho : ∀ c : DD w π, ⟪v, TT w π Z c⟫_ℂ = 0) : v = 0 := by
  have key : ∀ (a : GC N → ℝ) (h : IsSymmetricBump (SymmetricComplexGL N) a), (∀ k ∈ (SymmetricComplexGL N).K, ∀ x, a (k * x * k⁻¹) = a x) → bc μ h v = 0 := fun a h hK => by
    let u : DD w π := ⟨bc μ h v, bc_mem_CoK w μ h hK hv, bc_mem_smD μ h v⟩
    let c : DD w π := ⟨bc μ h u.1, bc_mem_CoK w μ h hK u.2.1, bc_mem_smD μ h _⟩
    have e : TT w π Z c = bc μ h (TT w π Z u) := by
      ext p
      exact op_comm_on_smoothVectors hZ μ h ⟨u.1 p, u.2.2 p⟩
    have h0 := ho c
    rw [e, ← inner_bc_symm] at h0
    have h1 := TT_pos w hp u
    have h2 : ⟪(u : CH π δ), TT w π Z u⟫_ℂ = 0 := h0
    rw [h2] at h1
    simp only [map_zero] at h1
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (u : CH π δ)] : ‖(u : CH π δ)‖ = 0)
  exact bc_zero μ key
end TwistedTraceFormula.BumpSmoothing
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} (π : UnitaryContinuousRep (GC N))
  (μ : Measure (GC N)) [μ.IsHaarMeasure] {k : GC N → CochainMatrix N δ} (hk : Ker w k)
include hk
theorem ker_cont (P Q) : Continuous fun x => k x P Q := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨F, h1, h2⟩ := hk.sm P Q x
  exact ((h1.continuous.comp (SymmetricComplexGL N).emb.continuous).continuousAt (x := x)).congr (h2.mono fun y e => e.symm)
theorem ker_int (P Q) : Integrable (fun x => k x P Q) μ :=
  (ker_cont hk P Q).integrable_of_hasCompactSupport (hk.cs.comp_left (g := fun M : CochainMatrix N δ => M P Q) rfl)
def opA : CH π δ →L[ℂ] CH π δ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : CochainIndex N δ => π.E)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun p => ∑ q, (π.op μ (ker_int μ hk p q)) ∘L (ContinuousLinearMap.proj q)) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : CochainIndex N δ => π.E)).toContinuousLinearMap
theorem opA_apply_eq_sum (c : CH π δ) (p) : opA π μ hk c p = ∑ q, π.op μ (ker_int μ hk p q) (c q) := by
  show (∑ q, (π.op μ (ker_int μ hk p q)) ∘L (ContinuousLinearMap.proj q)) _ = _
  simp [_root_.sum_apply]
theorem fint (c : CH π δ) (p) : Integrable (fun x => ∑ q, k x p q • π.ρ x (c q)) μ :=
  integrable_finsetSum _ fun q _ => π.op_int (ker_int μ hk p q) (c q)
theorem opA_eq_opF (c : CH π δ) : opA π μ hk c = opF μ π k c := by
  ext p
  rw [opA_apply_eq_sum]
  show _ = ∫ x, ∑ q, k x p q • π.ρ x (c q) ∂μ
  rw [integral_finsetSum _ fun q _ => π.op_int (ker_int μ hk p q) (c q)]
  rfl
theorem opF_mem_CoK (c : CH π δ) : opF μ π k c ∈ CoK w π := fun g hg p => by
  have e : ∀ q, opF μ π k c q = ∫ x, ∑ r, k x q r • π.ρ x (c r) ∂μ := fun _ => rfl
  simp only [e]
  have h1 : ∀ q, kA w g p q • π.ρ g (∫ x, ∑ r, k x q r • π.ρ x (c r) ∂μ) =
      ∫ x, kA w g p q • π.ρ g (∑ r, k x q r • π.ρ x (c r)) ∂μ := fun q => by
    rw [integral_smul, ← π.L_apply, ← (π.L g).integral_comp_comm (fint π μ hk c q)]
    rfl
  simp only [h1]
  have hi : ∀ q ∈ Finset.univ, Integrable (fun x => kA w g p q • π.ρ g (∑ r, k x q r • π.ρ x (c r))) μ := fun q _ =>
    ((π.L g).integrable_comp (fint π μ hk c q)).smul _
  rw [← integral_finsetSum _ hi]
  rw [← integral_mul_left_eq_self (fun x => ∑ r, k x p r • π.ρ x (c r)) g]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hk.eqL g hg x, mul_apply, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_smul, π.mul]
  exact Finset.sum_comm
omit hk
variable {Z : Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)} (hZ : IsSymmetricCommuting π Z)
include hk hZ
theorem inner_opA_TT_left (c c' : DD w π) : ⟪opA π μ hk (TT w π Z c), (c' : CH π δ)⟫_ℂ = ⟪opA π μ hk c.1, TT w π Z c'⟫_ℂ := by
  simp only [PiLp.inner_apply, opA_apply_eq_sum, sum_inner]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    op_weak hZ μ (ker_int μ hk p q) ⟨c.1 q, c.2.2 q⟩ ⟨c'.1 p, c'.2.2 p⟩
omit hk
variable [μ.IsMulRightInvariant]
include μ
theorem res_gen (hp : ∀ y ∈ SmoothInvariantCochains π w, ∑ p, ‖y p‖ ^ 2 ≤ (ip y (PP _ _ Z y)).re) :
    ∃ R : CH π δ →L[ℂ] CH π δ, IsSelfAdjoint R ∧ (∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ) ∧ ‖R‖ ≤ 1 ∧ (∀ c, R c ∈ CoK w π) ∧
      (∀ c, (∀ c' ∈ CoK w π, ⟪c', c⟫_ℂ = 0) → R c = 0) ∧ (∀ c : DD w π, R (TT w π Z c) = c) ∧
      ∀ k, Ker w k → ∀ c ∈ CoK w π, R (opF μ π k c) = opF μ π k (R c) := by
  obtain ⟨R, a1, a2, a3, a4, a5, a6, a7⟩ := res_abs (CoK w π) (isClosed_CoK w) (DD w π) inf_le_left (TT w π Z)
    (TT_mem w hZ) (TT_sym w hZ) (TT_pos w hp) fun v hv ho => segal w hZ μ hp hv ho
  refine ⟨R, a1, a2, a3, a4, a5, a6, fun k hk c hc => ?_⟩
  have := a7 (opA π μ hk) (fun c _ => by rw [opA_eq_opF]; exact opF_mem_CoK π μ hk c) (inner_opA_TT_left π μ hk hZ) c hc
  simpa only [opA_eq_opF] using this
def InvariantCochainOperator (c : DD w π) : DD w π := ⟨TT w π Z c, TT_mem w hZ c, fun p => (Z _).2⟩
variable {a : GC N → ℝ} (h : IsSymmetricBump (SymmetricComplexGL N) a) (hK : ∀ k ∈ (SymmetricComplexGL N).K, ∀ x, a (k * x * k⁻¹) = a x)
def bD (c : DD w π) : DD w π := ⟨bc μ h c.1, bc_mem_CoK w μ h hK c.2.1, bc_mem_smD μ h _⟩
theorem TD_bD_comm (c : DD w π) : InvariantCochainOperator π hZ (bD π μ h hK c) = bD π μ h hK (InvariantCochainOperator π hZ c) :=
  Subtype.ext (by ext p; exact op_comm_on_smoothVectors hZ μ h ⟨c.1 p, c.2.2 p⟩)
theorem TD_iterate_bD_comm (m : ℕ) (c : DD w π) : (InvariantCochainOperator π hZ)^[m] (bD π μ h hK c) = bD π μ h hK ((InvariantCochainOperator π hZ)^[m] c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, TD_bD_comm]
omit h hK
theorem dn_gen (hp : ∀ y ∈ SmoothInvariantCochains π w, ∑ p, ‖y p‖ ^ 2 ≤ (ip y (PP _ _ Z y)).re) (m : ℕ) : ∀ v ∈ CoK w π,
    (∀ c : DD w π, ⟪v, (((InvariantCochainOperator π hZ)^[m] c : DD w π) : CH π δ)⟫_ℂ = 0) → v = 0 := by
  induction m with
  | zero =>
    intro v hv ho
    refine bc_zero μ fun a h hK => ?_
    let u : DD w π := ⟨bc μ h v, bc_mem_CoK w μ h hK hv, bc_mem_smD μ h v⟩
    have h0 : ⟪v, bc μ h u.1⟫_ℂ = 0 := ho (bD π μ h hK u)
    rw [← inner_bc_symm] at h0
    exact inner_self_eq_zero.1 h0
  | succ m ih =>
    intro v hv ho
    refine bc_zero μ fun a h hK => ?_
    let u : DD w π := ⟨bc μ h v, bc_mem_CoK w μ h hK hv, bc_mem_smD μ h v⟩
    have h0 : TT w π Z u = 0 := ih _ (TT_mem w hZ u) fun c => by
      rw [TT_sym w hZ]
      show ⟪bc μ h v, TT w π Z ((InvariantCochainOperator π hZ)^[m] c)⟫_ℂ = 0
      rw [inner_bc_symm]
      have e := ho (bD π μ h hK c)
      rw [TD_iterate_bD_comm, Function.iterate_succ_apply'] at e
      exact e
    have h1 := TT_pos w hp u
    rw [h0, inner_zero_right, map_zero] at h1
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (u : CH π δ)] : ‖(u : CH π δ)‖ = 0)
end TwistedTraceFormula.BumpSmoothing
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.BumpSmoothing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (π : UnitaryContinuousRep (GC N))
def tv : Module.End ℂ (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) := ((1 + w.cas : ℝ) : ℂ) • 1 - CasimirOnSmoothVectors (SymmetricComplexGL N) π
theorem coe_tv_eq_smul_sub_Cas (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : (tv w π v).1 = ((1 + w.cas : ℝ) : ℂ) • v.1 - (CasimirOnSmoothVectors (SymmetricComplexGL N) π v).1 := rfl
theorem CZ_tv : IsSymmetricCommuting π (tv w π) := ⟨fun u v => by
    have h : ⟪(CasimirOnSmoothVectors (SymmetricComplexGL N) π u).1, v.1⟫_ℂ = ⟪u.1, (CasimirOnSmoothVectors (SymmetricComplexGL N) π v).1⟫_ℂ := Cas_sym u v
    simp only [coe_tv_eq_smul_sub_Cas, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h, Complex.conj_ofReal],
  fun v g => by simp only [coe_tv_eq_smul_sub_Cas, Cas_rho, map_sub, map_smul]⟩
theorem sum_norm_sq_le_re_ip_tv (y : Finset (Sy.ιP N) × δ → SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) (hy : y ∈ SmoothInvariantCochains π w) :
    ∑ p, ‖y p‖ ^ 2 ≤ (ip y (PP _ _ (tv w π) y)).re := by
  have e : PP _ _ (tv w π) y = y + ((w.cas : ℂ) • y - PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) y) := funext fun p => Subtype.ext (by
    simp only [PP_apply₂, coe_tv_eq_smul_sub_Cas, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul]
    push_cast
    rw [add_smul, one_smul]
    abel)
  rw [e, map_add, lap w hy, ip_self_eq_sum_norm_sq, ip_self_eq_sum_norm_sq, ip_self_eq_sum_norm_sq, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re]
  have n1 : 0 ≤ ∑ p, ‖ds π w y p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have n2 : 0 ≤ ∑ p, ‖dd π w y p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith
theorem TT_lap (c : DD w π) : TT w π (tv w π) c = c.1 + Lap w π c.1 := by
  ext p
  show (tv w π ⟨c.1 p, c.2.2 p⟩).1 = c.1 p + ((w.cas : ℂ) • c.1 p - _)
  rw [coe_tv_eq_smul_sub_Cas, Cas_coe]
  push_cast
  rw [add_smul, one_smul]
  abel
theorem iterate_add_laplacian_eq_iterate_TD (c : DD w π) (j : ℕ) :
    (fun x => x + Lap w π x)^[j] c.1 = (((InvariantCochainOperator π (CZ_tv w π))^[j] c : DD w π) : CH π δ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (TT_lap w π _).symm
end TwistedTraceFormula.BumpSmoothing
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates BumpSmoothing
variable {N : ℕ}
theorem res : ∀ N, TwistedTraceFormula.Res (N := N) := fun N δ _ _ w μ hμ π => by
  have := gc_right μ
  obtain ⟨R, a1, a2, a3, a4, a5, a6, a7⟩ := res_gen π μ (CZ_tv w π) (sum_norm_sq_le_re_ip_tv w π)
  exact ⟨R, { sa := a1, nonneg := a2, le_one := a3, inv := fun c _ => a4 c, perp := a5
              res := fun c hc hs => by
                have := a6 ⟨c, hc, hs⟩
                rwa [TT_lap] at this
              comm := a7
              dn := fun m v hv ho => dn_gen π μ (CZ_tv w π) (sum_norm_sq_le_re_ip_tv w π) m v hv fun c => by
                have := ho c.1 c.2.1 fun j _ => by
                  rw [iterate_add_laplacian_eq_iterate_TD w π c j]
                  exact ((InvariantCochainOperator π (CZ_tv w π))^[j] c).2.2
                rwa [iterate_add_laplacian_eq_iterate_TD w π c m] at this }⟩
end TwistedTraceFormula
end
end
section
open Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
def LocGlob : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (C : Submodule ℂ H)
  (L : H →L[ℂ] H), IsSelfAdjoint R → (∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ) → ‖R‖ ≤ 1 → IsClosed (C : Set H) → (∀ c ∈ C, R c ∈ C) →
  (∀ c ∈ C, L c ∈ C) → (∀ c ∈ C, R (L c) = L (R c)) →
  (∀ (χ : ℝ → ℝ), Continuous χ → ∀ c ∈ C, cfc χ R c ∈ C ∧ L (cfc χ R c) = cfc χ R (L c)) ∧
  ∀ (T : Set ℝ) (B : ℝ), IsCompact T → T ⊆ Icc 0 1 → 0 ≤ B →
    (∀ t ∈ T, ∃ U ∈ 𝓝 t, ∀ χ : ℝ → ℝ, Continuous χ → (∀ u, χ u ≠ 0 → u ∈ U) → ∀ c ∈ C, ‖L (cfc χ R c)‖ ≤ B * ‖cfc χ R c‖) →
    ∀ χ₀ : ℝ → ℝ, Continuous χ₀ → (∀ u ∈ Icc (0 : ℝ) 1, χ₀ u ≠ 0 → u ∈ T) → ∀ c ∈ C, ‖L (cfc χ₀ R c)‖ ≤ B * ‖cfc χ₀ R c‖
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
def pL {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : H →L[ℂ] H) : H →L[ℂ] H :=
  (4 : ℂ) • F ^ 2 - (6 : ℂ) • F ^ 4 + (4 : ℂ) • F ^ 6 - F ^ 8
def pL' {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : H →L[ℂ] H) : H →L[ℂ] H :=
  (4 : ℂ) • F - (6 : ℂ) • F ^ 3 + (4 : ℂ) • F ^ 5 - F ^ 7
def AbstractContraction : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (C : Submodule ℂ H)
  (F A Qf : H →L[ℂ] H) (a b e γ D₃ : ℝ), IsSelfAdjoint R → (∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ) → ‖R‖ ≤ 1 → IsClosed (C : Set H) →
  (∀ c ∈ C, R c ∈ C) → (∀ c ∈ C, R c = 0 → c = 0) → (∀ c ∈ C, F c ∈ C) → (∀ c ∈ C, A c ∈ C) → (∀ c ∈ C, Qf c ∈ C) →
  (∀ c ∈ C, R (F c) = F (R c)) → (∀ c ∈ C, R (Qf c) = Qf (R c)) →
  (∀ u ∈ C, ∀ v ∈ C, ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ) → (∀ z ∈ C, ‖A z‖ ≤ ‖z‖) → (∀ z ∈ C, ‖F z - A z‖ ≤ a * ‖z‖) →
  (∀ (χ : ℝ → ℝ) (t₀ : ℝ), Continuous χ → 0 < t₀ → t₀ ≤ 1 → (∀ t, χ t ≠ 0 → t₀ ≤ t) → ∀ c ∈ C,
    ‖cfc χ R c - F (cfc χ R c)‖ ≤ b * Real.sqrt ((1 - t₀) / t₀) * ‖cfc χ R c‖) →
  (∀ z ∈ C, ‖Qf z‖ ≤ e * ‖z‖) → (∀ z ∈ C, R (Qf z) = F (z - R z)) →
  0 ≤ a → a ≤ 1 / 4 → 0 < b → 0 < e → 0 < γ → 0 < D₃ → 64 * e ≤ D₃ → γ * D₃ ≤ 1 → 64 * γ * e ≤ 1 → 65 * a ≤ γ ^ 2 / (4 * (81 * b ^ 4)) →
  ∀ x ∈ C, ‖(pL F - γ • (Qf * pL' F)) x‖ ≤ ‖x‖ ∧
    (∀ c : ℝ, 0 < c → ∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) →
      ‖(pL F - γ • (Qf * pL' F)) (cfc g R x)‖ ≤ (1 - min (γ * c / 4) (min (γ ^ 2 / (16 * (81 * b ^ 4))) (1 / 32))) * ‖cfc g R x‖) ∧
    (R x = x → (pL F - γ • (Qf * pL' F)) x = x)
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis

theorem locGlob : LocGlob := by
  intro H _ _ _ R C L hs hp hn hC hRC hLC hcomm
  have hspec := SpectralPartitionOfUnity.spec_sub R hs hp hn
  have p1 : ∀ (χ : ℝ → ℝ), Continuous χ → ∀ c ∈ C, cfc χ R c ∈ C ∧ L (cfc χ R c) = cfc χ R (L c) :=
    fun χ hχ c hc => SpectralPartitionOfUnity.part1 R L C hs hspec hC hRC hLC hcomm χ hχ c hc
  refine ⟨p1, ?_⟩
  intro T B hT hT1 hB hloc χ₀ hχ₀ hsupp c hc
  choose! U hU hP using hloc
  obtain ⟨ι, _, ρ, hρc, hρs, hρ1⟩ := SpectralPartitionOfUnity.exists_sq_partition_of_unity T hT U hU
  have hz := p1 χ₀ hχ₀ c hc
  have e1 : ∀ j, cfc (ρ j) R * cfc (ρ j) R * cfc χ₀ R = cfc (fun x => ρ j x * ρ j x * χ₀ x) R := by
    intro j
    rw [cfc_mul (fun x => ρ j x * ρ j x) χ₀ R ((hρc j).mul (hρc j)).continuousOn hχ₀.continuousOn,
      cfc_mul (ρ j) (ρ j) R (hρc j).continuousOn (hρc j).continuousOn]
  have e2 : ∀ j, cfc (ρ j) R (cfc χ₀ R c) = cfc (fun x => ρ j x * χ₀ x) R c := by
    intro j
    rw [cfc_mul (ρ j) χ₀ R (hρc j).continuousOn hχ₀.continuousOn]
    rfl
  refine SpectralPartitionOfUnity.bound Finset.univ (fun j => cfc (ρ j) R) (fun j => cfc_predicate _ _) (cfc χ₀ R) ?_
    L c B hB hz.2 ?_ ?_
  · simp_rw [e1]
    rw [← cfc_sum (fun j x => ρ j x * ρ j x * χ₀ x) R Finset.univ
      (fun j _ => ((hρc j).mul (hρc j)).mul hχ₀ |>.continuousOn)]
    refine cfc_congr fun u hu => ?_
    by_cases h0 : χ₀ u = 0
    · simp [h0]
    · have h1 := hρ1 u (hsupp u (hspec hu) h0)
      simp [← Finset.sum_mul, h1]
  · intro j
    exact (p1 (ρ j) (hρc j) _ hz.1).2
  · intro j _
    obtain ⟨t, ht, hu⟩ := hρs j
    simp only [e2]
    exact hP t ht _ ((hρc j).mul hχ₀) (fun u h => hu u (left_ne_zero_of_mul h)) c hc

end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
namespace FunctionalCalculusPerturbation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def IsSymmetricContraction (C : Submodule ℂ H) (B : H →L[ℂ] H) : Prop :=
  (∀ c ∈ C, B c ∈ C) ∧ (∀ u ∈ C, ∀ v ∈ C, ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ) ∧ ∀ z ∈ C, ‖B z‖ ≤ ‖z‖

lemma IsSymmetricContraction.sq {C : Submodule ℂ H} {B : H →L[ℂ] H} (h : IsSymmetricContraction C B) : IsSymmetricContraction C (B * B) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc => h1 _ (h1 c hc), fun u hu v hv => ?_, fun z hz => ?_⟩
  · change ⟪B (B u), v⟫_ℂ = ⟪u, B (B v)⟫_ℂ
    rw [h2 _ (h1 u hu) v hv, h2 u hu _ (h1 v hv)]
  · exact (h3 _ (h1 z hz)).trans (h3 z hz)

lemma IsSymmetricContraction.one_sub {C : Submodule ℂ H} {B : H →L[ℂ] H} (h : IsSymmetricContraction C B) : IsSymmetricContraction C (1 - B * B) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ap : ∀ z, (1 - B * B) z = z - B (B z) := fun z => rfl
  refine ⟨fun c hc => ?_, fun u hu v hv => ?_, fun z hz => ?_⟩
  · rw [ap]; exact C.sub_mem hc (h1 _ (h1 c hc))
  · rw [ap, ap, inner_sub_left, inner_sub_right, h2 _ (h1 u hu) v hv, h2 u hu _ (h1 v hv)]
  · rw [ap]
    have e : RCLike.re ⟪z, B (B z)⟫_ℂ = ‖B z‖ ^ 2 := by
      rw [← h2 z hz _ (h1 z hz)]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (B z)
    have e2 : ‖z - B (B z)‖ ^ 2 = ‖z‖ ^ 2 - 2 * ‖B z‖ ^ 2 + ‖B (B z)‖ ^ 2 := by
      rw [@norm_sub_sq ℂ]
      rw [e]
    have h4 := h3 _ (h1 z hz)
    have h5 : ‖B (B z)‖ ^ 2 ≤ ‖B z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h6 : ‖z - B (B z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖B z‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h6

lemma pert {C : Submodule ℂ H} {X Y : H →L[ℂ] H} {δ x y : ℝ} (hX : ∀ c ∈ C, X c ∈ C)
    (hY : ∀ c ∈ C, Y c ∈ C) (hd : ∀ z ∈ C, ‖X z - Y z‖ ≤ δ * ‖z‖) (hx : ∀ z ∈ C, ‖X z‖ ≤ x * ‖z‖)
    (hy : ∀ z ∈ C, ‖Y z‖ ≤ y * ‖z‖) (hx0 : 0 ≤ x) (hd0 : 0 ≤ δ) :
    ∀ z ∈ C, ‖(X * X) z - (Y * Y) z‖ ≤ (x + y) * δ * ‖z‖ := by
  intro z hz
  have e : (X * X) z - (Y * Y) z = X (X z - Y z) + (X (Y z) - Y (Y z)) := by
    change X (X z) - Y (Y z) = _
    rw [map_sub]
    abel
  rw [e]
  have a1 := hx _ (C.sub_mem (hX z hz) (hY z hz))
  have a2 := hd _ (hY z hz)
  have a3 := hd z hz
  have a4 := hy z hz
  calc _ ≤ ‖X (X z - Y z)‖ + ‖X (Y z) - Y (Y z)‖ := norm_add_le _ _
    _ ≤ x * (δ * ‖z‖) + δ * (y * ‖z‖) :=
      add_le_add (a1.trans (mul_le_mul_of_nonneg_left a3 hx0))
        (a2.trans (mul_le_mul_of_nonneg_left a4 hd0))
    _ = _ := by ring

lemma pL_eq_one_sub_pow_four (F : H →L[ℂ] H) :
    pL F = 1 - ((1 - F * F) * (1 - F * F)) * ((1 - F * F) * (1 - F * F)) := by
  simp only [pL]
  noncomm_ring
  module

lemma pL_eq_self_mul (F : H →L[ℂ] H) : pL F = F * pL' F := by
  simp only [pL, pL']
  noncomm_ring

lemma L_glob {C : Submodule ℂ H} {F A : H →L[ℂ] H} {a : ℝ} (hF : ∀ c ∈ C, F c ∈ C) (hA : IsSymmetricContraction C A)
    (hFA : ∀ z ∈ C, ‖F z - A z‖ ≤ a * ‖z‖) (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) :
    ∀ z ∈ C, ‖pL F z‖ ≤ (1 + 65 * a) * ‖z‖ := by
  have hF1 : ∀ z ∈ C, ‖F z‖ ≤ (5 / 4) * ‖z‖ := by
    intro z hz
    have h1 := hFA z hz
    have h2 := hA.2.2 z hz
    have h3 : ‖F z‖ ≤ ‖F z - A z‖ + ‖A z‖ := by simpa using norm_add_le (F z - A z) (A z)
    nlinarith [norm_nonneg z]
  have hA1 : ∀ z ∈ C, ‖A z‖ ≤ 1 * ‖z‖ := fun z hz => by simpa using hA.2.2 z hz
  have d1 := pert hF hA.1 hFA hF1 hA1 (by norm_num) ha
  have hT₀ := hA.one_sub
  have hTC : ∀ c ∈ C, (1 - F * F) c ∈ C := fun c hc => C.sub_mem hc (hF _ (hF c hc))
  have dT : ∀ z ∈ C, ‖(1 - F * F) z - (1 - A * A) z‖ ≤ ((5 / 4 + 1) * a) * ‖z‖ := by
    intro z hz
    have e : (1 - F * F) z - (1 - A * A) z = -((F * F) z - (A * A) z) := by
      change (z - F (F z)) - (z - A (A z)) = -(F (F z) - A (A z))
      abel
    rw [e, norm_neg]
    exact d1 z hz
  have bT : ∀ z ∈ C, ‖(1 - F * F) z‖ ≤ (25 / 16) * ‖z‖ := by
    intro z hz
    have h1 := dT z hz
    have h2 := hT₀.2.2 z hz
    have h3 : ‖(1 - F * F) z‖ ≤ ‖(1 - F * F) z - (1 - A * A) z‖ + ‖(1 - A * A) z‖ := by
      simpa using norm_add_le ((1 - F * F) z - (1 - A * A) z) ((1 - A * A) z)
    nlinarith [norm_nonneg z]
  have hT₁ : ∀ z ∈ C, ‖(1 - A * A) z‖ ≤ 1 * ‖z‖ := fun z hz => by simpa using hT₀.2.2 z hz
  have d2 := pert hTC hT₀.1 dT bT hT₁ (by norm_num) (by positivity)
  have hT₂ := hT₀.sq
  have hTTC : ∀ c ∈ C, ((1 - F * F) * (1 - F * F)) c ∈ C := fun c hc => hTC _ (hTC c hc)
  have bTT : ∀ z ∈ C, ‖((1 - F * F) * (1 - F * F)) z‖ ≤ (625 / 256) * ‖z‖ := by
    intro z hz
    have h1 := bT _ (hTC z hz)
    have h2 := bT z hz
    change ‖(1 - F * F) ((1 - F * F) z)‖ ≤ _
    nlinarith [norm_nonneg z]
  have hT₃ : ∀ z ∈ C, ‖((1 - A * A) * (1 - A * A)) z‖ ≤ 1 * ‖z‖ := fun z hz => by
    simpa using hT₂.2.2 z hz
  have d3 := pert hTTC hT₂.1 d2 bTT hT₃ (by norm_num) (by positivity)
  have hL₀ := hT₂.one_sub
  intro z hz
  have e : pL F z = (1 - ((1 - A * A) * (1 - A * A)) * ((1 - A * A) * (1 - A * A))) z
      - ((((1 - F * F) * (1 - F * F)) * ((1 - F * F) * (1 - F * F))) z
        - (((1 - A * A) * (1 - A * A)) * ((1 - A * A) * (1 - A * A))) z) := by
    rw [pL_eq_one_sub_pow_four]
    simp only [sub_apply, one_apply_eq_self]
    abel
  rw [e]
  have h1 := hL₀.2.2 z hz
  have h2 := d3 z hz
  refine (norm_sub_le _ _).trans ?_
  nlinarith [norm_nonneg z, mul_nonneg ha (norm_nonneg z)]

lemma pow_small {W : Set H} {F : H →L[ℂ] H} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hW : ∀ z ∈ W, F z ∈ W ∧ ‖F z‖ ≤ ρ * ‖z‖) (k : ℕ) :
    ∀ z ∈ W, (F ^ k) z ∈ W ∧ ‖(F ^ k) z‖ ≤ ρ ^ k * ‖z‖ := by
  induction k with
  | zero => intro z hz; simpa using hz
  | succ k ih =>
    intro z hz
    obtain ⟨h1, h2⟩ := hW z hz
    obtain ⟨h3, h4⟩ := ih _ h1
    have e : (F ^ (k + 1)) z = (F ^ k) (F z) := by rw [pow_succ]; rfl
    rw [e]
    refine ⟨h3, h4.trans ?_⟩
    calc ρ ^ k * ‖F z‖ ≤ ρ ^ k * (ρ * ‖z‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

lemma poly_small {W : Set H} {F : H →L[ℂ] H} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hW : ∀ z ∈ W, F z ∈ W ∧ ‖F z‖ ≤ ρ * ‖z‖) :
    ∀ z ∈ W, ‖pL F z‖ ≤ (4 * ρ ^ 2 + 6 * ρ ^ 4 + 4 * ρ ^ 6 + ρ ^ 8) * ‖z‖ ∧
      ‖pL' F z‖ ≤ (4 * ρ + 6 * ρ ^ 3 + 4 * ρ ^ 5 + ρ ^ 7) * ‖z‖ := by
  intro z hz
  have p := fun k => (pow_small hρ hW k z hz).2
  have n4 : ∀ v : H, ‖(4 : ℂ) • v‖ = 4 * ‖v‖ := fun v => by simp [norm_smul]
  have n6 : ∀ v : H, ‖(6 : ℂ) • v‖ = 6 * ‖v‖ := fun v => by simp [norm_smul]
  constructor
  · have e : pL F z = (4 : ℂ) • (F ^ 2) z - (6 : ℂ) • (F ^ 4) z + (4 : ℂ) • (F ^ 6) z - (F ^ 8) z := rfl
    rw [e]
    have t1 := norm_sub_le ((4 : ℂ) • (F ^ 2) z - (6 : ℂ) • (F ^ 4) z + (4 : ℂ) • (F ^ 6) z) ((F ^ 8) z)
    have t2 := norm_add_le ((4 : ℂ) • (F ^ 2) z - (6 : ℂ) • (F ^ 4) z) ((4 : ℂ) • (F ^ 6) z)
    have t3 := norm_sub_le ((4 : ℂ) • (F ^ 2) z) ((6 : ℂ) • (F ^ 4) z)
    rw [n4] at t2 t3
    rw [n6] at t3
    linarith [p 2, p 4, p 6, p 8]
  · have e : pL' F z = (4 : ℂ) • F z - (6 : ℂ) • (F ^ 3) z + (4 : ℂ) • (F ^ 5) z - (F ^ 7) z := rfl
    rw [e]
    have t1 := norm_sub_le ((4 : ℂ) • F z - (6 : ℂ) • (F ^ 3) z + (4 : ℂ) • (F ^ 5) z) ((F ^ 7) z)
    have t2 := norm_add_le ((4 : ℂ) • F z - (6 : ℂ) • (F ^ 3) z) ((4 : ℂ) • (F ^ 5) z)
    have t3 := norm_sub_le ((4 : ℂ) • F z) ((6 : ℂ) • (F ^ 3) z)
    rw [n4] at t2 t3
    rw [n6] at t3
    have p1 := (hW z hz).2
    linarith [p 3, p 5, p 7]

def Good (R : H →L[ℂ] H) (C : Submodule ℂ H) (G : H →L[ℂ] H) : Prop :=
  (∀ c ∈ C, G c ∈ C) ∧ ∀ c ∈ C, R (G c) = G (R c)

lemma good_one (R : H →L[ℂ] H) (C : Submodule ℂ H) : Good R C 1 := ⟨fun _ h => h, fun _ _ => rfl⟩

lemma Good.mul {R G G' : H →L[ℂ] H} {C : Submodule ℂ H} (h : Good R C G) (h' : Good R C G') :
    Good R C (G * G') :=
  ⟨fun c hc => h.1 _ (h'.1 c hc), fun c hc => by
    change R (G (G' c)) = G (G' (R c))
    rw [h.2 _ (h'.1 c hc), h'.2 c hc]⟩

lemma Good.add {R G G' : H →L[ℂ] H} {C : Submodule ℂ H} (h : Good R C G) (h' : Good R C G') :
    Good R C (G + G') :=
  ⟨fun c hc => C.add_mem (h.1 c hc) (h'.1 c hc), fun c hc => by
    simp only [add_apply, map_add, h.2 c hc, h'.2 c hc]⟩

lemma Good.sub {R G G' : H →L[ℂ] H} {C : Submodule ℂ H} (h : Good R C G) (h' : Good R C G') :
    Good R C (G - G') :=
  ⟨fun c hc => C.sub_mem (h.1 c hc) (h'.1 c hc), fun c hc => by
    simp only [sub_apply, map_sub, h.2 c hc, h'.2 c hc]⟩

lemma Good.smul {R G : H →L[ℂ] H} {C : Submodule ℂ H} (h : Good R C G) (s : ℂ) :
    Good R C (s • G) :=
  ⟨fun c hc => C.smul_mem s (h.1 c hc), fun c hc => by
    simp only [smul_apply, map_smul, h.2 c hc]⟩

lemma Good.pow {R G : H →L[ℂ] H} {C : Submodule ℂ H} (h : Good R C G) (k : ℕ) :
    Good R C (G ^ k) := by
  induction k with
  | zero => simpa using good_one R C
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma Good.pL {R G : H →L[ℂ] H} {C : Submodule ℂ H} (h : Good R C G) : Good R C (pL G) :=
  (((h.pow 2).smul 4).sub ((h.pow 4).smul 6) |>.add ((h.pow 6).smul 4)).sub (h.pow 8)

lemma Good.pL' {R G : H →L[ℂ] H} {C : Submodule ℂ H} (h : Good R C G) : Good R C (pL' G) :=
  ((h.smul 4).sub ((h.pow 3).smul 6) |>.add ((h.pow 5).smul 4)).sub (h.pow 7)

lemma scal {K a γ d : ℝ} (hK : 0 < K) (ha : 0 ≤ a) (hγ : 0 < γ) (hd : 0 ≤ d) (hγd : γ * d ≤ 1)
    (h65 : 65 * a ≤ γ ^ 2 / (4 * K)) :
    min (1 + K * d ^ 2) (1 + 65 * a) * (1 - γ * d) ≤ 1 - min (γ * d / 2) (γ ^ 2 / (4 * K)) := by
  have h1 : 0 ≤ 1 - γ * d := by linarith
  by_cases hc : K * d ≤ γ / 2
  · have s1 : (1 + K * d ^ 2) * (1 - γ * d) ≤ 1 - γ * d / 2 := by
      have : 0 ≤ K * d ^ 2 * (γ * d) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hc hd]
    calc _ ≤ (1 + K * d ^ 2) * (1 - γ * d) := mul_le_mul_of_nonneg_right (min_le_left _ _) h1
      _ ≤ 1 - γ * d / 2 := s1
      _ ≤ _ := by linarith [min_le_left (γ * d / 2) (γ ^ 2 / (4 * K))]
  · rw [not_le] at hc
    have e1 : γ ^ 2 / (2 * K) ≤ γ * d := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e2 : γ ^ 2 / (2 * K) = 2 * (γ ^ 2 / (4 * K)) := by field_simp; ring
    have s1 : (1 + 65 * a) * (1 - γ * d) ≤ 1 - γ ^ 2 / (4 * K) := by
      have : 0 ≤ 65 * a * (γ * d) := by positivity
      nlinarith
    calc _ ≤ (1 + 65 * a) * (1 - γ * d) := mul_le_mul_of_nonneg_right (min_le_right _ _) h1
      _ ≤ 1 - γ ^ 2 / (4 * K) := s1
      _ ≤ _ := by linarith [min_le_right (γ * d / 2) (γ ^ 2 / (4 * K))]

end FunctionalCalculusPerturbation
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
namespace FunctionalCalculusPerturbation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Ctx (R : H →L[ℂ] H) (C : Submodule ℂ H) (F Qf : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint R ∧ spectrum ℝ R ⊆ Icc 0 1 ∧
  (∀ G, Good R C G → ∀ χ : ℝ → ℝ, Continuous χ → ∀ c ∈ C, cfc χ R c ∈ C ∧ G (cfc χ R c) = cfc χ R (G c)) ∧
  (∀ c ∈ C, R c = 0 → c = 0) ∧ Good R C F ∧ Good R C Qf ∧ ∀ z ∈ C, R (Qf z) = F (z - R z)

section proj
variable {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf)
include h
lemma Ctx.hs : IsSelfAdjoint R := h.1
lemma Ctx.spec : spectrum ℝ R ⊆ Icc 0 1 := h.2.1
lemma Ctx.fc : ∀ G, Good R C G → ∀ χ : ℝ → ℝ, Continuous χ → ∀ c ∈ C,
    cfc χ R c ∈ C ∧ G (cfc χ R c) = cfc χ R (G c) := h.2.2.1
lemma Ctx.inj : ∀ c ∈ C, R c = 0 → c = 0 := h.2.2.2.1
lemma Ctx.gF : Good R C F := h.2.2.2.2.1
lemma Ctx.gQ : Good R C Qf := h.2.2.2.2.2.1
lemma Ctx.hRQ : ∀ z ∈ C, R (Qf z) = F (z - R z) := h.2.2.2.2.2.2
end proj

lemma ap_mul {R : H →L[ℂ] H} {φ χ : ℝ → ℝ} (hφ : Continuous φ) (hχ : Continuous χ) (c : H) :
    cfc φ R (cfc χ R c) = cfc (fun u => φ u * χ u) R c := by
  rw [cfc_mul φ χ R hφ.continuousOn hχ.continuousOn]
  rfl

lemma R_cfc {R : H →L[ℂ] H} (hs : IsSelfAdjoint R) {χ : ℝ → ℝ} (hχ : Continuous χ) (c : H) :
    R (cfc χ R c) = cfc (fun u => u * χ u) R c := by
  rw [cfc_mul (fun u => u) χ R continuous_id.continuousOn hχ.continuousOn, cfc_id' ℝ R hs]
  rfl

lemma rel {R : H →L[ℂ] H} (hs : IsSelfAdjoint R) {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hpq : ∀ u, p u - u * p u = u * q u) (c : H) :
    cfc p R c - R (cfc p R c) = R (cfc q R c) := by
  rw [R_cfc hs hp, R_cfc hs hq, ← sub_apply,
    ← cfc_sub p (fun u => u * p u) R hp.continuousOn (continuous_id.mul hp).continuousOn]
  simp only [hpq]

lemma Ctx.qf {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {w z : H} (hw : w ∈ C)
    (hz : z ∈ C) (e : w - R w = R z) : Qf w = F z := by
  have h1 : R (Qf w - F z) = 0 := by
    rw [map_sub, h.hRQ w hw, e, h.gF.2 z hz, sub_self]
  exact sub_eq_zero.1 (h.inj _ (C.sub_mem (h.gQ.1 w hw) (h.gF.1 z hz)) h1)

lemma Ctx.mem {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {c : H} (hc : c ∈ C) : cfc χ R c ∈ C :=
  (h.fc 1 (good_one R C) χ hχ c hc).1

lemma Ctx.smallF {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {e D₃ : ℝ}
    (hQn : ∀ z ∈ C, ‖Qf z‖ ≤ e * ‖z‖) (he : 0 < e) (hD₃ : 0 < D₃) (n : 64 * e ≤ D₃)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hs : ∀ u, χ u ≠ 0 → u < 2 / (2 + D₃)) {c : H} (hc : c ∈ C) :
    ‖F (cfc χ R c)‖ ≤ (1 / 32) * ‖cfc χ R c‖ := by
  set u₃ := 2 / (2 + D₃) with hu₃
  have hu0 : 0 < u₃ := by positivity
  have hu1 : u₃ < 1 := by rw [hu₃, div_lt_one (by positivity)]; linarith
  have hpos : ∀ u : ℝ, 0 < 1 - min u u₃ := fun u => by linarith [min_le_right u u₃]
  have hē : Continuous (fun u : ℝ => min u u₃ / (1 - min u u₃)) :=
    (continuous_id.min continuous_const).div (continuous_const.sub (continuous_id.min continuous_const))
      (fun u => (hpos u).ne')
  have hz := h.mem hχ hc
  have hw := h.mem hē hz
  have e1 : cfc (fun u : ℝ => min u u₃ / (1 - min u u₃)) R (cfc χ R c) - R (cfc (fun u : ℝ => min u u₃ / (1 - min u u₃)) R (cfc χ R c)) = R (cfc χ R c) := by
    rw [ap_mul hē hχ]
    refine rel h.hs (hē.mul hχ) hχ (fun u => ?_) c
    by_cases h0 : χ u = 0
    · simp [h0]
    · have h1 := hs u h0
      have h2 : min u u₃ = u := min_eq_left h1.le
      have h3 : 1 - u ≠ 0 := by linarith
      simp only [Pi.mul_apply, h2]
      field_simp
  have e2 := h.qf hw hz e1
  rw [← e2]
  have b1 : ‖cfc (fun u : ℝ => min u u₃ / (1 - min u u₃)) R‖ ≤ 2 / D₃ := by
    refine norm_cfc_le (by positivity) fun x hx => ?_
    obtain ⟨x0, _⟩ := h.spec hx
    have v0 : 0 ≤ min x u₃ := le_min x0 hu0.le
    have v1 : min x u₃ ≤ u₃ := min_le_right _ _
    have hp := hpos x
    rw [Real.norm_of_nonneg (div_nonneg v0 hp.le), div_le_div_iff₀ hp hD₃]
    have : u₃ * (2 + D₃) = 2 := by rw [hu₃]; field_simp
    nlinarith
  have b2 := (cfc (fun u : ℝ => min u u₃ / (1 - min u u₃)) R).le_opNorm (cfc χ R c)
  have b3 := hQn _ hw
  have b4 : e * (2 / D₃) ≤ 1 / 32 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hD₃ (by norm_num)]
    linarith
  calc _ ≤ e * ‖cfc (fun u : ℝ => min u u₃ / (1 - min u u₃)) R (cfc χ R c)‖ := b3
    _ ≤ e * ((2 / D₃) * ‖cfc χ R c‖) :=
      mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))) he.le
    _ = (e * (2 / D₃)) * ‖cfc χ R c‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b4 (norm_nonneg _)

lemma Ctx.regA {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {e D₃ γ : ℝ}
    (hQn : ∀ z ∈ C, ‖Qf z‖ ≤ e * ‖z‖) (he : 0 < e) (hD₃ : 0 < D₃) (n : 64 * e ≤ D₃) (hγ : 0 < γ)
    (n4 : 64 * γ * e ≤ 1)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hs : ∀ u, χ u ≠ 0 → u < 2 / (2 + D₃)) {c : H} (hc : c ∈ C) :
    ‖(pL F - γ • (Qf * pL' F)) (cfc χ R c)‖ ≤ (1 / 32) * ‖cfc χ R c‖ := by
  have hW : ∀ z ∈ {z | ∃ c ∈ C, z = cfc χ R c}, F z ∈ {z | ∃ c ∈ C, z = cfc χ R c} ∧ ‖F z‖ ≤ (1 / 32) * ‖z‖ := by
    rintro z ⟨c, hc, rfl⟩
    exact ⟨⟨F c, h.gF.1 c hc, (h.fc F h.gF χ hχ c hc).2⟩, h.smallF hQn he hD₃ n hχ hs hc⟩
  obtain ⟨p1, p2⟩ := poly_small (by norm_num) hW _ ⟨c, hc, rfl⟩
  have hz := h.mem hχ hc
  set z := cfc χ R c
  have ey : (pL F - γ • (Qf * pL' F)) z = pL F z - γ • Qf (pL' F z) := rfl
  rw [ey]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hγ.le]
  have q1 := hQn _ (h.gF.pL'.1 z hz)
  have nz := norm_nonneg z
  have c1 : (4 * (1 / 32 : ℝ) ^ 2 + 6 * (1 / 32) ^ 4 + 4 * (1 / 32) ^ 6 + (1 / 32) ^ 8) ≤ 1 / 128 := by norm_num
  have c2 : (4 * (1 / 32 : ℝ) + 6 * (1 / 32) ^ 3 + 4 * (1 / 32) ^ 5 + (1 / 32) ^ 7) ≤ 1 / 4 := by norm_num
  have p1' := p1.trans (mul_le_mul_of_nonneg_right c1 nz)
  have p2' := p2.trans (mul_le_mul_of_nonneg_right c2 nz)
  have q2 : γ * ‖Qf (pL' F z)‖ ≤ (γ * e) * ((1 / 4) * ‖z‖) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (q1.trans (mul_le_mul_of_nonneg_left p2' he.le)) hγ.le
  have q3 : (γ * e) * ((1 / 4) * ‖z‖) ≤ (1 / 64) * ((1 / 4) * ‖z‖) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

lemma Ctx.norm_pL_cfc_le {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {b : ℝ} (hb : 0 < b)
    (hF2 : ∀ z ∈ C, ‖F z‖ ≤ 2 * ‖z‖)
    (hD : ∀ (χ : ℝ → ℝ) (t₀ : ℝ), Continuous χ → 0 < t₀ → t₀ ≤ 1 → (∀ t, χ t ≠ 0 → t₀ ≤ t) → ∀ c ∈ C,
      ‖cfc χ R c - F (cfc χ R c)‖ ≤ b * Real.sqrt ((1 - t₀) / t₀) * ‖cfc χ R c‖)
    {t₀ : ℝ} (h0 : 0 < t₀) (h1 : t₀ ≤ 1) {χ : ℝ → ℝ} (hχ : Continuous χ) (hs : ∀ t, χ t ≠ 0 → t₀ ≤ t)
    {c : H} (hc : c ∈ C) :
    ‖pL F (cfc χ R c)‖ ≤ (1 + 81 * b ^ 4 * ((1 - t₀) / t₀) ^ 2) * ‖cfc χ R c‖ := by
  have gT : Good R C (1 - F * F) := (good_one R C).sub (h.gF.mul h.gF)
  have g1 : Good R C (1 + F) := (good_one R C).add h.gF
  have hΔ : 0 ≤ (1 - t₀) / t₀ := div_nonneg (by linarith) h0.le
  set β := b * Real.sqrt ((1 - t₀) / t₀) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have step : ∀ c ∈ C, ‖(1 - F * F) (cfc χ R c)‖ ≤ (3 * β) * ‖cfc χ R c‖ := by
    intro c hc
    have hz := h.mem hχ hc
    have k1 := hD χ t₀ hχ h0 h1 hs _ (g1.1 c hc)
    rw [← (h.fc _ g1 χ hχ c hc).2] at k1
    set z := cfc χ R c
    have e1 : (1 + F) z - F ((1 + F) z) = (1 - F * F) z := by
      change (z + F z) - F (z + F z) = z - F (F z)
      rw [map_add]
      abel
    rw [e1] at k1
    have k2 : ‖(1 + F) z‖ ≤ 3 * ‖z‖ := by
      have : ‖(1 + F) z‖ ≤ ‖z‖ + ‖F z‖ := norm_add_le _ _
      linarith [hF2 z hz]
    calc _ ≤ β * ‖(1 + F) z‖ := k1
      _ ≤ β * (3 * ‖z‖) := mul_le_mul_of_nonneg_left k2 hβ0
      _ = _ := by ring
  have hz := h.mem hχ hc
  have c1 := gT.1 c hc
  have c2 := gT.1 _ c1
  have c3 := gT.1 _ c2
  have s0 := step c hc
  have s1 := step _ c1
  have s2 := step _ c2
  have s3 := step _ c3
  have r0 := (h.fc _ gT χ hχ c hc).2
  have r1 := (h.fc _ gT χ hχ _ c1).2
  have r2 := (h.fc _ gT χ hχ _ c2).2
  rw [← r2, ← r1, ← r0] at s3
  rw [← r1, ← r0] at s2
  rw [← r0] at s1
  set z := cfc χ R c
  set T := 1 - F * F
  have hb3 : 0 ≤ 3 * β := by positivity
  have f4 : ‖T (T (T (T z)))‖ ≤ (3 * β) ^ 4 * ‖z‖ := by
    calc _ ≤ (3 * β) * ‖T (T (T z))‖ := s3
      _ ≤ (3 * β) * ((3 * β) * ‖T (T z)‖) := mul_le_mul_of_nonneg_left s2 hb3
      _ ≤ (3 * β) * ((3 * β) * ((3 * β) * ‖T z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 hb3) hb3
      _ ≤ (3 * β) * ((3 * β) * ((3 * β) * ((3 * β) * ‖z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s0 hb3) hb3) hb3
      _ = _ := by ring
  have e4 : (3 * β) ^ 4 = 81 * b ^ 4 * ((1 - t₀) / t₀) ^ 2 := by
    have : (Real.sqrt ((1 - t₀) / t₀)) ^ 2 = (1 - t₀) / t₀ := Real.sq_sqrt hΔ
    rw [hβ, ← this]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have e5 : pL F z = z - T (T (T (T z))) := by
    rw [pL_eq_one_sub_pow_four]
    rfl
  rw [e5, ← e4, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (by linarith)

end FunctionalCalculusPerturbation
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
namespace FunctionalCalculusPerturbation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma Ctx.window {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {a K γ p q : ℝ}
    (hL1 : ∀ z ∈ C, ‖pL F z‖ ≤ (1 + 65 * a) * ‖z‖)
    (hL2 : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, χ t ≠ 0 → t₀ ≤ t) → ∀ c ∈ C,
      ‖pL F (cfc χ R c)‖ ≤ (1 + K * ((1 - t₀) / t₀) ^ 2) * ‖cfc χ R c‖)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hγ : 0 < γ) (hp : 0 ≤ p) (hqp : q ≤ p) (hγp : γ * p ≤ 1)
    {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hU : ∀ u, χ u ≠ 0 → 0 < u ∧ q ≤ (1 - u) / u ∧ (1 - u) / u ≤ p) {c : H} (hc : c ∈ C) :
    ‖(pL F - γ • (Qf * pL' F)) (cfc χ R c)‖ ≤
      min (1 + K * p ^ 2) (1 + 65 * a) * (1 - γ * q) * ‖cfc χ R c‖ := by
  set t₀ := 1 / (1 + p) with ht₀
  have h1p : 0 < 1 + p := by linarith
  have h0 : 0 < t₀ := by positivity
  have h1 : t₀ ≤ 1 := by rw [ht₀, div_le_one h1p]; linarith
  have hΔ : (1 - t₀) / t₀ = p := by rw [ht₀]; field_simp; ring
  have hsup : ∀ u, χ u ≠ 0 → t₀ ≤ u := by
    intro u hu
    obtain ⟨u0, _, u2⟩ := hU u hu
    rw [div_le_iff₀ u0] at u2
    rw [ht₀, div_le_iff₀ h1p]
    nlinarith
  set f : ℝ → ℝ := fun u => max q (min p ((1 - u) / max u t₀)) with hf
  have hfc : Continuous f := continuous_const.max (continuous_const.min
    ((continuous_const.sub continuous_id).div (continuous_id.max continuous_const)
      (fun u => (lt_of_lt_of_le h0 (le_max_right _ _)).ne')))
  have hfe : ∀ u, χ u ≠ 0 → f u = (1 - u) / u := by
    intro u hu
    obtain ⟨_, u1, u2⟩ := hU u hu
    simp only [hf, max_eq_left (hsup u hu), min_eq_right u2, max_eq_right u1]
  have hfb : ∀ u, q ≤ f u ∧ f u ≤ p := fun u => ⟨le_max_left _ _, max_le hqp (min_le_left _ _)⟩
  have gE := h.gF.pL'
  have hm : Continuous (fun u => 1 - γ * f u) := continuous_const.sub (continuous_const.mul hfc)
  have hz := h.mem hχ hc
  have ey : pL' F (cfc χ R c) = cfc χ R (pL' F c) := (h.fc _ gE χ hχ c hc).2
  have e7 : cfc (fun u => 1 - γ * f u) R (cfc χ R c) = cfc (fun u => (1 - γ * f u) * χ u) R c :=
    ap_mul hm hχ c
  have e1 : pL' F (cfc χ R c) - R (pL' F (cfc χ R c)) = R (cfc f R (pL' F (cfc χ R c))) := by
    rw [ey, ap_mul hfc hχ]
    refine rel (q := fun u => f u * χ u) h.hs hχ (hfc.mul hχ) (fun u => ?_) _
    by_cases h0' : χ u = 0
    · simp [h0']
    · have u0 : 0 < u := (hU u h0').1
      rw [hfe u h0']
      field_simp
  set z := cfc χ R c with hzdef
  have hy : pL' F z ∈ C := gE.1 z hz
  have hv : cfc f R (pL' F z) ∈ C := h.mem hfc hy
  have e2 := h.qf hy hv e1
  have e3 : cfc f R (pL' F z) = pL' F (cfc f R z) := ((h.fc _ gE f hfc z hz).2).symm
  have e4 : Qf (pL' F z) = pL F (cfc f R z) := by
    rw [e2, e3, pL_eq_self_mul]
    rfl
  have e5 : cfc (fun u => 1 - γ * f u) R z = z - γ • cfc f R z := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (fun u => γ * f u) R continuousOn_const
      (continuous_const.mul hfc).continuousOn, cfc_const_one ℝ R h.hs,
      cfc_const_mul γ f R hfc.continuousOn]
    rfl
  have e6 : (pL F - γ • (Qf * pL' F)) z = pL F (cfc (fun u => 1 - γ * f u) R z) := by
    change pL F z - γ • Qf (pL' F z) = _
    rw [e4, e5, map_sub, ContinuousLinearMap.map_smul_of_tower]
  have hw : cfc (fun u => 1 - γ * f u) R z ∈ C := h.mem hm hz
  have hq0 : 0 ≤ 1 - γ * q := by
    have : γ * q ≤ γ * p := mul_le_mul_of_nonneg_left hqp hγ.le
    linarith
  have b1 : ‖cfc (fun u => 1 - γ * f u) R‖ ≤ 1 - γ * q := by
    refine norm_cfc_le hq0 fun x _ => ?_
    have k1 : γ * q ≤ γ * f x := mul_le_mul_of_nonneg_left (hfb x).1 hγ.le
    have k2 : γ * f x ≤ γ * p := mul_le_mul_of_nonneg_left (hfb x).2 hγ.le
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have b2 := (cfc (fun u => 1 - γ * f u) R).le_opNorm z
  have b3 : ‖cfc (fun u => 1 - γ * f u) R z‖ ≤ (1 - γ * q) * ‖z‖ :=
    b2.trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
  have l1 := hL2 t₀ h0 h1 _ (hm.mul hχ) (fun t ht => hsup t (right_ne_zero_of_mul ht)) c hc
  rw [hΔ] at l1
  have l1' : ‖pL F (cfc (fun u => 1 - γ * f u) R z)‖ ≤ (1 + K * p ^ 2) * ‖cfc (fun u => 1 - γ * f u) R z‖ := by
    rw [e7]
    exact l1
  have l2 := hL1 _ hw
  have l3 : ‖pL F (cfc (fun u => 1 - γ * f u) R z)‖ ≤
      min (1 + K * p ^ 2) (1 + 65 * a) * ‖cfc (fun u => 1 - γ * f u) R z‖ := by
    rw [min_mul_of_nonneg _ _ (norm_nonneg _)]
    exact le_min l1' l2
  have m0 : 0 ≤ min (1 + K * p ^ 2) (1 + 65 * a) := le_min (by positivity) (by positivity)
  rw [e6]
  calc _ ≤ _ := l3
    _ ≤ min (1 + K * p ^ 2) (1 + 65 * a) * ((1 - γ * q) * ‖z‖) := mul_le_mul_of_nonneg_left b3 m0
    _ = _ := by ring

lemma Ctx.local {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {a K e γ D₃ B t : ℝ}
    (hQn : ∀ z ∈ C, ‖Qf z‖ ≤ e * ‖z‖) (he : 0 < e) (hD₃ : 0 < D₃) (n : 64 * e ≤ D₃) (hγ : 0 < γ)
    (n4 : 64 * γ * e ≤ 1) (n3 : γ * D₃ ≤ 1)
    (hL1 : ∀ z ∈ C, ‖pL F z‖ ≤ (1 + 65 * a) * ‖z‖)
    (hL2 : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, χ t ≠ 0 → t₀ ≤ t) → ∀ c ∈ C,
      ‖pL F (cfc χ R c)‖ ≤ (1 + K * ((1 - t₀) / t₀) ^ 2) * ‖cfc χ R c‖)
    (ha : 0 ≤ a) (hK : 0 < K) (h65 : 65 * a ≤ γ ^ 2 / (4 * K)) (hB : 1 / 32 ≤ B) (ht : t ∈ Icc (0 : ℝ) 1)
    (hBt : 2 / (2 + D₃) ≤ t → 1 - min (γ * ((1 - t) / t) / 2) (γ ^ 2 / (4 * K)) < B) :
    ∃ U ∈ 𝓝 t, ∀ χ : ℝ → ℝ, Continuous χ → (∀ u, χ u ≠ 0 → u ∈ U) → ∀ c ∈ C,
      ‖(pL F - γ • (Qf * pL' F)) (cfc χ R c)‖ ≤ B * ‖cfc χ R c‖ := by
  by_cases htu : t < 2 / (2 + D₃)
  · refine ⟨Iio _, Iio_mem_nhds htu, fun χ hχ hs c hc => ?_⟩
    exact (h.regA hQn he hD₃ n hγ n4 hχ hs hc).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  rw [not_lt] at htu
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) htu
  have s1 := hBt htu
  have φ : ContinuousAt (fun u : ℝ => (1 - u) / u) t :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id t0.ne'
  set d := (1 - t) / t with hd
  have d0 : 0 ≤ d := div_nonneg (by linarith [ht.2]) t0.le
  have d1 : d ≤ D₃ / 2 := by
    rw [hd, div_le_iff₀ t0]
    rw [div_le_iff₀ (by positivity)] at htu
    nlinarith
  have γd : γ * d ≤ 1 := by
    have : γ * d ≤ γ * (D₃ / 2) := mul_le_mul_of_nonneg_left d1 hγ.le
    have : 0 < γ * D₃ := by positivity
    linarith
  have s0 := scal hK ha hγ d0 γd h65
  have Gc : Continuous (fun s : ℝ => min (1 + K * (d + s) ^ 2) (1 + 65 * a) * (1 - γ * (d - s))) :=
    ((continuous_const.add (continuous_const.mul ((continuous_const.add continuous_id).pow 2))).min
      continuous_const).mul (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id)))
  have G0 : min (1 + K * (d + 0) ^ 2) (1 + 65 * a) * (1 - γ * (d - 0)) < B := by
    simp only [add_zero, sub_zero]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((Gc.tendsto 0).eventually (gt_mem_nhds G0))
  have hs0 : 0 < min (ε / 2) (D₃ / 2) := lt_min (by positivity) (by positivity)
  have hs2 : min (ε / 2) (D₃ / 2) ≤ D₃ / 2 := min_le_right _ _
  have hs3 := @hball (min (ε / 2) (D₃ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  set s := min (ε / 2) (D₃ / 2)
  refine ⟨{u | 0 < u ∧ d - s < (1 - u) / u ∧ (1 - u) / u < d + s}, ?_, fun χ hχ hs c hc => ?_⟩
  · have k1 : d - s < d := by linarith
    have k2 : d < d + s := by linarith
    exact (lt_mem_nhds t0).and ((φ.tendsto.eventually (lt_mem_nhds k1)).and
      (φ.tendsto.eventually (gt_mem_nhds k2)))
  · have hγp : γ * (d + s) ≤ 1 := by
      have : γ * (d + s) ≤ γ * D₃ := mul_le_mul_of_nonneg_left (by linarith) hγ.le
      linarith
    have := h.window (p := d + s) (q := d - s) hL1 hL2 ha hK.le hγ (by linarith) (by linarith) hγp hχ
      (fun u hu => ⟨(hs u hu).1, (hs u hu).2.1.le, (hs u hu).2.2.le⟩) hc
    exact this.trans (mul_le_mul_of_nonneg_right hs3.le (norm_nonneg _))

lemma cfc_fix {R : H →L[ℂ] H} (hs : IsSelfAdjoint R) {x : H} (hx : R x = x) {t₀ : ℝ} (t1 : t₀ < 1) :
    cfc (fun u : ℝ => max 0 ((u - t₀) / (1 - t₀))) R x = x := by
  have pos : 0 < 1 - t₀ := by linarith
  have hh : Continuous (fun u : ℝ => 1 / max (1 - u) (1 - t₀)) :=
    continuous_const.div ((continuous_const.sub continuous_id).max continuous_const)
      (fun u => (lt_of_lt_of_le pos (le_max_right _ _)).ne')
  have idn : (fun u : ℝ => max 0 ((u - t₀) / (1 - t₀)))
      = fun u : ℝ => 1 / max (1 - u) (1 - t₀) * (u - 1) + 1 := by
    funext u
    by_cases hu : t₀ ≤ u
    · rw [max_eq_right (by linarith : 1 - u ≤ 1 - t₀), max_eq_right (div_nonneg (by linarith) pos.le)]
      field_simp
      ring
    · rw [not_le] at hu
      have p2 : 0 < 1 - u := by linarith
      rw [max_eq_left (by linarith : 1 - t₀ ≤ 1 - u),
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le)]
      field_simp
      ring
  have hsub : Continuous (fun u : ℝ => u - 1) := continuous_id.sub continuous_const
  rw [idn, cfc_add (a := R) (fun u : ℝ => 1 / max (1 - u) (1 - t₀) * (u - 1)) (fun _ => (1 : ℝ))
      (hh.mul hsub).continuousOn continuousOn_const,
    cfc_const_one ℝ R hs, cfc_mul (fun u : ℝ => 1 / max (1 - u) (1 - t₀)) (fun u : ℝ => u - 1) R
      hh.continuousOn hsub.continuousOn,
    cfc_sub (fun u : ℝ => u) (fun _ => (1 : ℝ)) R continuous_id.continuousOn continuousOn_const,
    cfc_id' ℝ R hs, cfc_const_one ℝ R hs]
  change cfc _ R (R x - x) + x = x
  rw [hx, sub_self, map_zero, zero_add]

lemma Ctx.fixF {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) {b : ℝ} (hb : 0 < b)
    (hD : ∀ (χ : ℝ → ℝ) (t₀ : ℝ), Continuous χ → 0 < t₀ → t₀ ≤ 1 → (∀ t, χ t ≠ 0 → t₀ ≤ t) → ∀ c ∈ C,
      ‖cfc χ R c - F (cfc χ R c)‖ ≤ b * Real.sqrt ((1 - t₀) / t₀) * ‖cfc χ R c‖)
    {x : H} (hx : x ∈ C) (hxR : R x = x) : F x = x := by
  have key : ∀ δ : ℝ, 0 < δ → ‖x - F x‖ ≤ b * δ * ‖x‖ := by
    intro δ hδ
    have p1 : 0 < 1 + δ ^ 2 := by positivity
    have t0 : 0 < 1 / (1 + δ ^ 2) := by positivity
    have t1 : 1 / (1 + δ ^ 2) < 1 := by
      rw [div_lt_one p1]
      nlinarith [sq_pos_of_pos hδ]
    have pos : 0 < 1 - 1 / (1 + δ ^ 2) := by linarith
    have hχ : Continuous (fun u : ℝ => max 0 ((u - 1 / (1 + δ ^ 2)) / (1 - 1 / (1 + δ ^ 2)))) :=
      continuous_const.max ((continuous_id.sub continuous_const).div_const _)
    have hsup : ∀ t, max 0 ((t - 1 / (1 + δ ^ 2)) / (1 - 1 / (1 + δ ^ 2))) ≠ 0 → 1 / (1 + δ ^ 2) ≤ t := by
      intro t ht
      by_contra hc
      rw [not_le] at hc
      exact ht (max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le))
    have k := hD _ _ hχ t0 t1.le hsup x hx
    rw [cfc_fix h.hs hxR t1] at k
    have e1 : (1 - 1 / (1 + δ ^ 2)) / (1 / (1 + δ ^ 2)) = δ ^ 2 := by
      field_simp
      ring
    rwa [e1, Real.sqrt_sq hδ.le] at k
  have h0 : ‖x - F x‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hN : 0 < b * ‖x‖ + 1 := by positivity
    refine (key (ε / (b * ‖x‖ + 1)) (by positivity)).trans ?_
    have e2 : b * (ε / (b * ‖x‖ + 1)) * ‖x‖ = ε * (b * ‖x‖ / (b * ‖x‖ + 1)) := by ring
    have e3 : b * ‖x‖ / (b * ‖x‖ + 1) ≤ 1 := by
      rw [div_le_one hN]
      linarith
    rw [e2, zero_add]
    exact mul_le_of_le_one_right hε.le e3
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

omit [CompleteSpace H] in
lemma pow_fix {F : H →L[ℂ] H} {x : H} (hx : F x = x) (k : ℕ) : (F ^ k) x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change (F ^ k) (F x) = x
    rw [hx, ih]

lemma Ctx.pL_sub_smul_apply_of_fixed {R F Qf : H →L[ℂ] H} {C : Submodule ℂ H} (h : Ctx R C F Qf) (γ : ℝ) {x : H}
    (hx : x ∈ C) (hxR : R x = x) (hF : F x = x) : (pL F - γ • (Qf * pL' F)) x = x := by
  have q0 : Qf x = 0 :=
    h.inj _ (h.gQ.1 x hx) (by rw [h.hRQ x hx, hxR, sub_self, map_zero])
  have e1 : pL F x = x := by
    change (4 : ℂ) • (F ^ 2) x - (6 : ℂ) • (F ^ 4) x + (4 : ℂ) • (F ^ 6) x - (F ^ 8) x = x
    rw [pow_fix hF, pow_fix hF, pow_fix hF, pow_fix hF]
    module
  have e2 : pL' F x = x := by
    change (4 : ℂ) • F x - (6 : ℂ) • (F ^ 3) x + (4 : ℂ) • (F ^ 5) x - (F ^ 7) x = x
    rw [hF, pow_fix hF, pow_fix hF, pow_fix hF]
    module
  change pL F x - γ • Qf (pL' F x) = x
  rw [e1, e2, q0, smul_zero, sub_zero]

end FunctionalCalculusPerturbation
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis

theorem abstractContraction_holds : AbstractContraction := by
  intro H _ _ _ R C F A Qf a b e γ D₃ hs hp hn hC hRC hinj hFC hAC hQC hRF hRQc hAs hAn hFA hD hQn hRQ
    ha ha' hb he hγ hD₃ n2 n3 n4 n5 x hx
  have hspec := SpectralPartitionOfUnity.spec_sub R hs hp hn
  have gF : FunctionalCalculusPerturbation.Good R C F := ⟨hFC, hRF⟩
  have gQ : FunctionalCalculusPerturbation.Good R C Qf := ⟨hQC, hRQc⟩
  have hglob := fun (G : H →L[ℂ] H) (hG : FunctionalCalculusPerturbation.Good R C G) => locGlob H R C G hs hp hn hC hRC hG.1 hG.2
  have h : FunctionalCalculusPerturbation.Ctx R C F Qf :=
    ⟨hs, hspec, fun G hG χ hχ c hc => (hglob G hG).1 χ hχ c hc, hinj, gF, gQ, hRQ⟩
  have hA : FunctionalCalculusPerturbation.IsSymmetricContraction C A := ⟨hAC, hAs, hAn⟩
  have hL1 := FunctionalCalculusPerturbation.L_glob hFC hA hFA ha ha'
  have hF2 : ∀ z ∈ C, ‖F z‖ ≤ 2 * ‖z‖ := by
    intro z hz
    have h1 := hFA z hz
    have h2 := hAn z hz
    have h3 : ‖F z‖ ≤ ‖F z - A z‖ + ‖A z‖ := by simpa using norm_add_le (F z - A z) (A z)
    nlinarith [norm_nonneg z]
  have hL2 : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 → ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, χ t ≠ 0 → t₀ ≤ t) → ∀ c ∈ C,
      ‖pL F (cfc χ R c)‖ ≤ (1 + 81 * b ^ 4 * ((1 - t₀) / t₀) ^ 2) * ‖cfc χ R c‖ :=
    fun t₀ h0 h1 χ hχ hs' c hc => h.norm_pL_cfc_le hb hF2 hD h0 h1 hχ hs' hc
  have hK : 0 < 81 * b ^ 4 := by positivity
  have gγ : FunctionalCalculusPerturbation.Good R C (γ • (Qf * pL' F)) := by
    have g := (gQ.mul gF.pL').smul (γ : ℂ)
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have := g.1 c hc
      simpa [Complex.coe_smul] using this
    · have := g.2 c hc
      simpa [Complex.coe_smul] using this
  have gS : FunctionalCalculusPerturbation.Good R C (pL F - γ • (Qf * pL' F)) := gF.pL.sub gγ
  have gl := (hglob _ gS).2
  have loc : ∀ B t : ℝ, 1 / 32 ≤ B → t ∈ Icc (0 : ℝ) 1 →
      (2 / (2 + D₃) ≤ t → 1 - min (γ * ((1 - t) / t) / 2) (γ ^ 2 / (4 * (81 * b ^ 4))) < B) →
      ∃ U ∈ 𝓝 t, ∀ χ : ℝ → ℝ, Continuous χ → (∀ u, χ u ≠ 0 → u ∈ U) → ∀ c ∈ C,
        ‖(pL F - γ • (Qf * pL' F)) (cfc χ R c)‖ ≤ B * ‖cfc χ R c‖ :=
    fun B t hB ht hBt => h.local hQn he hD₃ n2 hγ n4 n3 hL1 hL2 ha hK n5 hB ht hBt
  have hdelta : ∀ t : ℝ, 2 / (2 + D₃) ≤ t → t ≤ 1 → 0 < t ∧ 0 ≤ (1 - t) / t := by
    intro t h1 h2
    have t0 : 0 < t := lt_of_lt_of_le (by positivity) h1
    exact ⟨t0, div_nonneg (by linarith) t0.le⟩
  refine ⟨?_, ?_, fun hxR => h.pL_sub_smul_apply_of_fixed γ hx hxR (h.fixF hb hD hx hxR)⟩
  · have key : ∀ ε : ℝ, 0 < ε → ‖(pL F - γ • (Qf * pL' F)) x‖ ≤ (1 + ε) * ‖x‖ := by
      intro ε hε
      have k := gl (Icc 0 1) (1 + ε) isCompact_Icc subset_rfl (by linarith)
        (fun t ht => loc (1 + ε) t (by linarith) ht (fun h3 => by
          have hd := (hdelta t h3 ht.2).2
          have m0 : 0 ≤ min (γ * ((1 - t) / t) / 2) (γ ^ 2 / (4 * (81 * b ^ 4))) :=
            le_min (by positivity) (by positivity)
          linarith))
        (fun _ => 1) continuous_const (fun u hu _ => hu) x hx
      simpa [cfc_const_one ℝ R hs] using k
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hN : 0 < ‖x‖ + 1 := by positivity
    refine (key (ε / (‖x‖ + 1)) (by positivity)).trans ?_
    have e2 : (1 + ε / (‖x‖ + 1)) * ‖x‖ = ‖x‖ + ε * (‖x‖ / (‖x‖ + 1)) := by ring
    have e3 : ‖x‖ / (‖x‖ + 1) ≤ 1 := by
      rw [div_le_one hN]
      linarith
    rw [e2]
    have := mul_le_of_le_one_right hε.le e3
    linarith
  · intro c hc g hg hsupp
    have hη1 : min (γ * c / 4) (min (γ ^ 2 / (16 * (81 * b ^ 4))) (1 / 32)) ≤ γ * c / 4 := min_le_left _ _
    have hη2 : min (γ * c / 4) (min (γ ^ 2 / (16 * (81 * b ^ 4))) (1 / 32)) ≤ γ ^ 2 / (16 * (81 * b ^ 4)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : min (γ * c / 4) (min (γ ^ 2 / (16 * (81 * b ^ 4))) (1 / 32)) ≤ 1 / 32 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hη0 : 0 < min (γ * c / 4) (min (γ ^ 2 / (16 * (81 * b ^ 4))) (1 / 32)) :=
      lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    set η := min (γ * c / 4) (min (γ ^ 2 / (16 * (81 * b ^ 4))) (1 / 32))
    have hc1 : 1 / (1 + c) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    refine gl (Icc 0 (1 / (1 + c))) (1 - η) isCompact_Icc (Icc_subset_Icc_right hc1) (by linarith)
      (fun t ht => loc (1 - η) t (by linarith) ⟨ht.1, ht.2.trans hc1⟩ (fun h3 => ?_))
      g hg (fun u hu hne => ⟨hu.1, hsupp u hne⟩) x hx
    obtain ⟨t0, hd⟩ := hdelta t h3 (ht.2.trans hc1)
    have hcd : c ≤ (1 - t) / t := by
      have h5 := ht.2
      rw [le_div_iff₀ (by positivity)] at h5
      rw [le_div_iff₀ t0]
      nlinarith
    have m1 : 2 * η ≤ γ * ((1 - t) / t) / 2 := by
      have : γ * c ≤ γ * ((1 - t) / t) := mul_le_mul_of_nonneg_left hcd hγ.le
      linarith
    have e4 : γ ^ 2 / (4 * (81 * b ^ 4)) = 4 * (γ ^ 2 / (16 * (81 * b ^ 4))) := by
      field_simp
      ring
    have m2 : 2 * η ≤ γ ^ 2 / (4 * (81 * b ^ 4)) := by
      rw [e4]
      linarith
    have m3 := le_min m1 m2
    linarith

end TwistedTraceFormula.ChainKernelAnalysis
end
end
