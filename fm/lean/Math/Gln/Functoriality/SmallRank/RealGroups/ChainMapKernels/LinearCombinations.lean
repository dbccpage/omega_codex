import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Centrality
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.LeftDifferential
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.FunctionalCalculus
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.NelsonBoundSmoothVectors
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ}
  {A B : GC N → CochainMatrix N δ}
def lc (A : GC N → CochainMatrix N δ) (s : ℂ) (B : GC N → CochainMatrix N δ) : GC N → CochainMatrix N δ := fun x => A x + s • B x
theorem kc (h : Ker w A) : A ∈ SmoothCompactKernels N δ := ⟨h.sm, h.cs⟩
theorem ker_lc (a : Ker w A) (b : Ker w B) (s : ℂ) : Ker w (lc A s B) where
  sm := ((SmoothCompactKernels N δ).add_mem (kc a) ((SmoothCompactKernels N δ).smul_mem s (kc b))).1
  cs := ((SmoothCompactKernels N δ).add_mem (kc a) ((SmoothCompactKernels N δ).smul_mem s (kc b))).2
  eqL g hg x := by simp only [lc, a.eqL g hg, b.eqL g hg, mul_add, mul_smul_comm]
  eqR g hg x := by simp only [lc, a.eqR g hg, b.eqR g hg, add_mul, smul_mul_assoc]
theorem ker_zero : Ker w (fun _ : GC N => (0 : CochainMatrix N δ)) where
  sm := (SmoothCompactKernels N δ).zero_mem.1
  cs := (SmoothCompactKernels N δ).zero_mem.2
  eqL g hg x := by simp
  eqR g hg x := by simp
theorem kernelDifferential_add_smul (a b : SmoothCompactKernels N δ) (s : ℂ) : GelfandInvariantAction₂.dd w (a + s • b) = GelfandInvariantAction₂.dd w a + s • GelfandInvariantAction₂.dd w b := by
  simp only [GelfandInvariantAction₂.dd, ceDifferential, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem kernelDifferential_zero : GelfandInvariantAction₂.dd w (0 : SmoothCompactKernels N δ) = 0 := by
  simp only [GelfandInvariantAction₂.dd, ceDifferential, map_zero, Finset.sum_const_zero]
theorem dK_one_lc (a : Ker w A) (b : Ker w B) (s : ℂ) (x) : dK w 1 (lc A s B) x = dK w 1 A x + s • dK w 1 B x := by
  set ka : SmoothCompactKernels N δ := ⟨A, kc a⟩
  set kb : SmoothCompactKernels N δ := ⟨B, kc b⟩
  have e1 := TwistedTraceFormula.GelfandInvariantAction₂.dK1 w (ka + s • kb) x
  have e2 := TwistedTraceFormula.GelfandInvariantAction₂.dK1 w ka x
  have e3 := TwistedTraceFormula.GelfandInvariantAction₂.dK1 w kb x
  show dK w 1 (ka + s • kb).1 x = dK w 1 ka.1 x + s • dK w 1 kb.1 x
  rw [e1, e2, e3, map_add (Lop w), map_smul (Lop w), kernelDifferential_add_smul]
  have : Lop w ka + s • Lop w kb - (GelfandInvariantAction₂.dd w ka + s • GelfandInvariantAction₂.dd w kb) = (Lop w ka - GelfandInvariantAction₂.dd w ka) + s • (Lop w kb - GelfandInvariantAction₂.dd w kb) := by
    rw [smul_sub]; abel
  rw [this]; rfl
theorem dK_zero_lc (a : Ker w A) (b : Ker w B) (s : ℂ) (x) : dK w 0 (lc A s B) x = dK w 0 A x + s • dK w 0 B x := by
  set ka : SmoothCompactKernels N δ := ⟨A, kc a⟩
  set kb : SmoothCompactKernels N δ := ⟨B, kc b⟩
  have e1 := TwistedTraceFormula.GelfandInvariantAction₂.dK0 w (ka + s • kb) x
  have e2 := TwistedTraceFormula.GelfandInvariantAction₂.dK0 w ka x
  have e3 := TwistedTraceFormula.GelfandInvariantAction₂.dK0 w kb x
  show dK w 0 (ka + s • kb).1 x = dK w 0 ka.1 x + s • dK w 0 kb.1 x
  rw [e1, e2, e3, map_add (Lop w), map_smul (Lop w), kernelDifferential_add_smul]
  have : Lop w ka + s • Lop w kb + (GelfandInvariantAction₂.dd w ka + s • GelfandInvariantAction₂.dd w kb) = (Lop w ka + GelfandInvariantAction₂.dd w ka) + s • (Lop w kb + GelfandInvariantAction₂.dd w kb) := by
    rw [smul_add]; abel
  rw [this]; rfl
theorem dK_zero_kernel (e : ℕ) (hz : e = 0 ∨ e = 1) (x : GC N) : dK w e (fun _ : GC N => (0 : CochainMatrix N δ)) x = 0 := by
  rcases hz with rfl | rfl
  · exact (TwistedTraceFormula.GelfandInvariantAction₂.dK0 w (0 : SmoothCompactKernels N δ) x).trans (by rw [map_zero, kernelDifferential_zero, add_zero]; rfl)
  · exact (TwistedTraceFormula.GelfandInvariantAction₂.dK1 w (0 : SmoothCompactKernels N δ) x).trans (by rw [map_zero, kernelDifferential_zero, sub_zero]; rfl)
theorem deg0_lc (a : Deg0 A) (b : Deg0 B) (s : ℂ) : Deg0 (lc A s B) := fun x P Q h => by
  by_cases h1 : A x P Q = 0
  · have : B x P Q ≠ 0 := fun h2 => h (by simp [lc, h1, h2])
    exact b x P Q this
  · exact a x P Q h1
theorem deg1_lc (a : LowersDegreeByOne A) (b : LowersDegreeByOne B) (s : ℂ) : LowersDegreeByOne (lc A s B) := fun x P Q h => by
  by_cases h1 : A x P Q = 0
  · have : B x P Q ≠ 0 := fun h2 => h (by simp [lc, h1, h2])
    exact b x P Q this
  · exact a x P Q h1
theorem deg0_zero : Deg0 (fun _ : GC N => (0 : CochainMatrix N δ)) := fun x P Q h => absurd rfl h
theorem deg1_zero : LowersDegreeByOne (fun _ : GC N => (0 : CochainMatrix N δ)) := fun x P Q h => absurd rfl h
theorem chain_lc (a : Chain w A) (b : Chain w B) (s : ℂ) : Chain w (lc A s B) :=
  ⟨ker_lc a.1 b.1 s, deg0_lc a.2.1 b.2.1 s, fun x => by rw [dK_zero_lc a.1 b.1, a.2.2 x, b.2.2 x]; simp⟩
theorem chain_zero : Chain w (fun _ : GC N => (0 : CochainMatrix N δ)) := ⟨ker_zero, deg0_zero, dK_zero_kernel 0 (Or.inl rfl)⟩
variable (μ : Measure (GC N)) [μ.IsHaarMeasure] (π : UnitaryContinuousRep (GC N))
theorem opF_linearCombination (a : Ker w A) (b : Ker w B) (s : ℂ) (c : CH π δ) :
    opF μ π (lc A s B) c = opF μ π A c + s • opF μ π B c := by
  ext p
  show ∫ x, ∑ q, lc A s B x p q • π.ρ x (c q) ∂μ = (∫ x, ∑ q, A x p q • π.ρ x (c q) ∂μ) + s • ∫ x, ∑ q, B x p q • π.ρ x (c q) ∂μ
  have e : ∀ x, ∑ q, lc A s B x p q • π.ρ x (c q) = ∑ q, A x p q • π.ρ x (c q) + s • ∑ q, B x p q • π.ρ x (c q) := fun x => by
    simp only [lc, Matrix.add_apply, Matrix.smul_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, smul_eq_mul]
  simp only [e]
  have h3 : Integrable (fun x => s • ∑ q, B x p q • π.ρ x (c q)) μ := (fint π μ b c p).smul s
  rw [integral_add (fint π μ a c p) h3, integral_smul]
theorem opF_zero_kernel (c : CH π δ) : opF μ π (fun _ : GC N => (0 : CochainMatrix N δ)) c = 0 := by
  ext p
  show ∫ x, ∑ q, (0 : CochainMatrix N δ) p q • π.ρ x (c q) ∂μ = 0
  simp
theorem opF_apply_add_smul (a : Ker w A) (c c' : CH π δ) (s : ℂ) : opF μ π A (c + s • c') = opF μ π A c + s • opF μ π A c' := by
  rw [← opA_eq_opF π μ a, ← opA_eq_opF π μ a, ← opA_eq_opF π μ a, map_add, map_smul]
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.J
open UnitaryBaseChange TwistedTraceFormula
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {μ : Measure (GC N)}
def IsHomotopicKernel (w : (SymmetricComplexGL N).CoefficientSystem δ) (k k' : GC N → CochainMatrix N δ) : Prop :=
  ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, k x - k' x = dK w 1 h x
theorem deg1_lc {a b : GC N → CochainMatrix N δ} (ha : LowersDegreeByOne a) (hb : LowersDegreeByOne b) (s : ℂ) : LowersDegreeByOne (SelfAdjointFunctionalCalculus.lc a s b) := by
  intro x P Q h
  by_contra hc
  have h1 : a x P Q = 0 := by_contra fun e => hc (ha x P Q e)
  have h2 : b x P Q = 0 := by_contra fun e => hc (hb x P Q e)
  exact h (by simp [SelfAdjointFunctionalCalculus.lc, h1, h2])
theorem IsHomotopicKernel.trans {a b c : GC N → CochainMatrix N δ} (h : IsHomotopicKernel w a b) (g : IsHomotopicKernel w b c) : IsHomotopicKernel w a c := by
  obtain ⟨h₁, k₁, d₁, e₁⟩ := h
  obtain ⟨h₂, k₂, d₂, e₂⟩ := g
  refine ⟨SelfAdjointFunctionalCalculus.lc h₁ 1 h₂, SelfAdjointFunctionalCalculus.ker_lc k₁ k₂ 1, deg1_lc d₁ d₂ 1, fun x => ?_⟩
  rw [SelfAdjointFunctionalCalculus.dK_one_lc k₁ k₂, one_smul, ← e₁, ← e₂]; abel
theorem IsHomotopicKernel.symm {a b : GC N → CochainMatrix N δ} (h : IsHomotopicKernel w a b) : IsHomotopicKernel w b a := by
  obtain ⟨h₁, k₁, d₁, e₁⟩ := h
  have k₀ : Ker w (fun _ : GC N => (0 : CochainMatrix N δ)) := SelfAdjointFunctionalCalculus.ker_zero
  have d₀ : LowersDegreeByOne (fun _ : GC N => (0 : CochainMatrix N δ)) := fun x P Q e => (e (by simp)).elim
  refine ⟨SelfAdjointFunctionalCalculus.lc (fun _ => 0) (-1) h₁, SelfAdjointFunctionalCalculus.ker_lc k₀ k₁ (-1), deg1_lc d₀ d₁ (-1), fun x => ?_⟩
  rw [SelfAdjointFunctionalCalculus.dK_one_lc k₀ k₁, SelfAdjointFunctionalCalculus.dK_zero_kernel 1 (Or.inr rfl), ← e₁]; simp
theorem iter_eq_cpow (S B : GC N → CochainMatrix N δ) (j : ℕ) : (fun A' => kernelConvolution₂ μ S A')^[j] B = cpow μ S B j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
theorem chain_iter (hK : ChainMapKernelAlgebra (N := N)) (hμ : μ.IsHaarMeasure) {S A : GC N → CochainMatrix N δ} (hS : Chain w S) (hA : Chain w A)
    (j : ℕ) : Chain w ((fun A' => kernelConvolution₂ μ S A')^[j] A) := by
  induction j with
  | zero => exact hA
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (hK δ w μ hμ).2.1 _ _ hS ih
def SandwichedConvPower (μ : Measure (GC N)) (S Φ' Φ'' : GC N → CochainMatrix N δ) (j : ℕ) : GC N → CochainMatrix N δ :=
  kernelConvolution₂ μ Φ' (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ S A')^[j] S) Φ'')
theorem auxKernel_chain_property (hK : ChainMapKernelAlgebra (N := N)) (hμ : μ.IsHaarMeasure) {S Φ' Φ'' : GC N → CochainMatrix N δ} (hS : Chain w S)
    (h' : Chain w Φ') (h'' : Chain w Φ'') (j : ℕ) : Chain w (SandwichedConvPower μ S Φ' Φ'' j) :=
  (hK δ w μ hμ).2.1 _ _ h' ((hK δ w μ hμ).2.1 _ _ (chain_iter hK hμ hS hS j) h'')
theorem conv_pow_conv_homotopic (hK : ChainMapKernelAlgebra (N := N)) (hE : EulerPoincareHomotopy (N := N)) (hμ : μ.IsHaarMeasure) {S Φ' Φ'' Ψ : GC N → CochainMatrix N δ}
    (hS : IsHomotopicToOne w μ S) (h' : IsHomotopicToOne w μ Φ') (h'' : Chain w Φ'') (r'' : ∀ A, Chain w A → IsHomotopicKernel w (kernelConvolution₂ μ A Φ'') A)
    (hΨ : Chain w Ψ) (rΨ : ∀ A, Chain w A → IsHomotopicKernel w (kernelConvolution₂ μ A Ψ) A) (j : ℕ) : IsHomotopicKernel w (SandwichedConvPower μ S Φ' Φ'' j) Ψ := by
  have cX := chain_iter (w := w) hK hμ hS.1 hS.1 j
  have cY : Chain w (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ S A')^[j] S) Φ'') := (hK δ w μ hμ).2.1 _ _ cX h''
  have s1 : IsHomotopicKernel w (SandwichedConvPower μ S Φ' Φ'' j) (kernelConvolution₂ μ ((fun A' => kernelConvolution₂ μ S A')^[j] S) Φ'') := h'.2 _ cY
  have s2 := r'' _ cX
  have s3 : IsHomotopicKernel w ((fun A' => kernelConvolution₂ μ S A')^[j] S) S := (hE δ w μ hμ).2.2 S S j hS hS.1
  have s4 : IsHomotopicKernel w (kernelConvolution₂ μ S Ψ) S := rΨ S hS.1
  have s5 : IsHomotopicKernel w (kernelConvolution₂ μ S Ψ) Ψ := hS.2 Ψ hΨ
  exact s1.trans (s2.trans (s3.trans (s4.symm.trans s5)))
end TwistedTraceFormula.J
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.J
open UnitaryBaseChange TwistedTraceFormula
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {μ : Measure (GC N)}
theorem ball_mono {R R' : ℝ} (h : R ≤ R') {y : GC N} (hb : memExpEntryBall R y) : memExpEntryBall R' y := fun a b =>
  ⟨(hb a b).1.trans (Real.exp_le_exp.2 h), (hb a b).2.trans (Real.exp_le_exp.2 h)⟩
theorem exists_ball {k : GC N → CochainMatrix N δ} (hk : HasCompactSupport k) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, k y ≠ 0 → memExpEntryBall R y := by
  let f : GC N → (Fin N → Fin N → ℂ) × (Fin N → Fin N → ℂ) := fun y =>
    (fun a b => (y : Matrix (Fin N) (Fin N) ℂ) a b, fun a b => ((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) a b)
  have c1 : Continuous fun y : GC N => (y : Matrix (Fin N) (Fin N) ℂ) := Units.continuous_val
  have c2 : Continuous fun y : GC N => ((y⁻¹ : GC N) : Matrix (Fin N) (Fin N) ℂ) := Units.continuous_val.comp continuous_inv
  have hf : Continuous f := (continuous_pi fun a => continuous_pi fun b => c1.matrix_elem a b).prodMk
    (continuous_pi fun a => continuous_pi fun b => c2.matrix_elem a b)
  obtain ⟨C, hC⟩ := hk.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨Real.log (max C 1), Real.log_nonneg (le_max_right _ _), fun y hy a b => ?_⟩
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]
  have h := (hC y (subset_tsupport _ hy)).trans (le_max_left C 1)
  exact ⟨((norm_le_pi_norm _ b).trans (norm_le_pi_norm (f y).1 a)).trans ((norm_fst_le (f y)).trans h),
    ((norm_le_pi_norm _ b).trans (norm_le_pi_norm (f y).2 a)).trans ((norm_snd_le (f y)).trans h)⟩
theorem kernelL1Norm_nonneg₂ (k : GC N → CochainMatrix N δ) : 0 ≤ L1K μ k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
theorem pow_bd {b0 b1 b2 : ℝ} (h0 : 1 ≤ b0) (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (a m : ℕ) :
    b0 * (b1 ^ (a * m + 1) * b2) ≤ (b0 * b1 ^ (a + 1) * b2) ^ (m + 1) := by
  rw [mul_pow, mul_pow, ← pow_mul]
  have e0 : b0 ≤ b0 ^ (m + 1) := le_self_pow₀ h0 (by omega)
  have e2 : b2 ≤ b2 ^ (m + 1) := le_self_pow₀ h2 (by omega)
  have e1 : b1 ^ (a * m + 1) ≤ b1 ^ ((a + 1) * (m + 1)) := pow_le_pow_right₀ h1 (by nlinarith)
  have p1 : 0 ≤ b1 ^ (a * m + 1) := by positivity
  calc b0 * (b1 ^ (a * m + 1) * b2) ≤ b0 ^ (m + 1) * (b1 ^ ((a + 1) * (m + 1)) * b2 ^ (m + 1)) := by gcongr
    _ = _ := by ring
theorem growth (hK : ChainMapKernelAlgebra (N := N)) (hL : L1Conv (N := N)) (hμ : μ.IsHaarMeasure) {S Φ' Φ'' : GC N → CochainMatrix N δ}
    (hS : Chain w S) (h' : Chain w Φ') (h'' : Chain w Φ'') (a r : ℕ) :
    ∃ R B : ℝ, 1 ≤ R ∧ 1 ≤ B ∧ ∀ m : ℕ, (∀ y, SandwichedConvPower μ S Φ' Φ'' (a * m) y ≠ 0 → memExpEntryBall (R * (m + 1)) y) ∧
      ∀ s ≤ r, CnK s (SandwichedConvPower μ S Φ' Φ'' (a * m)) ≤ B ^ (m + 1) := by
  obtain ⟨R1, p1, b1⟩ := exists_ball hS.1.cs
  obtain ⟨R2, p2, b2⟩ := exists_ball h'.1.cs
  obtain ⟨R3, p3, b3⟩ := exists_ball h''.1.cs
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set c := R1 + Real.log N + 1 with hc
  have q := hK δ w μ hμ
  set ℓ := L1K μ S
  set ℓ' := L1K μ Φ'
  have l0 : 0 ≤ ℓ := kernelL1Norm_nonneg₂ _
  have l0' : 0 ≤ ℓ' := kernelL1Norm_nonneg₂ _
  let sc : ℝ := ∑ s ∈ Finset.range (r + 1), |CnK s Φ''|
  have s0 : 0 ≤ sc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + a * c + R1 + R2 + R3 + 2 * c, (1 + ℓ') * (1 + ℓ) ^ (a + 1) * (1 + sc), ?_, ?_, fun m => ?_⟩
  · have : 0 ≤ (a : ℝ) * c := by positivity
    linarith
  · have e : (1 : ℝ) ≤ (1 + ℓ) ^ (a + 1) := one_le_pow₀ (by linarith)
    have e' : (1 : ℝ) ≤ 1 + ℓ' := by linarith
    have e'' : (1 : ℝ) ≤ 1 + sc := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hX := fun s => (hL δ w μ hμ).2 S S R1 R1 s hS.1 hS.1 p1 p1 b1 b1 (a * m)
  have cX : Chain w ((fun A' => kernelConvolution₂ μ S A')^[a * m] S) := chain_iter hK hμ hS hS _
  have eX : (fun A' => kernelConvolution₂ μ S A')^[a * m] S = cpow μ S S (a * m) := iter_eq_cpow _ _ _
  set X := (fun A' => kernelConvolution₂ μ S A')^[a * m] S with hXd
  have cY : Chain w (kernelConvolution₂ μ X Φ'') := q.2.1 _ _ cX h''
  obtain ⟨-, -, sup, l1, -⟩ := hX 0
  rw [← eX] at sup l1
  refine ⟨fun y hy => ?_, fun s hs => ?_⟩
  · have bY := q.2.2.2.2.2.1 X Φ'' _ _ cX.1 h''.1 sup b3
    have bB := q.2.2.2.2.2.1 Φ' _ _ _ h'.1 cY.1 b2 bY y hy
    refine ball_mono ?_ bB
    have t1 : 0 ≤ (1 + R1 + R2 + R3 + 2 * c) * (m : ℝ) := by positivity
    have t2 : 0 ≤ (a : ℝ) * c := by positivity
    push_cast
    nlinarith
  · have u1 : CnK s (SandwichedConvPower μ S Φ' Φ'' (a * m)) ≤ ℓ' * CnK s (kernelConvolution₂ μ X Φ'') := q.2.2.2.2.2.2.1 _ _ s h'.1 cY.1
    have u2 : CnK s (kernelConvolution₂ μ X Φ'') ≤ L1K μ X * CnK s Φ'' := q.2.2.2.2.2.2.1 _ _ s cX.1 h''.1
    have xn : 0 ≤ L1K μ X := kernelL1Norm_nonneg₂ _
    have u3 : L1K μ X ≤ (1 + ℓ) ^ (a * m + 1) := by
      refine l1.trans ?_
      calc ℓ ^ (a * m) * ℓ = ℓ ^ (a * m + 1) := by ring
        _ ≤ _ := pow_le_pow_left₀ l0 (by linarith) _
    have u4 : |CnK s Φ''| ≤ 1 + sc := by
      have : |CnK s Φ''| ≤ sc := Finset.single_le_sum (f := fun s => |CnK s Φ''|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs))
      linarith
    have b1 : (0 : ℝ) ≤ (1 + ℓ) ^ (a * m + 1) := pow_nonneg (by linarith) _
    have u5 : L1K μ X * CnK s Φ'' ≤ (1 + ℓ) ^ (a * m + 1) * (1 + sc) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) xn).trans (mul_le_mul u3 u4 (abs_nonneg _) b1)
    have p5 : 0 ≤ (1 + ℓ) ^ (a * m + 1) * (1 + sc) := mul_nonneg b1 (by linarith)
    refine (u1.trans ((mul_le_mul_of_nonneg_left (u2.trans u5) l0').trans ?_)).trans
      (pow_bd (by linarith) (by linarith) (by linarith) a m)
    exact mul_le_mul_of_nonneg_right (by linarith) p5
end TwistedTraceFormula.J
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
  (μ : Measure (GC N)) [μ.IsHaarMeasure]
abbrev Fam (N : ℕ) := (π : UnitaryContinuousRep (GC N)) → RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)
def CommutesWithGroup₂ (Z : Fam N) : Prop := ∀ π g, Commute (Z π) (smoothVectorAction (SymmetricComplexGL N) π g)
theorem TT_U {Z : Fam N} (hU : CommutesWithGroup₂ Z) {π : UnitaryContinuousRep (GC N)} (c : DD w π) : BumpSmoothing.TT w π (Z π) c ∈ DD w π := by
  refine ⟨fun g hg p => ?_, fun p => (Z π _).2⟩
  have hc := c.2.1 g hg
  have e : (⟨c.1 p, c.2.2 p⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) = ∑ q, kA w g p q • (⟨π.ρ g (c.1 q), rho_mem (c.2.2 q) g⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :=
    Subtype.ext (by simp [hc p])
  rw [BumpSmoothing.TT_ap, e, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
  exact Finset.sum_congr rfl fun q _ => congrArg _
    (congrArg Subtype.val (LinearMap.congr_fun (hU π g).eq ⟨c.1 q, c.2.2 q⟩)).symm
def IsHomotopicToScalar (Z : Fam N) (s : ℂ) : Prop := ∀ A, Chain w A → ∃ A' h, Chain w A' ∧ Ker w h ∧ LowersDegreeByOne h ∧
  (∀ x, A' x - s • A x = dK w 1 h x) ∧ ∀ (π : UnitaryContinuousRep (GC N)) (c : DD w π), opF μ π A' c.1 = opF μ π A (BumpSmoothing.TT w π (Z π) c)
variable {w μ}
theorem TT_lc {π : UnitaryContinuousRep (GC N)} (Z Z' : RR (SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)) (t : ℂ) (c : DD w π) :
    BumpSmoothing.TT w π (Z + t • Z') c = BumpSmoothing.TT w π Z c + t • BumpSmoothing.TT w π Z' c := by
  ext p; rfl
theorem IsHomotopicToScalar.one : IsHomotopicToScalar w μ (fun _ => 1) 1 := fun A hA => ⟨A, _, hA, ker_zero, deg1_zero, fun x => by
    rw [dK_zero_kernel 1 (Or.inr rfl)]; simp, fun π c => by
    congr 1⟩
theorem IsHomotopicToScalar.zero : IsHomotopicToScalar w μ (fun _ => 0) 0 := fun A hA => ⟨_, _, chain_zero, ker_zero, deg1_zero, fun x => by
    rw [dK_zero_kernel 1 (Or.inr rfl)]; simp, fun π c => by
    rw [opF_zero_kernel]
    have : BumpSmoothing.TT w π 0 c = 0 := by ext p; rfl
    rw [this, ← opA_eq_opF π μ hA.1, map_zero]⟩
theorem IsHomotopicToScalar.congr {Z Z' : Fam N} {s s' : ℂ} (h : IsHomotopicToScalar w μ Z s) (e : ∀ π, Z π = Z' π) (e' : s = s') : IsHomotopicToScalar w μ Z' s' := by
  have : Z = Z' := funext e
  subst this; subst e'; exact h
theorem IsHomotopicToScalar.lc {Z Z' : Fam N} {s s' : ℂ} (h : IsHomotopicToScalar w μ Z s) (h' : IsHomotopicToScalar w μ Z' s') (t : ℂ) :
    IsHomotopicToScalar w μ (fun π => Z π + t • Z' π) (s + t * s') := fun A hA => by
  obtain ⟨A₁, h₁, c₁, k₁, d₁, e₁, o₁⟩ := h A hA
  obtain ⟨A₂, h₂, c₂, k₂, d₂, e₂, o₂⟩ := h' A hA
  refine ⟨SelfAdjointFunctionalCalculus.lc A₁ t A₂, SelfAdjointFunctionalCalculus.lc h₁ t h₂, chain_lc c₁ c₂ t, ker_lc k₁ k₂ t, deg1_lc d₁ d₂ t, fun x => ?_, fun π c => ?_⟩
  · rw [dK_one_lc k₁ k₂, ← e₁, ← e₂]
    simp only [SelfAdjointFunctionalCalculus.lc, smul_sub, add_smul, mul_smul]; abel
  · rw [opF_linearCombination μ π c₁.1 c₂.1, o₁, o₂, TT_lc, opF_apply_add_smul μ π hA.1]
theorem IsHomotopicToScalar.mul {Z Z' : Fam N} {s s' : ℂ} (h : IsHomotopicToScalar w μ Z s) (h' : IsHomotopicToScalar w μ Z' s') (hU : CommutesWithGroup₂ Z') :
    IsHomotopicToScalar w μ (fun π => Z π * Z' π) (s * s') := fun A hA => by
  obtain ⟨A₁, h₁, c₁, k₁, d₁, e₁, o₁⟩ := h A hA
  obtain ⟨A₂, h₂, c₂, k₂, d₂, e₂, o₂⟩ := h' A₁ c₁
  refine ⟨A₂, SelfAdjointFunctionalCalculus.lc h₂ s' h₁, c₂, ker_lc k₂ k₁ s', deg1_lc d₂ d₁ s', fun x => ?_, fun π c => ?_⟩
  · rw [dK_one_lc k₂ k₁, ← e₁, ← e₂]
    simp only [smul_sub, mul_comm s s', mul_smul]; abel
  · rw [o₂]
    have := o₁ π ⟨_, TT_U w hU c⟩
    exact this
theorem IsHomotopicToScalar.sum {J : Type} (t : Finset J) {Z : J → Fam N} (h : ∀ j ∈ t, IsHomotopicToScalar w μ (Z j) 0) :
    IsHomotopicToScalar w μ (fun π => ∑ j ∈ t, Z j π) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact IsHomotopicToScalar.zero.congr (fun π => by simp) rfl
  | insert a t ha ih =>
    exact ((ih fun j hj => h j (Finset.mem_insert_of_mem hj)).lc (h a (Finset.mem_insert_self _ _)) 1).congr
      (fun π => by rw [Finset.sum_insert ha, one_smul, add_comm]) (by simp)
theorem IsHomotopicToScalar.empty [IsEmpty δ] {Z : Fam N} {s : ℂ} (h : IsHomotopicToScalar w μ Z s) (s' : ℂ) : IsHomotopicToScalar w μ Z s' := fun A hA => by
  obtain ⟨A₁, h₁, c₁, k₁, d₁, e₁, o₁⟩ := h A hA
  have : Subsingleton (CochainMatrix N δ) := ⟨fun a b => by ext P; exact isEmptyElim P.2⟩
  exact ⟨A₁, h₁, c₁, k₁, d₁, fun x => Subsingleton.elim _ _, o₁⟩
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
  (μ : Measure (GC N)) [hμ : μ.IsHaarMeasure]
def IsGelfandScalarDual : Prop := ∀ h r k, gelfandInvariant₂ (fun Z (M : Matrix δ δ ℂ) => -(w.dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h r k 1 = cW w h r k • (1 : Matrix δ δ ℂ)
variable {w}
theorem KO_gE_of_zHom (hz : GelfandInvariantWignerHomotopy (N := N)) (hg : IsGelfandScalarDual w) (h r k) : IsHomotopicToScalar w μ (fun π => gE π h r k) (cW w h r k) := fun A hA => by
  obtain ⟨A', hh, c1, k1, d1, e1, o⟩ := hz δ w μ hμ h r k (hg h r k) A hA
  refine ⟨A', hh, c1, k1, d1, e1, fun π c => ?_⟩
  rw [o π c.1 c.2.1 c.2.2]
  congr 1
  ext p
  exact (gE_coe π h r k ⟨c.1 p, c.2.2 p⟩).symm
theorem KO_zP_of_zHom (hz : GelfandInvariantWignerHomotopy (N := N)) (hg : IsGelfandScalarDual w) (h k) : IsHomotopicToScalar w μ (fun π => shiftedGelfandOperator π (cW w h false k) h k) 0 :=
  ((KO_gE_of_zHom μ hz hg h false k).lc IsHomotopicToScalar.one (-cW w h false k)).congr (fun π => LinearMap.ext fun v => by simp [shiftedGelfandOperator, sub_eq_add_neg, neg_smul]) (by simp)
theorem KO_zQ_of_zHom (hz : GelfandInvariantWignerHomotopy (N := N)) (hg : IsGelfandScalarDual w) (h k) : IsHomotopicToScalar w μ (fun π => shiftedGelfandNormSquare π (cW w h false k) h k) 0 := by
  have h1 := (IsHomotopicToScalar.zero.lc (KO_gE_of_zHom μ hz hg (!h) true k) ((-1 : ℂ) ^ k)).lc IsHomotopicToScalar.one (-(starRingEnd ℂ) (cW w h false k))
  have h2 := h1.congr (Z' := fun π => zD π (cW w h false k) h k) (fun π => LinearMap.ext fun v => by simp [zD, sub_eq_add_neg, neg_smul]) rfl
  exact (h2.mul (KO_zP_of_zHom μ hz hg h k) (fun π g => commute_zP_rV π _ h k g)).congr (fun π => rfl) (by simp)
def ContragredientDerivative (w : (SymmetricComplexGL N).CoefficientSystem δ) : ComplexSquareMatrix₂ (Fin N) →ₗ[ℝ] RR (Matrix δ δ ℂ) where
  toFun Z := LinearMap.mulLeft ℂ (-(dWRealLinear w Z)ᵀ)
  map_add' Z Z' := LinearMap.ext fun M => by simp [add_mul, Matrix.transpose_add]; abel
  map_smul' r Z := LinearMap.ext fun M => by simp [Matrix.transpose_smul]
theorem cas_eq_two_mul_cW_add (hg : IsGelfandScalarDual w) [Nonempty δ] : (w.cas : ℂ) = 2 * (cW w true false 2 + cW w false false 2) := by
  have c := casimir_eq_two_smul_gelfand_add (ContragredientDerivative w) (1 : Matrix δ δ ℂ)
  have e1 : gelfandInvariant₂ (fun Z v => ContragredientDerivative w Z v) true false 2 (1 : Matrix δ δ ℂ) = cW w true false 2 • 1 := hg true false 2
  have e2 : gelfandInvariant₂ (fun Z v => ContragredientDerivative w Z v) false false 2 (1 : Matrix δ δ ℂ) = cW w false false 2 • 1 := hg false false 2
  rw [e1, e2] at c
  have e3 : (∑ i, ContragredientDerivative w (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i) * ContragredientDerivative w (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i) - ∑ a, ContragredientDerivative w (UnitaryBaseChange.Sy.SkewHermitianBasisMatrix a) * ContragredientDerivative w (UnitaryBaseChange.Sy.SkewHermitianBasisMatrix a)) (1 : Matrix δ δ ℂ) =
      (∑ i, w.dW ((SymmetricComplexGL N).Y i) * w.dW ((SymmetricComplexGL N).Y i) - ∑ a, w.dW ((SymmetricComplexGL N).X a) * w.dW ((SymmetricComplexGL N).X a))ᵀ := by
    have t : ∀ Z : ComplexSquareMatrix₂ (Fin N), (ContragredientDerivative w Z * ContragredientDerivative w Z) (1 : Matrix δ δ ℂ) = (w.dW (gZ Z) * w.dW (gZ Z))ᵀ := fun Z => by
      show -(dWRealLinear w Z)ᵀ * (-(dWRealLinear w Z)ᵀ * 1) = _
      rw [Matrix.transpose_mul]; simp [dWRealLinear]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, t, Matrix.transpose_sub, Matrix.transpose_sum]
    rfl
  rw [e3, w.casimirEq, Matrix.transpose_smul, Matrix.transpose_one] at c
  obtain ⟨i⟩ := ‹Nonempty δ›
  have := congrFun (congrFun c i) i
  simpa [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, mul_add, add_mul] using this
theorem gelfand_smoothVector_eq (π : UnitaryContinuousRep (GC N)) (h : Bool) (k : ℕ) (v : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    gelfandInvariant₂ (fun Z v => DerivedRepLinear π Z v) h false k v = gE π h false k v := Subtype.ext (by
  rw [gE_coe, gel_eq_sum_foldr, gel_eq_sum_foldr, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => fold_coe π h _ v)
theorem Cas_g (π : UnitaryContinuousRep (GC N)) : CasimirOnSmoothVectors (SymmetricComplexGL N) π = (2 : ℂ) • (gE π true false 2 + gE π false false 2) :=
  LinearMap.ext fun v => by
    have c := casimir_eq_two_smul_gelfand_add (DerivedRepLinear π) v
    rw [gelfand_smoothVector_eq, gelfand_smoothVector_eq] at c
    exact c
theorem KO_tv_of_zHom (hz : GelfandInvariantWignerHomotopy (N := N)) (hg : IsGelfandScalarDual w) : IsHomotopicToScalar w μ (fun π => tv w π - 1) 0 := by
  have h0 := ((IsHomotopicToScalar.one.lc IsHomotopicToScalar.one ((w.cas : ℂ) - 1)).lc (KO_gE_of_zHom μ hz hg true false 2) (-2)).lc (KO_gE_of_zHom μ hz hg false false 2) (-2)
  have h1 := h0.congr (Z' := fun π => tv w π - 1) (fun π => by
    rw [tv, Cas_g]; push_cast; module) rfl
  rcases isEmpty_or_nonempty δ with hE | hE
  · exact h1.empty 0
  · exact h1.congr (fun _ => rfl) (by rw [cas_eq_two_mul_cW_add hg]; ring)
theorem KO_Y_of_zHom (hz : GelfandInvariantWignerHomotopy (N := N)) (hg : IsGelfandScalarDual w) : IsHomotopicToScalar w μ (fun π => tY w π - 1) 0 :=
  ((KO_tv_of_zHom μ hz hg).lc (IsHomotopicToScalar.sum Finset.univ (Z := fun h π => ∑ k ∈ Finset.range (N + 1), shiftedGelfandNormSquare π (cW w h false k) h k)
    fun h _ => IsHomotopicToScalar.sum _ (Z := fun k π => shiftedGelfandNormSquare π (cW w h false k) h k) fun k _ => KO_zQ_of_zHom μ hz hg h k) 1).congr
    (fun π => by rw [tY, one_smul]; abel) (by simp)
theorem ker_Y (hz : GelfandInvariantWignerHomotopy (N := N)) (hg : IsGelfandScalarDual w) {A : GC N → CochainMatrix N δ} (hA : Chain w A) : ∃ A' h, Chain w A' ∧ Ker w h ∧ LowersDegreeByOne h ∧
    (∀ x, A' x = dK w 1 h x) ∧ ∀ (π : UnitaryContinuousRep (GC N)) (c : DD w π), opF μ π A' c.1 = opF μ π A (Yop w π c.1) := by
  obtain ⟨A', h, c1, k1, d1, e1, o⟩ := KO_Y_of_zHom μ hz hg A hA
  refine ⟨A', h, c1, k1, d1, fun x => ?_, fun π c => ?_⟩
  · rw [← e1 x]; simp
  · rw [o]; congr 1
    have : BumpSmoothing.TT w π (tY w π - 1) c = BumpSmoothing.TT w π (tY w π) c - c.1 := by ext p; rfl
    rw [this, TT_Y]; abel
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (π : UnitaryContinuousRep (GC N))
def DomainGelfandOperator : DD w π →ₗ[ℂ] CH π δ := BumpSmoothing.TT w π (tY w π - 1)
theorem Yl_apply₂ (c : DD w π) : DomainGelfandOperator w π c = Yop w π c.1 := by
  have : BumpSmoothing.TT w π (tY w π - 1) c = BumpSmoothing.TT w π (tY w π) c - c.1 := by ext p; rfl
  show BumpSmoothing.TT w π (tY w π - 1) c = _
  rw [this, TT_Y]; abel
theorem commutesWithGroup_tv_sub_one : CommutesWithGroup₂ (fun π => tv w π - 1) := fun π g => by
  have h : Commute (tv w π) (smoothVectorAction (SymmetricComplexGL N) π g) := LinearMap.ext fun v => Subtype.ext ((CZ_tv w π).rho v g)
  exact h.sub_left (Commute.one_left _)
def DomainLaplacian : DD w π →ₗ[ℂ] DD w π := LinearMap.codRestrict (DD w π) (BumpSmoothing.TT w π (tv w π - 1)) fun c => TT_U w (commutesWithGroup_tv_sub_one w) c
theorem coe_Dl_apply_eq_Lap (c : DD w π) : ((DomainLaplacian w π c : DD w π) : CH π δ) = Lap w π c.1 := by
  have e : BumpSmoothing.TT w π (tv w π - 1) c = BumpSmoothing.TT w π (tv w π) c - c.1 := by ext p; rfl
  show BumpSmoothing.TT w π (tv w π - 1) c = _
  rw [e, TT_lap]; abel
theorem coe_one_add_domainLaplacian_apply (c : DD w π) : ((((1 : Module.End ℂ (DD w π)) + DomainLaplacian w π) c : DD w π) : CH π δ) = c.1 + Lap w π c.1 := by
  show c.1 + ((DomainLaplacian w π c : DD w π) : CH π δ) = _
  rw [coe_Dl_apply_eq_Lap]
theorem coe_one_add_domainLaplacian_pow_apply (m : ℕ) (c : DD w π) : (((((1 : Module.End ℂ (DD w π)) + DomainLaplacian w π) ^ m) c : DD w π) : CH π δ) =
    (fun x => x + Lap w π x)^[m] c.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, coe_one_add_domainLaplacian_apply, ih, Function.iterate_succ_apply']
variable {w π}
theorem re_inner_zz_eq_norm_sq (c : DD w π) (h : Bool) (k : ℕ) :
    RCLike.re ⟪c.1, centralSquareOperator w π h k c.1⟫_ℂ = ‖zC π h false k c.1 - cW w h false k • c.1‖ ^ 2 := by
  rw [PiLp.inner_apply, map_sum, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun p _ => ?_
  set u : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := ⟨c.1 p, c.2.2 p⟩ with hu
  have e : ⟪c.1 p, centralSquareOperator w π h k c.1 p⟫_ℂ = ⟪(shiftedGelfandOperator π (cW w h false k) h k u).1, (shiftedGelfandOperator π (cW w h false k) h k u).1⟫_ℂ := by
    rw [zz_apply_eq_zQ w π c.1 c.2.2 h k p]
    exact (inner_zP_eq_inner_zD π _ h k u (shiftedGelfandOperator π _ h k u)).symm
  have e2 : (shiftedGelfandOperator π (cW w h false k) h k u).1 = (zC π h false k c.1 - cW w h false k • c.1) p := by
    simp only [shiftedGelfandOperator, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul, gE_coe]
    rfl
  rw [e, inner_self_eq_norm_sq, e2]
theorem Y_in (c : DD w π) : RCLike.re ⟪c.1, c.1 + Yop w π c.1⟫_ℂ = RCLike.re ⟪c.1, c.1 + Lap w π c.1⟫_ℂ +
    ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), ‖zC π h false k c.1 - cW w h false k • c.1‖ ^ 2 := by
  simp only [Yop, ← add_assoc, inner_add_right, map_add, inner_sum, map_sum, re_inner_zz_eq_norm_sq]
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.SelfAdjointFunctionalCalculus
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.ChevalleyEilenbergAlgebra TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
  {μ : Measure (GC N)} {R R₀ : CH π δ →L[ℂ] CH π δ}
theorem dom (h : IsCentralResolvent w μ π R) (h₀ : ResOf w μ π R₀) : Dom (CoK w π) (DD w π) (DomainGelfandOperator w π) (DomainLaplacian w π) R R₀ where
  cl := isClosed_CoK w
  le := inf_le_left
  sa := h.sa
  sa₀ := h₀.sa
  sp := spec01 h.sa h.nonneg h.le_one
  sp₀ := spec01 h₀.sa h₀.nonneg h₀.le_one
  inv := h.inv
  inv₀ := h₀.inv
  MapsIntoDomain c := by rw [Yl_apply₂]; exact (Y_mem w π c).1
  res c := by rw [Yl_apply₂]; exact h.res c.1 c.2.1 fun j _ => (Yop_iterate_mem_DD w π c j).2
  res₀ c := by rw [coe_Dl_apply_eq_Lap]; exact h₀.res c.1 c.2.1 c.2.2
  dn v hv ho := h.dn v hv fun c hc hs => by
    have := ho ⟨c, hc, hs 0 (Nat.zero_le _)⟩
    rwa [Yl_apply₂] at this
  dn₀ m v hv ho := h₀.dn m v hv fun c hc hs => by
    have := ho ⟨c, hc, hs 0 (Nat.zero_le _)⟩
    rwa [coe_one_add_domainLaplacian_pow_apply] at this
  form c := by
    have e := Y_in c
    have hn : 0 ≤ ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), ‖zC π h false k c.1 - cW w h false k • c.1‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [coe_Dl_apply_eq_Lap, Yl_apply₂]
    rw [inner_add_right, inner_add_right, map_add, map_add] at e
    linarith
theorem mono_T (h : IsCentralResolvent w μ π R) (h₀ : ResOf w μ π R₀) {j m : ℕ} (hj : j ≤ m) (c : DD w π) :
    ‖(fun x => x + Lap w π x)^[j] c.1‖ ≤ ‖(fun x => x + Lap w π x)^[m] c.1‖ := by
  have D := dom h h₀
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  set T : Module.End ℂ (DD w π) := (1 : Module.End ℂ (DD w π)) + DomainLaplacian w π with hT
  have e := D.pow₀ n ((T ^ j) c)
  have e2 : (T ^ n) ((T ^ j) c) = (T ^ (j + n)) c := by rw [add_comm, pow_add]; rfl
  rw [e2] at e
  rw [← coe_one_add_domainLaplacian_pow_apply, ← coe_one_add_domainLaplacian_pow_apply, ← e]
  exact pow_le (fun y => by simpa using R₀.le_of_opNorm_le h₀.le_one y) n _
theorem form_const (w : (SymmetricComplexGL N).CoefficientSystem δ) : ∃ (m : ℕ) (Cn : ℝ), 0 ≤ Cn ∧ ∀ (π : UnitaryContinuousRep (GC N)) (μ : Measure (GC N)) (R R₀ : CH π δ →L[ℂ] CH π δ),
    IsCentralResolvent w μ π R → ResOf w μ π R₀ → ∀ c : DD w π, RCLike.re ⟪c.1, c.1 + DomainGelfandOperator w π c⟫_ℂ ≤
      Cn * ‖(((((1 : Module.End ℂ (DD w π)) + DomainLaplacian w π) ^ m) c : DD w π) : CH π δ)‖ ^ 2 := by
  have hN := fun h k => nelsonCochainBound_holds N δ w h false k
  choose Cc mm hC using hN
  set m : ℕ := 1 + ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), mm h k with hm
  set B : ℝ := ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), (|Cc h k| + ‖cW w h false k‖) ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨m, 1 + B, by linarith, fun π μ R R₀ h h₀ c => ?_⟩
  rw [coe_one_add_domainLaplacian_pow_apply, Yl_apply₂, Y_in]
  set L : ℝ := ‖(fun x => x + Lap w π x)^[m] c.1‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  have b0 : ‖c.1‖ ≤ L := mono_T h h₀ (Nat.zero_le m) c
  have b1 : ‖c.1 + Lap w π c.1‖ ≤ L := mono_T h h₀ (j := 1) (by omega) c
  have b2 : RCLike.re ⟪c.1, c.1 + Lap w π c.1⟫_ℂ ≤ L ^ 2 := by
    calc _ ≤ ‖⟪c.1, c.1 + Lap w π c.1⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖c.1‖ * ‖c.1 + Lap w π c.1‖ := norm_inner_le_norm _ _
      _ ≤ L * L := mul_le_mul b0 b1 (norm_nonneg _) hL0
      _ = _ := by ring
  have b3 : ∀ h, ∀ k ∈ Finset.range (N + 1), ‖zC π h false k c.1 - cW w h false k • c.1‖ ^ 2 ≤ (|Cc h k| + ‖cW w h false k‖) ^ 2 * L ^ 2 := fun hh k hk => by
    have hle : mm hh k ≤ m := by
      have h1 : mm hh k ≤ ∑ k ∈ Finset.range (N + 1), mm hh k := Finset.single_le_sum (f := fun k => mm hh k) (fun _ _ => Nat.zero_le _) hk
      have h2 : ∑ k ∈ Finset.range (N + 1), mm hh k ≤ ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), mm h k :=
        Finset.single_le_sum (f := fun h => ∑ k ∈ Finset.range (N + 1), mm h k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ hh)
      omega
    have z1 := hC hh k π c.1 c.2.1 fun j _ => by
      rw [← coe_one_add_domainLaplacian_pow_apply]; exact (Subtype.property _ : _ ∈ DD w π).2
    have z2 : ‖zC π hh false k c.1‖ ≤ |Cc hh k| * L :=
      z1.trans (mul_le_mul (le_abs_self _) (mono_T h h₀ hle c) (norm_nonneg _) (abs_nonneg _))
    have z3 : ‖zC π hh false k c.1 - cW w hh false k • c.1‖ ≤ (|Cc hh k| + ‖cW w hh false k‖) * L := by
      calc _ ≤ ‖zC π hh false k c.1‖ + ‖cW w hh false k • c.1‖ := norm_sub_le _ _
        _ ≤ |Cc hh k| * L + ‖cW w hh false k‖ * L := by
          rw [norm_smul]; exact add_le_add z2 (mul_le_mul_of_nonneg_left b0 (norm_nonneg _))
        _ = _ := by ring
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) z3 2
  have b4 : ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), ‖zC π h false k c.1 - cW w h false k • c.1‖ ^ 2 ≤ B * L ^ 2 := by
    rw [hB, Finset.sum_mul]
    refine Finset.sum_le_sum fun hh _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => b3 hh k hk
  linarith
end TwistedTraceFormula.SelfAdjointFunctionalCalculus
end
end
