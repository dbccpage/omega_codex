import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LongWeylElement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
variable (n v) in
def ball (m : ℕ) : Set (Sym n (Fv F v)) := {b | ∀ i j, ‖b.1 i j‖ ≤ qv v ^ (m : ℤ)}
theorem ball_closed (m) : IsClosed (ball n v m) := by
  simp only [ball, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (continuous_subtype_val.matrix_elem i j).norm continuous_const
theorem ball_ex (b : Sym n (Fv F v)) : ∃ m, b ∈ ball n v m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖b.1 i j‖) (one_lt_residueCard₇ v)
  refine ⟨m, fun i j => ?_⟩
  rw [zpow_natCast]
  exact ((Finset.single_le_sum (f := fun j => ‖b.1 i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖b.1 i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans hm.le
theorem cell (b : Sym n (Fv F v)) : ∃ a c x, M.pr x ∈ Kv n v ∧ (w0 M)⁻¹ * M.nt b = M.mt a * M.nt c * x ∧
    IsIntegralMatrix₃ v a.val ∧ ∀ i j, ‖a.val.det‖ * ‖b.1 i j‖ ≤ 1 := by
  obtain ⟨a, c, x, hx, e⟩ := metaplectic_iwasawa_decomposition iwasawa_Siegel M ((w0 M)⁻¹ * M.nt b)
  have e' := congrArg M.pr e
  rw [pr_mt_mul_nt_mul, map_mul, map_inv, metaplectic_pr_w0_eq, M.proj_unipotentLift, ← inv_mul_eq_iff_eq_mul] at e'
  obtain ⟨c', hc⟩ := P_inv a c
  have hI := mem_integralSp_iff.1 hx
  rw [← e', hc] at hI
  change IsIntegralMatrix₃ v ((mS a⁻¹ * nS c').val * (((π0 n v)⁻¹).val * (nS b).val)) at hI
  rw [siegelLevi_mul_siegelUnipotent_val, π0_inv_val, siegelUnipotent_val] at hI
  simp only [fromBlocks_multiply, inv_inv, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.mul_one] at hI
  have hJ := (mem_integralGLSubgroup.1 (Jn_mem_integralGL (n := n) (v := v))).1
  have h1 : IsIntegralMatrix₃ v (a.valᵀ * (Jn n _).val) := fun i j => hI (.inr i) (.inl j)
  have h2 : IsIntegralMatrix₃ v (a.valᵀ * ((Jn n _).val * b.1)) := fun i j => hI (.inr i) (.inr j)
  have h3 : IsIntegralMatrix₃ v a.valᵀ := by simpa [Matrix.mul_assoc, antidiagonal_val_mul_self] using h1.mul hJ
  refine ⟨a, c, x, hx, e, h3.transpose, fun i j => ?_⟩
  have := (hJ.mul (h3.adjugate.mul h2)) i j
  rw [← Matrix.mul_assoc (adjugate _), adjugate_mul, det_transpose] at this
  simpa [← Matrix.mul_assoc, antidiagonal_val_mul_self] using this
variable (𝔣) in
def K2 (φ : 𝔣.Fn →ₗ[ℂ] ℂ) (du : Bool) (z : 𝔣.Z) (Y : ℕ) : Prop := ∀ ξ ∈ 𝔣.InducedFamilySpace z, ∃ C : ℝ,
  ∀ a : GL (Fin n) (Fv F v), IsIntegralMatrix₃ v a.val → ‖φ (rt (tw du a) ξ)‖ ≤ C * ‖a.val.det‖ ^ Y
theorem fin_bd {X A : Type} {S : Set X} (hS : S.Finite) {g : X → A → ℝ} {w : A → ℝ} {p : A → Prop}
    (hw : ∀ a, 0 ≤ w a) (h : ∀ x ∈ S, ∃ C, ∀ a, p a → g x a ≤ C * w a) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ∀ a, p a → g x a ≤ C * w a := by
  choose! C hC using h
  obtain ⟨B, hB⟩ := (hS.image C).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun x hx a ha => (hC x hx a ha).trans
    (mul_le_mul_of_nonneg_right ((hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (hw a))⟩
theorem intg (hL : StLift M) {du z f} (hf : IsInducedSection M 𝔣 du z f) {φ d} (h : K2 𝔣 φ du z (d + 1))
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure X)
    {j : X → Sym n (Fv F v)} (hj : Continuous j)
    (hμ : ∀ m, μ (j ⁻¹' ball n v m) ≤ ENNReal.ofReal ((qv v ^ d) ^ m)) :
    Integrable (fun x => φ (f ((w0 M)⁻¹ * M.nt (j x)))) μ := by
  obtain ⟨C, C0, hC⟩ := fin_bd (fin_K hf.2.1 hf.2.2.2) (fun a => by positivity)
    fun ξ ⟨x, _, e⟩ => h ξ (e ▸ hf.1 x)
  have q := residueCard_pos₃ v
  have q1 := one_lt_residueCard₇ v
  have key : ∀ b r, (r = 1 ∨ ∃ i j, r⁻¹ ≤ ‖b.1 i j‖) → 0 < r →
      ‖φ (f ((w0 M)⁻¹ * M.nt b))‖ ≤ C * r ^ (d + 1) := fun b r hr r0 => by
    obtain ⟨a, c, x, hx, e, ha, hb⟩ := cell (M := M) b
    have d1 := ha.det
    have : ‖a.val.det‖ ≤ r := by
      rcases hr with rfl | ⟨i, j, hr⟩
      · exact d1
      · rw [← mul_one r, ← mul_inv_le_iff₀' r0]
        exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans (hb i j)
    rw [e, hf.2.2.1, map_smul, norm_smul, norm_mul, M.γψ_norm _ (det_ne a), one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (norm_det_pos₂ a)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (norm_nonneg _) d1 ?_)).trans
      ((hC _ ⟨x, hx, rfl⟩ a ha).trans (by gcongr))
    simp; positivity
  refine integrable_dec μ (fun m => j ⁻¹' ball n v m) (fun m => ((ball_closed m).preimage hj).measurableSet)
    (fun x => ball_ex _) (C := C) (ρ := (qv v)⁻¹ ^ (d + 1)) (by positivity) (by positivity)
    (pow_le_one₀ (by positivity) (inv_residueCard_lt_one₂ v).le) ?_ hμ ?_ (fun x => by simpa using key _ 1 (.inl rfl) one_pos)
    fun x m hx => ?_
  · rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ q.ne', one_pow, one_mul]; exact inv_residueCard_lt_one₂ v
  · exact ((((isLocallyConstant_apply_mul_nt hL hf.2.2.2 _).comp φ).comp_continuous hj).continuous).aestronglyMeasurable
  · simp only [ball, Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, k, hx⟩ := hx
    rw [pow_right_comm]
    exact key _ _ (.inr ⟨i, k, by simpa using hx.le⟩) (by positivity)
theorem norm_inner_le_add_cauchy_schwarz {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) (x y : δ.V) :
    ‖δ.ip x y‖ ≤ (δ.ip x x).re + (δ.ip y y).re := by
  have pos : ∀ x, 0 ≤ (δ.ip x x).re := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (δ.ip_pos x h).le
  have s := δ.ip_symm x y
  have a := pos (x + y)
  have b := pos (x - y)
  have c := pos (x + Complex.I • y)
  have d := pos (x - Complex.I • y)
  simp [s] at a b c d
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have : |(δ.ip x y).re| ≤ ((δ.ip x x).re + (δ.ip y y).re) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have : |(δ.ip x y).im| ≤ ((δ.ip x x).re + (δ.ip y y).re) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith
theorem cof_bd (y) (w : 𝔣.Y) : ∃ C : ℝ, ∀ l : ∀ i, GL (𝔣.β.B i) (Fv F v),
    ‖𝔣.cof y (PiTensorProduct.map (fun i => (𝔣.δ i).π (l i)) w)‖ ≤ C := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨‖c‖ * ∏ i, (((𝔣.δ i).ip (y i) (y i)).re + ((𝔣.δ i).ip (x i) (x i)).re), fun l => ?_⟩
    simp only [map_smul, PiTensorProduct.map_tprod, Fam.cof, PiTensorProduct.lift.tprod, norm_smul,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, norm_prod]
    gcongr with i
    simpa [(𝔣.δ i).ip_inv] using norm_inner_le_add_cauchy_schwarz (𝔣.δ i) (y i) ((𝔣.δ i).π (l i) (x i))
  | add x x' a b =>
    obtain ⟨C, a⟩ := a; obtain ⟨C', b⟩ := b
    exact ⟨C + C', fun l => by rw [map_add, map_add]; exact norm_add_le_of_le (a l) (b l)⟩
def evalCoefficient (y : ∀ i, (𝔣.δ i).V) (h : GL (Fin n) (Fv F v)) : 𝔣.Fn →ₗ[ℂ] ℂ := 𝔣.cof y ∘ₗ LinearMap.proj h
theorem k2_cof (𝔣 : Fam n v) (Y : ℕ) : ∃ X : ℝ, ∀ du (z : 𝔣.Z), (∀ i, X ≤ (if du then -1 else 1) * (z i).re) →
    ∀ y, K2 𝔣 (evalCoefficient y 1) du z Y := by
  refine ⟨Y + ∑ i, |(𝔣.β.rho i).re|, fun du z hz y ξ hξ => ?_⟩
  have hr : ∀ i, |(𝔣.β.rho i).re| ≤ ∑ i, |(𝔣.β.rho i).re| := fun i =>
    Finset.single_le_sum (f := fun i => |(𝔣.β.rho i).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨C, C0, hC⟩ := fin_bd (A := ∀ i, GL (𝔣.β.B i) (Fv F v)) (p := fun _ => True) (w := fun _ => 1)
    (g := fun w l => ‖𝔣.cof y (PiTensorProduct.map (fun i => (𝔣.δ i).π (l i)) w)‖)
    ((Fam.smooth_of_mem_inducedFamilySpace hξ).isLocallyConstant.comp_continuous
      (continuous_subtype_val (p := (· ∈ IntegralGLSubgroup v (Fin n))))).range_finite (fun _ => zero_le_one)
    fun w _ => by simpa using cof_bd y w
  refine ⟨C, fun a ha => ?_⟩
  obtain ⟨l, p, k, hk, hQ, e⟩ := exists_parabolic_mul_integral 𝔣.β (tw du a)
  have hd : ∏ i, ‖(l i).val.det‖ = ‖(tw du a).val.det‖ := by
    rw [e, Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk, mul_one, hQ.det, norm_prod]
  simp only [evalCoefficient, LinearMap.comp_apply, LinearMap.proj_apply, rightTranslate_apply₂, one_mul]
  rw [e, (Fam.mem_Pi.1 hξ).2 l p k hQ, map_smul, norm_smul, mul_comm, norm_prod]
  refine mul_le_mul (by simpa using hC _ ⟨⟨k, hk⟩, rfl⟩ l trivial) ?_ (by positivity) C0
  have lp : ∀ i, 0 < ‖(l i).val.det‖ := fun i => norm_pos_iff.2 (l i).det_ne_zero
  simp only [Complex.norm_cpow_eq_rpow_re_of_pos (lp _), Complex.add_re]
  cases du
  · have hp : IsIntegralMatrix₃ v p.val := by
      have := ha.mul (mem_integralGLSubgroup.1 hk).2
      rwa [← Units.val_mul, show a * k⁻¹ = p from mul_inv_eq_iff_eq_mul.2 e] at this
    rw [show a = tw false a from rfl, ← hd, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge (lp i) (IsIntegralMatrix₃.det fun a b => hQ.2 i a b ▸ hp _ _) ?_
    have := hz i; have := hr i; have := neg_abs_le (𝔣.β.rho i).re
    simp at *; linarith
  · have hp : IsIntegralMatrix₃ v (p⁻¹).val := by
      have h1 : IsIntegralMatrix₃ v ((tw true a)⁻¹).val := fun i j => by
        simpa [tw, ← starGL_inv, starGL_val] using ha _ _
      have := (mem_integralGLSubgroup.1 hk).1.mul h1
      rwa [← Units.val_mul, e, show k * (p * k)⁻¹ = p⁻¹ by group] at this
    have : ‖a.val.det‖ = ∏ i, ‖(l i).val.det‖⁻¹ := by
      rw [Finset.prod_inv_distrib, hd]; simp [tw, starGL_det]
    rw [this, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (lp i).le]
    have h1 : ‖((l i)⁻¹).val.det‖ ≤ 1 := IsIntegralMatrix₃.det fun a b => hQ.inv.2 i a b ▸ hp _ _
    refine Real.rpow_le_rpow_of_exponent_le ((inv_le_one₀ (lp i)).1 (by simpa using h1)) ?_
    have := hz i; have := hr i; have := le_abs_self (𝔣.β.rho i).re
    simp at *; linarith
end SymplecticTransfer.IntertwiningOperatorMajorants
