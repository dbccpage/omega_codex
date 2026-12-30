import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.HomotopyToIdentity
section
open Matrix Filter Topology MeasureTheory Set LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)

variable {S} {μ : Measure G} {Φ : G → ExteriorAlgebraEndMatrix ι}
theorem smooth_r_inv (x : G) : IsSmoothAtVia S.r (fun x => S.r x⁻¹) x := by
  let u : G → Aˣ := fun x => ⟨S.r x, S.r x⁻¹, S.toLG.rr' x, S.toLG.rr x⟩
  exact ⟨Ring.inverse, contDiffAt_ringInverse ℝ (u x), .of_forall fun y => (Ring.inverse_unit (u y)).symm⟩
def r2 (S : Sym G A ι κ) (E : Type) (z : E × G) : E × A := (z.1, S.r z.2)
theorem r2c {E : Type} [TopologicalSpace E] : Continuous (r2 S E) := continuous_fst.prodMk ((rc S).comp continuous_snd)
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {z : E × G}
theorem smooth_prod_fst : IsSmoothAtVia (r2 S E) Prod.fst z := IsSmoothAtVia.self.clm (ContinuousLinearMap.fst ℝ E A)
theorem smooth_comp_snd {f : G → F} (h : IsSmoothAtVia S.r f z.2) : IsSmoothAtVia (r2 S E) (fun z => f z.2) z :=
  h.comp' continuousAt_snd (IsSmoothAtVia.self.clm (ContinuousLinearMap.snd ℝ E A))
def ProductRightFlow (S : Sym G A ι κ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ι) : Fl (r2 S E) where
  γ z t := (z.1, z.2 * S.ex (S.Y j) t)
  v := (0 : E →L[ℝ] E).prodMap (RightTranslationFlow S (S.Y j)).v
  cont z := continuousAt_const.prodMk ((RightTranslationFlow S (S.Y j)).cont z.2)
  zero z := by simp [LG.ex_zero]
  der z := (hasDerivAt_const _ _).prodMk ((RightTranslationFlow S (S.Y j)).der z.2)
end
variable (T : Sec S) (Φ) in
def SectionTranslatedKernel (z : (ι → ℝ) × G) : ExteriorAlgebraEndMatrix ι := Lam (T.N z.1) * Φ ((T.σ z.1)⁻¹ * z.2)
variable {T : Sec S} (h : EulerPoincareKernel S μ Φ)
include h
theorem smooth_Kk {z : (ι → ℝ) × G} (hz : z.1 ⬝ᵥ z.1 < T.a) : IsSmoothAtVia (r2 S _) (SectionTranslatedKernel Φ T) z := by
  refine (smooth_prod_fst.comp (contDiff_Lam₂.contDiffAt.comp _ (T.contDiffAt_N hz))).mul ((smooth_of_eulerPoincareKernel h _).comp'
    (((T.cont _ hz).comp continuousAt_fst).inv.mul continuousAt_snd) ?_)
  simp only [map_mul]
  exact (smooth_prod_fst.comp (T := fun y => S.r (T.σ y)⁻¹) (T.contDiffAt_section_inv _ hz)).mul (smooth_comp_snd IsSmoothAtVia.self)
theorem Kk_chain_identity {y : ι → ℝ} {x : G} (hy : y ⬝ᵥ y < T.a) {L} (hL : Lin (r2 S _) (SectionTranslatedKernel Φ T) (y, x) L) :
    ∑ l, eps ℝ l * L (Pi.single l 1, 0) = -∑ j, L (0, S.r x * (S.Y j).1) * eps ℝ j := by
  have sC : IsSmoothAtVia S.r (fun x' => Φ (x'⁻¹ * x)) (T.σ y) := (smooth_of_eulerPoincareKernel h _).comp' (by fun_prop) (by
    simp only [map_mul]; exact (smooth_r_inv _).mul (IsSmoothAtVia.const _))
  have h1 := T.dd_fderiv_fm (C := fun x' => Φ (x'⁻¹ * x)) (fun x' _ k hk => by
    rw [_root_.mul_inv_rev, mul_assoc, h.eqL _ (S.K.inv_mem hk)]) hy sC
  have h2 : ∀ l, fderiv ℝ (T.fm fun x' => Φ (x'⁻¹ * x)) y (Pi.single l 1) = L (Pi.single l 1, 0) := fun l => by
    have c : HasDerivAt (fun s : ℝ => y + s • (Pi.single l 1 : ι → ℝ)) (Pi.single l 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single l 1 : ι → ℝ)).const_add y
    exact (((T.contDiffAt_fm hy sC).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 c (by simp)).unique
      (hL (fun s => (y + s • (Pi.single l 1 : ι → ℝ), x)) 0 _ (by fun_prop) (by simp) (c.prodMk (hasDerivAt_const _ (S.r x))))
  have h3 : ∀ j, L (0, S.r x * (S.Y j).1) = Lam (T.N y) * RightBasisDerivative S j Φ ((T.σ y)⁻¹ * x) := fun j => by
    have := hL.hd (ProductRightFlow S _ j)
    refine this.unique (hasDerivAt_congr_of_eq (((smooth_of_eulerPoincareKernel h _).hd (RightTranslationFlow S (S.Y j))).const_mul _) (fun t => ?_) rfl)
    simp [SectionTranslatedKernel, ProductRightFlow, mul_assoc]
  have h4 : ∀ j, RightBasisDerivative S j (fun x' => Φ (x'⁻¹ * x)) (T.σ y) = -DL S j Φ ((T.σ y)⁻¹ * x) := fun j => by
    obtain ⟨L', h'⟩ := (smooth_of_eulerPoincareKernel h ((T.σ y)⁻¹ * x)).lin
    refine (hasDerivAt_congr_of_eq (h'.hd (LF S (-S.Y j))) (fun t => ?_) ?_).deriv
    · simp [LG.ex_neg, mul_assoc]
    · simp [h'.D]
  simp only [exteriorDerivSymbol_apply, h2, dG, h4, mul_neg, Finset.sum_neg_distrib, Phi_chain h] at h1
  simp only [h1, h3, Finset.mul_sum, mul_assoc]
variable {q : G → ι → ℝ} (hq : ∀ x, IsSmoothAtVia S.r q x) (qK : ∀ k ∈ S.K, ∀ x, q (x * k) = q x)
  (qa : ∀ x, 4 * (q x ⬝ᵥ q x) < T.a)
variable (T Φ q) in
def LefschetzHomotopySupertrace (z : ℝ × G) : ℝ := (exteriorParityMatrix ℝ * (Lam (z.1 • Dm S q z.2) * SectionTranslatedKernel Φ T (z.1 • q z.2, z.2))).trace
variable (T Φ q) in
def Hf (j : ι) (z : ℝ × G) : ℝ :=
  (exteriorParityMatrix ℝ * (eps ℝ j * (Lam (z.1 • Dm S q z.2) * io (q z.2) * SectionTranslatedKernel Φ T (z.1 • q z.2, z.2)))).trace
include hq qa
theorem in_ball {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) (x) : (t • q x) ⬝ᵥ (t • q x) < T.a := by
  have : 0 ≤ q x ⬝ᵥ q x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) this).trans_lt (qa x)
theorem smooth_Wf_and_Hf {z : ℝ × G} (ht : z.1 ∈ Icc (-2 : ℝ) 2) :
    IsSmoothAtVia (r2 S ℝ) (LefschetzHomotopySupertrace Φ T q) z ∧ ∀ j, IsSmoothAtVia (r2 S ℝ) (Hf Φ T q j) z := by
  have s1 : IsSmoothAtVia (r2 S ℝ) (fun z => Lam (z.1 • Dm S q z.2)) z :=
    (smooth_prod_fst.smul (smooth_comp_snd (smooth_Dm (hq _)))).comp contDiff_Lam₂.contDiffAt
  have s0 : IsSmoothAtVia (r2 S ℝ) (fun z => z.1 • q z.2) z := smooth_prod_fst.smul (smooth_comp_snd (hq _))
  have s2 : IsSmoothAtVia (r2 S ℝ) (fun z => SectionTranslatedKernel Φ T (z.1 • q z.2, z.2)) z :=
    (smooth_Kk h (z := (z.1 • q z.2, z.2)) (in_ball h hq qa ht _)).comp' (φ := fun z : ℝ × G => (z.1 • q z.2, z.2))
      ((s0.cont r2c.continuousAt).prodMk continuousAt_snd) (s0.prod (smooth_comp_snd IsSmoothAtVia.self))
  exact ⟨((IsSmoothAtVia.const _).mul (s1.mul s2)).clm trL, fun j => ((IsSmoothAtVia.const _).mul ((IsSmoothAtVia.const _).mul
    ((s1.mul ((smooth_comp_snd (hq _)).comp contDiff_io.contDiffAt)).mul s2))).clm trL⟩
include qK
theorem hasDerivAt_lefschetzHomotopySupertrace {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) (x) :
    HasDerivAt (fun t => LefschetzHomotopySupertrace Φ T q (t, x)) (∑ j, (ProductRightFlow S ℝ j).D (Hf Φ T q j) (t, x)) t := by
  have hy := in_ball h hq qa ht x
  obtain ⟨L, hL⟩ := (smooth_Kk h (z := (t • q x, x)) hy).lin
  have ch := Kk_chain_identity h hy hL
  have bs : ∀ v, L (v, 0) = ∑ l, v l • L (Pi.single l 1, 0) := fun v =>
    clm_basis (L.comp (ContinuousLinearMap.inl ℝ _ _)) v
  have d1 := (hasDerivAt_Lam₂ ((hasDerivAt_id' t).smul_const (Dm S q x))).fun_mul
    (hL (fun s => (s • q x, x)) t _ (by fun_prop) rfl (((hasDerivAt_id' t).smul_const (q x)).prodMk
      (hasDerivAt_const _ (S.r x))))
  refine hasDerivAt_congr_of_eq (trL.hasFDerivAt.comp_hasDerivAt _ (d1.const_mul (exteriorParityMatrix ℝ))) (fun _ => rfl) ?_
  have d2 : ∀ j, (ProductRightFlow S ℝ j).D (Hf Φ T q j) (t, x) = (exteriorParityMatrix ℝ * (eps ℝ j *
      ((dL (t • Dm S q x) (t • of fun i => RightBasisDerivative S j (RightBasisDerivative S i q) x) * io (q x) + Lam (t • Dm S q x) * io (Dm S q x j)) *
        SectionTranslatedKernel Φ T (t • q x, x) + Lam (t • Dm S q x) * io (q x) *
          (∑ l, (t • Dm S q x) j l • L (Pi.single l 1, 0) + L (0, S.r x * (S.Y j).1))))).trace := fun j => by
    have dq := (hq x).hd (RightTranslationFlow S (S.Y j))
    have := ((hasDerivAt_Lam₂ ((hasDerivAt_Dm (hq x) j).fun_const_smul t)).fun_mul (ioL.hasFDerivAt.comp_hasDerivAt _ dq)).fun_mul
      (hL (fun s => (t • q (x * S.ex (S.Y j) s), x * S.ex (S.Y j) s)) 0 _
        ((dq.fun_const_smul t).continuousAt.prodMk ((RightTranslationFlow S (S.Y j)).cont x)) (by simp [LG.ex_zero])
        ((dq.fun_const_smul t).prodMk ((RightTranslationFlow S (S.Y j)).der x)))
    have := trL.hasFDerivAt.comp_hasDerivAt _ ((this.const_mul (eps ℝ j)).const_mul (exteriorParityMatrix ℝ))
    refine (hasDerivAt_congr_of_eq this (fun _ => rfl) ?_).deriv
    rw [← bs, ← map_add]
    simp only [trL_apply, LG.ex_zero, mul_one, Function.comp, ioL_apply, RF_gamma_eq_mul_ex, Prod.mk_add_mk, add_zero, zero_add, RF_v_eq_mul]
    rfl
  simp only [d2, ← trace_sum, ← Finset.mul_sum]
  rw [cartan _ _ _ (fun j i l => by simp [D_symm (hq x) qK j i]), ch, ← bs]
  simp only [mul_add, mul_sub, mul_neg, trace_add, trace_sub, trace_neg, one_smul, trL_apply, Finset.mul_sum, trace_sum]
  have : ∀ j (M : ExteriorAlgebraEndMatrix ι), (exteriorParityMatrix ℝ * (eps ℝ j * M)).trace = -(exteriorParityMatrix ℝ * (M * eps ℝ j)).trace := fun j M => by
    rw [← mul_assoc, sgn_eps, neg_mul, trace_neg, mul_assoc, trace_mul_comm, mul_assoc]
  simp only [this, mul_assoc, Finset.sum_neg_distrib]; ring
theorem hom [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Q : Set G} (hQ : IsCompact Q)
    (z : ∀ x ∉ Q, q x = 0 ∧ Φ x = 0) : ∫ x, LefschetzHomotopySupertrace Φ T q (1, x) ∂μ = 1 := by
  have K0 : ∀ (t : ℝ), ∀ x ∉ Q, SectionTranslatedKernel Φ T (t • q x, x) = 0 := fun t x hx => by simp [SectionTranslatedKernel, z x hx, T.σ0]
  have sl : ∀ {f : ℝ × G → ℝ} t x, IsSmoothAtVia (r2 S ℝ) f (t, x) → IsSmoothAtVia S.r (fun x => f (t, x)) x := fun t x s =>
    s.comp' (φ := fun x => (t, x)) (by fun_prop) ((IsSmoothAtVia.const t).prod IsSmoothAtVia.self)
  have H0 : ∀ j t, ∀ x ∉ Q, Hf Φ T q j (t, x) = 0 := fun j t x hx => by simp [Hf, K0 t x hx]
  have d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => ∫ x, LefschetzHomotopySupertrace Φ T q (t, x) ∂μ) 0 t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have tI : t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hasDerivAt_integral_of_compact_support₂ μ (W := fun t x => LefschetzHomotopySupertrace Φ T q (t, x)) (w := fun t x => ∑ j, (ProductRightFlow S ℝ j).D (Hf Φ T q j) (t, x))
      isCompact_Icc (Icc_mem_nhds (a := -2) (b := 2) (by linarith [ht.1]) (by linarith [ht.2])) hQ
      (fun s hs => continuous_iff_continuousAt.2 fun x =>
        (sl s x (smooth_Wf_and_Hf h hq qa (z := (s, x)) hs).1).cont (rc S).continuousAt)
      (fun w hw => ((IsSmoothAtVia.sum fun j => ((smooth_Wf_and_Hf h hq qa hw.1).2 j).D r2c.continuousAt _).cont
        r2c.continuousAt).continuousWithinAt)
      (fun s hs x => hasDerivAt_lefschetzHomotopySupertrace h hq qK qa hs x) fun s hs x hx => ⟨by simp [LefschetzHomotopySupertrace, K0 s x hx], Finset.sum_eq_zero fun j _ =>
        (RightTranslationFlow S (S.Y j)).D_zero (f := fun x => Hf Φ T q j (s, x))
          (Filter.mem_of_superset (hQ.isClosed.isOpen_compl.mem_nhds hx) (H0 j s))⟩
    have s := fun j x => sl t x ((smooth_Wf_and_Hf h hq qa (z := (t, x)) tI).2 j)
    refine this.congr_deriv ?_
    exact (integral_finset_sum _ fun j _ => D_int (s j) hQ (H0 j t) (RightTranslationFlow S (S.Y j))).trans
      (Finset.sum_eq_zero fun j _ => int_R S μ _ (s j) hQ (H0 j t))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt d (by simp)
  have e : ∀ x, LefschetzHomotopySupertrace Φ T q (0, x) = Φ x ∅ ∅ := fun x => by
    simp only [LefschetzHomotopySupertrace, SectionTranslatedKernel, zero_smul, T.N0, T.σ0, Lam_one, one_mul, inv_one]
    rw [← zero_smul ℝ (1 : Matrix ι ι ℝ), Lam_smul_one]
    simp [trace, diagonal_mul, zero_pow_eq, exteriorParityMatrix]
  simp only [e, h.one] at this
  simp only [intervalIntegral.integral_zero] at this
  linarith
end UnitaryBaseChange.EulerPoincareKernelHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.EulerPoincareKernelHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)

theorem eventually_no_nonzero_fixedPoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {L : E →L[ℝ] E}
    (hf : HasFDerivAt f L 0) (f0 : f 0 = 0) (hL : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, τ • L y = y → y = 0) :
    ∀ᶠ y in 𝓝 0, ∀ τ ∈ Icc (0 : ℝ) 1, τ • f y = y → y = 0 := by
  obtain ⟨c, c0, hc⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_sphere (0 : E) 1)).exists_forall_le'
    (f := fun z => ‖z.2 - z.1 • L z.2‖) (a := 0) (by fun_prop) fun z hz => norm_pos_iff.2 fun e => by
      have := hz.2
      rw [hL _ hz.1 _ (sub_eq_zero.1 e).symm] at this
      simp at this
  filter_upwards [hf.isLittleO.def (half_pos c0)] with y hy τ hτ e
  by_contra y0
  have n := norm_pos_iff.2 y0
  have h1 := hc (τ, ‖y‖⁻¹ • y) ⟨hτ, by simp [norm_smul, n.ne']⟩
  have h2 : ‖y‖⁻¹ • y - τ • L (‖y‖⁻¹ • y) = ‖y‖⁻¹ • τ • (f y - L y) := by
    rw [smul_sub τ, e, map_smul, smul_sub, smul_comm τ]
  simp only [h2, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg hτ.1] at h1
  simp only [f0, sub_zero] at hy
  rw [le_inv_mul_iff₀ n] at h1
  nlinarith [mul_le_of_le_one_left (norm_nonneg (f y - L y)) hτ.2, mul_pos n c0]
theorem th_p (x) : S.ϑ (p S x) = p S (S.θ x) := S.ϑ_act x
theorem contDiffAt_theta (x) : ContDiffAt ℝ (⊤ : ℕ∞) S.ϑ (p S x) := S.contDiffOn_theta.contDiffAt (S.U_open.mem_nhds (p_mem S x))
theorem th_d : HasFDerivAt S.ϑ (S.s • ContinuousLinearMap.id ℝ (ι → ℝ)) 0 := by
  have p1 : p S 1 = 0 := p_K S.K.one_mem
  have d := ((p1 ▸ contDiffAt_theta S 1).differentiableAt (by simp)).hasFDerivAt
  refine d.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have : ∀ i, fderiv ℝ S.ϑ 0 (Pi.single i 1) = S.s • Pi.single i 1 := fun i => by
    refine (d.comp_hasDerivAt_of_eq 0 (S.act_Y i) (by rw [LG.ex_zero]; exact p1.symm)).unique ?_
    refine hasDerivAt_congr_of_eq ((S.act_Y i).scomp_of_eq 0 ((hasDerivAt_id' 0).const_mul S.s) (by simp)) (fun t => ?_) (by simp)
    simp only [Function.comp, S.ϑ_act, S.θY]
  rw [clm_basis]; simp only [this, smul_comm _ S.s, ← Finset.smul_sum, ← pi_eq_sum_univ']; rfl
theorem Dm_comp_mul_theta (g x : G) : Dm S (fun x => p S (g * S.θ x)) x = S.s • Dm S (p S) (g * S.θ x) := by
  ext j l
  have := ((smooth_p S (g * S.θ x)).hd (RightTranslationFlow S (S.Y j))).scomp_of_eq 0 ((hasDerivAt_id' 0).const_mul S.s) (by simp)
  have e := (hasDerivAt_congr_of_eq this (g := fun t => p S (g * S.θ (x * S.ex (S.Y j) t)))
    (fun t => by simp [S.θY, mul_assoc]) rfl).deriv
  have : RightBasisDerivative S j (fun x => p S (g * S.θ x)) x = _ := e
  simp [Dm, this]
end EulerPoincareKernelHomotopy
open EulerPoincareKernelHomotopy
theorem eulerPoincare_lefschetz_one : EulerPoincareLefschetz := by
  intro G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ _ _ k hk
  obtain ⟨T⟩ := sec S
  have a0 := T.a0
  have ki := S.K.inv_mem hk.mem
  let u := LinearMap.toContinuousLinearMap (S.adp k⁻¹).mulVecLin
  let F : (ι → ℝ) → ι → ℝ := fun y => u (S.ϑ y)
  have Fp : ∀ x, F (p S x) = p S (k⁻¹ * S.θ x) := fun x => by rw [p_L ki, ← th_p]; rfl
  have p1 : p S 1 = 0 := p_K S.K.one_mem
  have F0 : F 0 = 0 := by rw [← p1, Fp, map_one, mul_one, p_K ki, p1]
  have dF : HasFDerivAt F _ 0 := u.hasFDerivAt.comp 0 (th_d S)
  have nf := eventually_no_nonzero_fixedPoint dF F0 fun τ hτ y e => by
    have s2 : S.s * S.s = 1 := by rcases S.hs with h | h <;> simp [h]
    have e' : (τ * S.s) • (S.adp k⁻¹ *ᵥ y) = y := by simpa [u, smul_smul] using e
    by_contra y0
    have := adp_mulVec_dotProduct_self ki y
    have h1 : y ⬝ᵥ y = τ * τ * (y ⬝ᵥ y) := by
      conv_lhs => rw [← e', smul_dotProduct, dotProduct_smul, this]
      simp only [smul_eq_mul]; linear_combination (τ * τ * (y ⬝ᵥ y)) * s2
    have h2 : τ = 1 := by
      have h3 : τ * τ = 1 := mul_right_cancel₀ (dotProduct_self_eq_zero.not.2 y0) (by rw [← h1, one_mul])
      nlinarith [hτ.1]
    refine y0 (eq_zero_of_mulVec_eq_zero hk.nd ?_)
    rw [h2, one_mul] at e'
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero]
    conv_rhs => rw [← e', mulVec_smul, mulVec_mulVec, adp_mul_adp_inv hk.mem, one_mulVec, smul_smul, s2, one_smul]
  have c1 : ∀ᶠ y in 𝓝 0, 4 * (F y ⬝ᵥ F y) < T.a :=
    ((contDiff_dotProduct_self.continuous.continuousAt.comp dF.continuousAt).const_mul 4).eventually_lt continuousAt_const (by simpa [F0])
  obtain ⟨b, b0, hb⟩ := ball_of (c1.and (nf.and (ball_nhds (y := (0 : ι → ℝ)) (a := T.a) (by simpa))))
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := bump (ι := ι) (half_lt_self b0)
  let q : G → ι → ℝ := fun x => χ (p S x) • F (p S x)
  have hq : ∀ x, IsSmoothAtVia S.r q x := fun x => ((smooth_p S x).comp χ1.contDiffAt).smul (((smooth_p S x).comp (contDiffAt_theta S x)).clm u)
  have qa : ∀ x, 4 * (q x ⬝ᵥ q x) < T.a := fun x => by
    by_cases e : p S x ⬝ᵥ p S x ≤ b
    · have := dot_smul (y := F (p S x)) (χ2 (p S x))
      linarith [(hb _ e).1]
    · simpa [q, χ4 _ (not_le.1 e).le]
  have qb : ∀ x, q x ⬝ᵥ q x < T.a := fun x => by
    have : 0 ≤ q x ⬝ᵥ q x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith [qa x]
  have hQ : IsCompact {x | p S x ⬝ᵥ p S x ≤ b} := S.proper _ (fun y hy => T.sub y (hb y hy).2.2.le) (ball_cpt b)
  have cp := contDiff_dotProduct_self.continuous.comp (p_cont S)
  have cl : IsClosed {x | b / 2 ≤ p S x ⬝ᵥ p S x} := isClosed_le continuous_const cp
  have θc := S.θ_cont
  have S1 := ((hk.prop _ hQ).inter_right cl).image (f := fun x => (S.θ x)⁻¹ * k * x) (by fun_prop)
  have S2 := (hQ.inter_right cl).image (f := fun x => (T.σ (q x))⁻¹ * x) (continuous_iff_continuousAt.2 fun x =>
    ((T.cont _ (qb x)).comp ((hq x).cont (rc S).continuousAt)).inv.mul continuousAt_id)
  refine ⟨_, ((isOpen_lt cp (continuous_const (y := b))).sdiff S1.isClosed).sdiff S2.isClosed,
    fun k' hk' => ⟨⟨by simpa [p_K hk'], ?_⟩, ?_⟩, fun Φ h z => ?_⟩
  · rintro ⟨x, ⟨-, h2⟩, rfl⟩
    simp only [mem_ofPred, p_K (hk.uniq x hk'), dotProduct_zero] at h2
    linarith
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    have := p_R hk' (T.σ (q x))
    rw [mul_inv_cancel_left, T.pσ _ (qb x)] at this
    simp only [mem_ofPred, (hb _ h1).2.1 _ (χ2 _) this.symm, dotProduct_zero] at h2
    linarith
  have zz : ∀ x ∉ {x | p S x ⬝ᵥ p S x ≤ b}, q x = 0 ∧ Φ x = 0 := fun x hx =>
    ⟨by simp [q, χ4 _ (not_le.1 hx).le], z x fun e => hx (mem_ofPred.2 (le_of_lt e.1.1))⟩
  rw [← hom h hq (fun k' hk' x => by simp only [q, p_R hk']) qa hQ zz]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : p S x ⬝ᵥ p S x < b / 2
  · have ev : ∀ᶠ y in 𝓝 x, q y = p S (k⁻¹ * S.θ y) := by
      filter_upwards [(isOpen_lt cp continuous_const).mem_nhds hx] with y hy
      simp only [q, χ3 _ (le_of_lt hy), one_smul, Fp]
    have e1 : Dm S q x = S.s • Dm S (p S) (k⁻¹ * S.θ x) := by
      rw [← Dm_comp_mul_theta]; simp only [Dm, Fl.D_congr _ ev]
    have e2 := ev.self_of_nhds
    obtain ⟨k', hk', h1, h2⟩ := T.exists_section_mul_compact_jacobian_eq (x := k⁻¹ * S.θ x) (by have := qb x; rwa [e2] at this)
    have e3 : (T.σ (p S (k⁻¹ * S.θ x)))⁻¹ * x = k' * ((S.θ x)⁻¹ * k * x) := by
      rw [← mul_inv_eq_iff_eq_mul] at h1
      rw [← h1]; simp [mul_assoc]
    simp only [Sym.sc, LefschetzHomotopySupertrace, SectionTranslatedKernel, one_smul, e1, e2, e3, h.eqL k' hk', ← mul_assoc (Lam _), ← Lam_mul, smul_mul_assoc,
      mul_assoc (exteriorParityMatrix ℝ)]
    rw [← mul_assoc (Dm S _ _), h2, ← adjointMatrix_mul₃ (S.K.inv_mem hk') hk', inv_mul_cancel, adjointMatrix_one₂]
  · have e1 : Φ ((S.θ x)⁻¹ * k * x) = 0 := z _ fun e => e.1.2 ⟨x, ⟨(le_of_lt e.1.1 : p S _ ⬝ᵥ p S _ ≤ b), not_lt.1 hx⟩, rfl⟩
    have e2 : Φ ((T.σ (q x))⁻¹ * x) = 0 := by
      by_cases e : p S x ⬝ᵥ p S x ≤ b
      · exact z _ fun e' => e'.2 ⟨x, ⟨e, not_lt.1 hx⟩, rfl⟩
      · simp [zz x e, T.σ0]
    simp [Sym.sc, LefschetzHomotopySupertrace, SectionTranslatedKernel, e1, e2]
end UnitaryBaseChange
end
end
