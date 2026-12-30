import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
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
theorem smooth_of_eulerPoincareKernel (h : EulerPoincareKernel S μ Φ) (x) : IsSmoothAtVia S.r Φ x := IsSmoothAtVia.mat fun P Q => by
  obtain ⟨F, h1, h2⟩ := h.sm P Q x
  exact ⟨F, h1.contDiffAt, h2⟩
theorem Phi_chain (h : EulerPoincareKernel S μ Φ) (x) : ∑ i, eps ℝ i * DL S i Φ x = ∑ i, RightBasisDerivative S i Φ x * eps ℝ i := by
  have := h.chain x
  have e1 := fun i => of_deriv ((smooth_of_eulerPoincareKernel h x).hd (LF S (S.Y i)))
  have e2 := fun i => of_deriv ((smooth_of_eulerPoincareKernel h x).hd (RightTranslationFlow S (S.Y i)))
  simp only [LF_gamma_eq_ex_mul, RF_gamma_eq_mul_ex] at e1 e2
  simpa only [e1, e2] using this
theorem Sec.cpt (T : Sec S) {b} (hb : b ≤ T.a) : IsCompact {x | p S x ⬝ᵥ p S x ≤ b} :=
  S.proper _ (fun y hy => T.sub y (le_trans hy hb)) (ball_cpt b)
theorem integrable_of_smooth_of_compact_support [IsFiniteMeasureOnCompacts μ] {f : G → ℝ} (h : ∀ x, IsSmoothAtVia S.r f x) {Q} (hQ : IsCompact Q)
    (z : ∀ x ∉ Q, f x = 0) : Integrable f μ :=
  (continuous_iff_continuousAt.2 fun x => (h x).cont (rc S).continuousAt).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hQ z)
theorem D_int [IsFiniteMeasureOnCompacts μ] {f : G → ℝ} (h : ∀ x, IsSmoothAtVia S.r f x) {Q} (hQ : IsCompact Q)
    (z : ∀ x ∉ Q, f x = 0) (φ : Fl (S.r : G → A)) : Integrable (φ.D f) μ :=
  integrable_of_smooth_of_compact_support (fun x => (h x).D (rc S).continuousAt φ) hQ fun _ hx =>
    φ.D_zero (Filter.mem_of_superset (hQ.isClosed.isOpen_compl.mem_nhds hx) z)
section
variable [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {T : Sec S} (h : EulerPoincareKernel S μ Φ) {Q : Set G} (hQ : IsCompact Q)
  (QV : Q ⊆ T.V) (z : ∀ x ∉ Q, Φ x = 0)
include h hQ QV z
theorem pairing_smooth_trace_mul {C : G → ExteriorAlgebraEndMatrix ι} (hC : ∀ x ∈ T.V, IsSmoothAtVia S.r C x) (x) : IsSmoothAtVia S.r (fun y => (Φ y * C y).trace) x := by
  by_cases hx : x ∈ Q
  · exact ((smooth_of_eulerPoincareKernel h x).mul (hC x (QV hx))).clm trL
  · exact (IsSmoothAtVia.const 0).congr (Filter.mem_of_superset (hQ.isClosed.isOpen_compl.mem_nhds hx) fun y hy => by
      simp [z y hy])
theorem pair_int {C : G → ExteriorAlgebraEndMatrix ι} (hC : ∀ x ∈ T.V, IsSmoothAtVia S.r C x) : Integrable (fun y => (Φ y * C y).trace) μ :=
  integrable_of_smooth_of_compact_support (pairing_smooth_trace_mul h hQ QV z hC) hQ fun x hx => by simp [z x hx]
theorem ibp {β : G → ExteriorAlgebraEndMatrix ι} (hC : ∀ x ∈ T.V, IsSmoothAtVia S.r β x) :
    ∫ x, (Φ x * dG S β x).trace ∂μ = ∫ x, (Φ x * dl S β x).trace ∂μ := by
  have s1 := fun i => pairing_smooth_trace_mul h hQ QV z (C := fun y => mL (eps ℝ i) (β y)) fun x hx => (hC x hx).clm _
  have s2 := fun i => pairing_smooth_trace_mul h hQ QV z (C := fun y => mR (eps ℝ i) (β y)) fun x hx => (hC x hx).clm _
  have z1 : ∀ C : G → ExteriorAlgebraEndMatrix ι, ∀ x ∉ Q, (Φ x * C x).trace = 0 := fun C x hx => by simp [z x hx]
  rw [← sub_eq_zero, ← integral_sub (pair_int h hQ QV z fun x hx => smoothAt_dG (hC x hx))
    (pair_int h hQ QV z fun x hx => smoothAt_dl (hC x hx))]
  have : ∀ x, (Φ x * dG S β x).trace - (Φ x * dl S β x).trace =
      ∑ i, (RightBasisDerivative S i (fun y => (Φ y * mL (eps ℝ i) (β y)).trace) x - DL S i (fun y => (Φ y * mR (eps ℝ i) (β y)).trace) x) := by
    intro x
    by_cases hx : x ∈ Q
    · have s := hC x (QV hx)
      simp only [D_tr _ (smooth_of_eulerPoincareKernel h x) (s.clm _), D_clm _ s]
      simp only [leftMulOperator_apply, rightMulOperator_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, dG, dl, Finset.mul_sum, trace_sum]
      have := congrArg (fun M => (M * β x).trace) (Phi_chain h x)
      simp only [Finset.sum_mul, trace_sum, mul_assoc] at this
      rw [← this]
      simp only [trace_mul_comm (eps ℝ _) (_ * β x), mul_assoc]; abel
    · have e := fun C => Filter.mem_of_superset (hQ.isClosed.isOpen_compl.mem_nhds hx) (z1 C)
      simp only [Fl.D_zero _ (e _), z x hx]; simp
  simp only [this]
  refine (integral_finset_sum _ fun i _ => (D_int (s1 i) hQ (z1 _) _).sub (D_int (s2 i) hQ (z1 _) _)).trans
    (Finset.sum_eq_zero fun i _ => ?_)
  simp only [Pi.sub_apply]
  rw [integral_sub (D_int (s1 i) hQ (z1 _) _) (D_int (s2 i) hQ (z1 _) _), int_R S μ _ (s1 i) hQ (z1 _),
    int_L S μ _ (s2 i) hQ (z1 _), sub_zero]
theorem id_real (n : ℕ) : ∀ C, T.E C → (∀ x ∈ T.V, dG S C x = 0) → (∀ x ∈ T.V, dl S C x = 0) →
    (∀ x ∈ T.V, RowsVanishFromDegree n (C x)) → ∫ x, (Φ x * C x).trace ∂μ = (C 1).trace := by
  have cg : ∀ C C' : G → ExteriorAlgebraEndMatrix ι, (∀ x ∈ T.V, C x = C' x) → ∫ x, (Φ x * C x).trace ∂μ = ∫ x, (Φ x * C' x).trace ∂μ :=
    fun C C' e => integral_congr_ae (.of_forall fun x => by
      by_cases hx : x ∈ Q
      · simp only [e x (QV hx)]
      · simp [z x hx])
  induction n with
  | zero =>
    intro C _ _ _ r
    have : ∀ x ∈ T.V, C x = 0 := fun x hx => Matrix.ext fun P Q => r x hx P Q (Nat.zero_le _)
    rw [cg C (fun _ => 0) this, this 1 T.one]; simp
  | succ n ih =>
    intro C hC d1 d2 r
    obtain ⟨β, hβ, rβ, e⟩ := T.poincare_lemma_equivariant hC d1 r
    have h1 := ih (dl S β) hβ.dl (fun x hx => ?_) (fun x hx => dl_dl_eq_zero_of_mem hβ hx) fun x hx => Rw_dl hβ rβ hx
    · have h2 : (dG S β 1).trace = (dl S β 1).trace := by
        obtain ⟨L, hL⟩ := (hβ.sm 1 T.one).lin
        simp only [dG, dl, trace_sum, hL.D, trace_mul_comm (eps ℝ _)]; simp
      rw [← ibp h hQ QV z hβ.sm, ← h2, cg _ _ e, e 1 T.one] at h1
      simp only [mul_sub, trace_sub] at h1
      rw [integral_sub (pair_int h hQ QV z hC.sm) (pair_int h hQ QV z fun _ _ => IsSmoothAtVia.const _)] at h1
      have l0 : ∀ M : ExteriorAlgebraEndMatrix ι, (Lam (0 : Matrix ι ι ℝ) * M).trace = M ∅ ∅ := fun M => by
        rw [← zero_smul ℝ (1 : Matrix ι ι ℝ), Lam_smul_one]
        simp [trace, diagonal_mul, zero_pow_eq]
      have : ∀ x, (Φ x * (Lam 0 * C 1)).trace = Φ x ∅ ∅ * C 1 ∅ ∅ := fun x => by
        rw [trace_mul_comm, mul_assoc, l0, mul_apply, Finset.sum_eq_single ∅, mul_comm]
        · intro P _ hP; rw [h.deg x P ∅ (by simpa using hP), mul_zero]
        · simp
      simp only [this, integral_mul_const, h.one, l0] at h1
      linarith
    · rw [dG_dl_comm (hβ.sm x hx), dl_congr_of_eventually ((T.V_nhds hx).mono e), ← d2 x hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (· * eps ℝ i) (((hC.sm x hx).hd (LF S (S.Y i))).sub_const (Lam 0 * C 1)).deriv
end
theorem map_mulR (ℓ : ℂ →L[ℝ] ℝ) (M : Matrix (Finset ι) (Finset ι) ℂ) (N : ExteriorAlgebraEndMatrix ι) :
    (M * N.map Complex.ofReal).map ℓ = M.map ℓ * N := by
  ext P Q
  simp only [map_apply, mul_apply, map_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
theorem map_mulL (ℓ : ℂ →L[ℝ] ℝ) (M : Matrix (Finset ι) (Finset ι) ℂ) (N : ExteriorAlgebraEndMatrix ι) :
    (N.map Complex.ofReal * M).map ℓ = N * M.map ℓ := by
  ext P Q
  simp only [map_apply, mul_apply, map_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [← Complex.real_smul, map_smul, smul_eq_mul]
theorem map_sum' (ℓ : ℂ →L[ℝ] ℝ) (M : ι → Matrix (Finset ι) (Finset ι) ℂ) :
    (∑ i, M i).map ℓ = ∑ i, (M i).map ℓ := by ext P Q; simp [Matrix.sum_apply]
end EulerPoincareKernelHomotopy
open EulerPoincareKernelHomotopy
theorem eulerPoincare_homotopic_id : EulerPoincareHomotopicToIdentity := by
  intro G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ _ _
  obtain ⟨T⟩ := sec S
  have a0 := T.a0
  refine ⟨{x | p S x ⬝ᵥ p S x < T.a / 2}, isOpen_lt (contDiff_dotProduct_self.continuous.comp (p_cont S)) continuous_const,
    fun k hk => by simpa [p_K hk] using a0, fun Φ h z b sm eq d1 d2 => ?_⟩
  have hQ := T.cpt (b := T.a / 2) (by linarith)
  have z' : ∀ x ∉ {x | p S x ⬝ᵥ p S x ≤ T.a / 2}, Φ x = 0 := fun x hx => z x fun e => hx (mem_ofPred.2 (le_of_lt e))
  have sb : ∀ P Q x, IsSmoothAtVia S.r (fun y => b y P Q) x := fun P Q x => by
    obtain ⟨F, h1, h2⟩ := sm P Q x
    exact ⟨F, h1.contDiffAt, h2⟩
  have i : Integrable (fun x => ((Φ x).map Complex.ofReal * b x).trace) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hQ fun x hx => by simp [z' x hx])
    simp only [trace, diag, mul_apply, map_apply]
    exact continuous_finset_sum _ fun P _ => continuous_finset_sum _ fun Q _ =>
      (Complex.continuous_ofReal.comp (h.cont P Q)).mul
        (continuous_iff_continuousAt.2 fun x => (sb Q P x).cont (rc S).continuousAt)
  have key : ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ (∫ x, ((Φ x).map Complex.ofReal * b x).trace ∂μ) = ℓ (b 1).trace := fun ℓ => by
    have s : ∀ x, IsSmoothAtVia S.r (fun y => (b y).map ℓ) x := fun x => IsSmoothAtVia.mat fun P Q => (sb P Q x).clm ℓ
    have tr : ∀ M : Matrix (Finset ι) (Finset ι) ℂ, ℓ M.trace = (M.map ℓ).trace := fun M => by simp [trace]
    have D : ∀ (φ : Fl (S.r : G → A)) x, φ.D (fun y => (b y).map ℓ) x =
        (of fun P Q => deriv (fun t => b (φ.γ x t) P Q) 0).map ℓ := fun φ x => by
      ext P Q
      exact (D_clm _ (s x) (ent P Q)).symm.trans (D_clm φ (sb P Q x) ℓ)
    have ep : ∀ i : ι, eps ℂ i = (eps ℝ i).map Complex.ofReal := fun i => (eps_map Complex.ofRealHom i).symm
    rw [← ℓ.integral_comp_comm i]
    simp only [tr, map_mulL]
    refine id_real (T := T) h hQ (fun x hx => lt_of_le_of_lt (mem_ofPred.1 hx) (half_lt_self a0)) z' (Fintype.card ι + 1) _
      ⟨fun x _ => s x, fun x _ k hk => by rw [(eq k hk x).2, map_mulL], fun x _ k hk => by rw [(eq k hk x).1, map_mulR]⟩
      (fun x _ => ?_) (fun x _ => ?_) fun x _ P Q hP => absurd (P.card_le_univ.trans_lt hP) (lt_irrefl _)
    · have := congrArg (·.map ℓ) (d1 x)
      simp only [map_sum', ep, map_mulL] at this
      simpa [dG, D] using this
    · have := congrArg (·.map ℓ) (d2 x)
      simp only [map_sum', ep, map_mulR] at this
      simpa [dl, D] using this
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)
end UnitaryBaseChange
