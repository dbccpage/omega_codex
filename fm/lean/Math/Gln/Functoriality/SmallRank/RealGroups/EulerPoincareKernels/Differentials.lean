import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.KoszulComplex
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
section alg
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def pr (p : ℕ) : RealExteriorMatrix ι := diagonal fun P => if P.card = p then 1 else 0
theorem pr_succ_mul_eps (p : ℕ) (i : ι) : pr (p + 1) * eps ℝ i = eps ℝ i * pr p := by
  ext P Q
  by_cases h : eps ℝ i P Q = 0
  · simp [pr, h]
  · simp [pr, eps_deg i P Q h]
theorem pr_zero_mul_eps (i : ι) : pr 0 * eps ℝ i = 0 := by
  ext P Q
  by_cases h : eps ℝ i P Q = 0
  · simp [pr, h]
  · simp only [pr, diagonal_mul, eps_deg i P Q h]; simp
theorem pr_transpose (p : ℕ) : (pr p : RealExteriorMatrix ι)ᵀ = pr p := diagonal_transpose _
theorem pr_mul_comm_of_degree_preserving {m : RealExteriorMatrix ι} (h : ∀ P Q, P.card ≠ Q.card → m P Q = 0) (p) : pr p * m = m * pr p := by
  ext P Q
  by_cases e : P.card = Q.card
  · simp [pr, e]
  · simp [pr, h P Q e]
theorem pr_mul_Lam_comm (p) (a : Matrix ι ι ℝ) : pr p * Lam a = Lam a * pr p := pr_mul_comm_of_degree_preserving (Lam_deg a) p
theorem pr_mul_pr₃ (p q) : (pr p : RealExteriorMatrix ι) * pr q = if p = q then pr p else 0 := by
  ext P Q
  by_cases e : p = q
  · subst e; by_cases P = Q <;> simp_all [pr]
  · by_cases P = Q <;> simp_all [pr]; omega
theorem pr_card_add_one_eq_zero : (pr (Fintype.card ι + 1) : RealExteriorMatrix ι) = 0 := by
  ext P Q
  have := P.card_le_univ
  simp [pr, diagonal_apply]; omega
theorem pr_zero_mul_Lam (a : Matrix ι ι ℝ) : pr 0 * Lam a = pr 0 := by
  ext P Q
  by_cases h : P = ∅
  · subst h
    by_cases h : Q = ∅
    · subst h; simp [pr, Lam_empty]
    · rw [pr, diagonal_mul, Lam_deg a _ _ (by simpa [eq_comm] using h), diagonal_apply_ne _ (Ne.symm h), mul_zero]
  · simp [pr, h, diagonal_apply]
theorem kos_eps {ε : ℝ} (h : 0 < ε) (β : SmoothBoxSupported ι (RealExteriorMatrix ι) ε) (h0 : ∀ y, β.1 y * pr 0 = 0)
    (h1 : ∀ y, ∑ i, fderiv ℝ β.1 y (Pi.single i 1) * eps ℝ i = 0) :
    ∃ κ : SmoothBoxSupported ι (RealExteriorMatrix ι) ε, ∀ y, ∑ i, fderiv ℝ κ.1 y (Pi.single i 1) * eps ℝ i = β.1 y := by
  refine kos h (eps ℝ) (fun i => (eps ℝ i)ᵀ) (pr 0) eps_eps eps_sq eps_iota (fun i j hij => ?_) (fun i => ?_)
    (fun m a b => ?_) β h0 h1
  · have e1 := eq_neg_of_add_eq_zero_left (eps_eps (R := ℝ) i j)
    have e2 := eq_neg_of_add_eq_zero_left ((eps_iota (R := ℝ) i j).trans (if_neg hij))
    have e3 := eq_neg_of_add_eq_zero_right ((eps_iota (R := ℝ) j i).trans (if_neg hij.symm))
    have e4 := congrArg transpose e1
    rw [transpose_neg, transpose_mul, transpose_mul] at e4
    rw [mul_assoc, ← mul_assoc (eps ℝ i), e1, neg_mul, mul_assoc, e2, mul_neg, mul_neg, mul_neg, neg_neg, ← mul_assoc, e3,
      mul_assoc (eps ℝ j) (eps ℝ j)ᵀ, ← mul_assoc (eps ℝ j)ᵀ, e4]
    simp [mul_assoc]
  · have := congrArg transpose (pr_zero_mul_eps (ι := ι) i)
    rw [transpose_mul, pr_transpose] at this
    rw [eq_sub_of_add_eq' (eps_iota (R := ℝ) i i), sub_mul, mul_assoc, this]; simp
  · have : m * dLam 1 = 0 := by simp [dLam, one_apply, Finset.mul_sum, b]
    ext P Q
    have h1 := congrFun (congrFun this P) Q
    have h2 := congrFun (congrFun a P) Q
    simp [dLam_one, pr] at h1 h2
    rcases h1 with h1 | h1
    · exact h1
    · exact h2 h1
end alg
section calc'
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : LG G A} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {φ φ' : G → V}
theorem dL_continuousLinearMap_comp (h : IsLocallySmoothRestriction L φ) (T : V →L[ℝ] V') (Z x) : dL L Z (fun x => T (φ x)) x = T (dL L Z φ x) :=
  (T.hasFDerivAt.comp_hasDerivAt _ (h.hL Z x)).deriv
theorem dR_clm_comp (h : IsLocallySmoothRestriction L φ) (T : V →L[ℝ] V') (Z x) : rightLieDerivative₂ L Z (fun x => T (φ x)) x = T (rightLieDerivative₂ L Z φ x) :=
  (T.hasFDerivAt.comp_hasDerivAt _ (h.hR Z x)).deriv
theorem differential_linear (h : IsLocallySmoothRestriction L φ) (h' : IsLocallySmoothRestriction L φ') (Z x) : dL L Z (fun x => φ x + φ' x) x = dL L Z φ x + dL L Z φ' x :=
  ((h.hL Z x).fun_add (h'.hL Z x)).deriv
theorem rightDeriv_fun_add (h : IsLocallySmoothRestriction L φ) (h' : IsLocallySmoothRestriction L φ') (Z x) : rightLieDerivative₂ L Z (fun x => φ x + φ' x) x = rightLieDerivative₂ L Z φ x + rightLieDerivative₂ L Z φ' x :=
  ((h.hR Z x).fun_add (h'.hR Z x)).deriv
theorem dL_finset_sum₂ {I : Type} [Fintype I] {φ : I → G → V} (h : ∀ i, IsLocallySmoothRestriction L (φ i)) (Z x) :
    dL L Z (fun x => ∑ i, φ i x) x = ∑ i, dL L Z (φ i) x := (HasDerivAt.fun_sum fun i _ => (h i).hL Z x).deriv
theorem rightDeriv_fun_sum {I : Type} [Fintype I] {φ : I → G → V} (h : ∀ i, IsLocallySmoothRestriction L (φ i)) (Z x) :
    rightLieDerivative₂ L Z (fun x => ∑ i, φ i x) x = ∑ i, rightLieDerivative₂ L Z (φ i) x := (HasDerivAt.fun_sum fun i _ => (h i).hR Z x).deriv
theorem dL_eq_zero_of_eventually_eq_zero {x} (h : ∀ᶠ y in 𝓝 x, φ y = 0) (Z) : dL L Z φ x = 0 := by
  simpa [dL] using (cv (L := L) (F := fun _ => (0 : V)) contDiff_const h (by simp [L.ex_zero]) (cL Z x)).deriv
theorem dR_eq_zero_of_eventually_eq_zero {x} (h : ∀ᶠ y in 𝓝 x, φ y = 0) (Z) : rightLieDerivative₂ L Z φ x = 0 := by
  simpa [rightLieDerivative₂] using (cv (L := L) (F := fun _ => (0 : V)) contDiff_const h (by simp [L.ex_zero]) (cR Z x)).deriv
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f : G → R}
theorem IsLocallySmoothRestriction.cm (h : IsLocallySmoothRestriction L f) (c : R) : IsLocallySmoothRestriction L fun x => c * f x := (smooth_const_lieGroup c).mul h
theorem IsLocallySmoothRestriction.mc (h : IsLocallySmoothRestriction L f) (c : R) : IsLocallySmoothRestriction L fun x => f x * c := h.mul (smooth_const_lieGroup c)
theorem dL_const_mul (h : IsLocallySmoothRestriction L f) (c : R) (Z x) : dL L Z (fun x => c * f x) x = c * dL L Z f x := ((h.hL Z x).const_mul c).deriv
theorem dL_mul_const (h : IsLocallySmoothRestriction L f) (c : R) (Z x) : dL L Z (fun x => f x * c) x = dL L Z f x * c := ((h.hL Z x).mul_const c).deriv
theorem dR_const_mul (h : IsLocallySmoothRestriction L f) (c : R) (Z x) : rightLieDerivative₂ L Z (fun x => c * f x) x = c * rightLieDerivative₂ L Z f x := ((h.hR Z x).const_mul c).deriv
theorem dR_mul_const (h : IsLocallySmoothRestriction L f) (c : R) (Z x) : rightLieDerivative₂ L Z (fun x => f x * c) x = rightLieDerivative₂ L Z f x * c := ((h.hR Z x).mul_const c).deriv
end calc'
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
namespace Sym
def dl (Φ : G → RealExteriorMatrix ι) (x : G) : RealExteriorMatrix ι := ∑ i, eps ℝ i * dL S.toLG (S.Y i) Φ x
def dr (Φ : G → RealExteriorMatrix ι) (x : G) : RealExteriorMatrix ι := ∑ i, rightLieDerivative₂ S.toLG (S.Y i) Φ x * eps ℝ i
def IsLeftEquivariantForm (Φ : G → RealExteriorMatrix ι) : Prop := ∀ k ∈ S.K, ∀ x, Φ (k * x) = Lam (S.adp k) * Φ x
def IsRightEquivariantForm (Φ : G → RealExteriorMatrix ι) : Prop := ∀ k ∈ S.K, ∀ x, Φ (x * k) = Φ x * Lam (S.adp k)
def IsSupportedInBox (ε : ℝ) (Φ : G → RealExteriorMatrix ι) : Prop := ∀ x j, ε < |S.pt x j| → Φ x = 0
variable {S} {Φ Φ' : G → RealExteriorMatrix ι} {ε : ℝ}
theorem smooth_toLG_dl (h : IsLocallySmoothRestriction S.toLG Φ) : IsLocallySmoothRestriction S.toLG (S.dl Φ) := IsLocallySmoothRestriction.sum _ fun i => (h.dL _).cm _
theorem smooth_dr (h : IsLocallySmoothRestriction S.toLG Φ) : IsLocallySmoothRestriction S.toLG (S.dr Φ) := IsLocallySmoothRestriction.sum _ fun i => (h.smooth_rightLieDerivative _).mc _
theorem leftDifferential_add (h : IsLocallySmoothRestriction S.toLG Φ) (h' : IsLocallySmoothRestriction S.toLG Φ') (x) : S.dl (fun x => Φ x + Φ' x) x = S.dl Φ x + S.dl Φ' x := by
  simp [dl, differential_linear h h', mul_add, Finset.sum_add_distrib]
theorem auxOperator_add_eq (h : IsLocallySmoothRestriction S.toLG Φ) (h' : IsLocallySmoothRestriction S.toLG Φ') (x) : S.dr (fun x => Φ x + Φ' x) x = S.dr Φ x + S.dr Φ' x := by
  simp [dr, rightDeriv_fun_add h h', add_mul, Finset.sum_add_distrib]
theorem dl_dr_comm (h : IsLocallySmoothRestriction S.toLG Φ) (x) : S.dl (S.dr Φ) x = S.dr (S.dl Φ) x := by
  unfold dl dr
  simp only [dL_finset_sum₂ fun i => (h.smooth_rightLieDerivative (S.Y i)).mc (eps ℝ i), rightDeriv_fun_sum fun i => (h.dL (S.Y i)).cm (eps ℝ i),
    dL_mul_const (h.smooth_rightLieDerivative _), dR_const_mul (h.dL _), h.dL_dR_comm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem IsSupportedInBox.ev (h : S.IsSupportedInBox ε Φ) {x j} (e : ε < |S.pt x j|) : ∀ᶠ y in 𝓝 x, Φ y = 0 := by
  have := S.smooth_pt₂.cont
  filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun y => |S.pt y j|)).mem_nhds e]
    with z hz using h z j hz
theorem IsSupportedInBox.dl (h : S.IsSupportedInBox ε Φ) : S.IsSupportedInBox ε (S.dl Φ) := fun x j e => by simp [Sym.dl, dL_eq_zero_of_eventually_eq_zero (h.ev e)]
theorem IsRightEquivariantForm.dl (e : S.IsRightEquivariantForm Φ) (h : IsLocallySmoothRestriction S.toLG Φ) : S.IsRightEquivariantForm (S.dl Φ) := fun k hk x => by
  simp only [Sym.dl, dL_mul_right, e k hk, dL_mul_const h, Finset.sum_mul, mul_assoc]
theorem IsLeftEquivariantForm.dr (e : S.IsLeftEquivariantForm Φ) (h : IsLocallySmoothRestriction S.toLG Φ) : S.IsLeftEquivariantForm (S.dr Φ) := fun k hk x => by
  simp only [Sym.dr, dR_mul_left, e k hk, dR_const_mul h, Finset.mul_sum, mul_assoc]
theorem IsLeftEquivariantForm.dl (e : S.IsLeftEquivariantForm Φ) (h : IsLocallySmoothRestriction S.toLG Φ) : S.IsLeftEquivariantForm (S.dl Φ) := fun k hk x => by
  have q : ∀ i, (S.Y i).1 * S.r k = S.r k * ∑ j, S.adp k i j • (S.Y j).1 := fun i => by
    have := S.adjointNoncompactEq _ (inv_mem hk) i
    rw [S.adp_inv_eq_transpose hk] at this
    calc _ = S.r k * (S.r k⁻¹ * (S.Y i).1) * S.r k := by rw [← mul_assoc, S.rr', one_mul]
      _ = _ := by rw [this, mul_assoc, mul_assoc, S.rr, mul_one]; rfl
  simp only [Sym.dl, h.dL_mul_left_eq_sum k (q _), e k hk, dL_const_mul h, Finset.mul_sum, ← mul_assoc, Lam_eps, Finset.sum_mul]
  rw [Finset.sum_comm]; simp [mul_assoc]
theorem dl_dl_eq_zero (h : IsLocallySmoothRestriction S.toLG Φ) (e : S.IsLeftEquivariantForm Φ) (x) : S.dl (S.dl Φ) x = 0 := by
  have sE : IsLocallySmoothRestriction S.toLG fun x => S.N x⁻¹ := S.smooth_N.inv
  have eE : S.IsLeftEquivariantForm fun x => S.N x⁻¹ := fun k hk x => by
    simp only [_root_.mul_inv_rev]; rw [S.N_R (inv_mem hk), S.adp_inv_eq_transpose hk, transpose_transpose]
  have E1 : S.N 1⁻¹ = 1 := by simp [N, D_one, Lam_one]
  have key : ∀ Φ, IsLocallySmoothRestriction S.toLG Φ → S.IsLeftEquivariantForm Φ → ∀ x, (2 : ℝ) • S.dl (S.dl Φ) x = -(∑ i, ∑ j, eps ℝ i * eps ℝ j *
      ∑ a, S.c a i j • dL S.toLG (S.X a) (fun x => S.N x⁻¹) 1) * Φ x := fun Φ h e x => by
    have q : ∀ a, dL S.toLG (S.X a) Φ x = dL S.toLG (S.X a) (fun x => S.N x⁻¹) 1 * Φ x := fun a => by
      have := ((sE.hL (S.X a) 1).mul_const (Φ x)).deriv
      have u : ∀ t, S.N (S.ex (S.X a) t * 1)⁻¹ = Lam (S.adp (S.ex (S.X a) t)) := fun t =>
        (eE _ (S.exK a t) 1).trans (by simp only [E1, mul_one])
      simp only [u] at this
      rw [← this]; simp only [dL, e _ (S.exK a _)]
    have b := fun i j => h.dL_commutator₂ (S.brYY i j) x
    simp only [q, ← smul_mul_assoc, ← Finset.sum_mul] at b
    have r : S.dl (S.dl Φ) x = ∑ i, ∑ j, eps ℝ i * eps ℝ j * dL S.toLG (S.Y i) (dL S.toLG (S.Y j) Φ) x := by
      unfold dl
      simp only [dL_finset_sum₂ fun i => (h.dL (S.Y i)).cm (eps ℝ i), dL_const_mul (h.dL _), Finset.mul_sum, mul_assoc]
    rw [two_smul, r]; nth_rewrite 2 [Finset.sum_comm]
    simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc _ _ (Φ x), ← mul_neg, ← b, eq_neg_of_add_eq_zero_right (eps_eps (R := ℝ) i j), mul_sub, neg_mul, sub_eq_add_neg]
  have z : S.dl (fun x => S.N x⁻¹) = fun _ => 0 := funext fun x => by simp [dl, dL_comp_inv, S.sum_eps_N]
  have k1 := key _ sE eE 1
  rw [z, E1, mul_one] at k1
  have := key Φ h e x
  rw [← k1] at this
  simpa [dl, dL] using this
theorem solve (h0 : 0 < ε) (hU : ∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ S.U) (h : IsLocallySmoothRestriction S.toLG Φ) (e : S.IsRightEquivariantForm Φ) (s : S.IsSupportedInBox ε Φ)
    (p : ∀ x, Φ x * pr 0 = 0) (d : ∀ x, S.dr Φ x = 0) :
    ∃ Θ, IsLocallySmoothRestriction S.toLG Θ ∧ S.IsRightEquivariantForm Θ ∧ S.IsSupportedInBox ε Θ ∧ ∀ x, S.dr Θ x = Φ x := by
  classical
  let Mi : G → RealExteriorMatrix ι := fun x => (S.D x).det⁻¹ • S.N x
  have m1 : ∀ x, Mi x * S.M x = 1 := fun x => by simp [Mi, M, N_mul_inverseExteriorFrameMatrix, smul_smul, S.D_det x]
  have m2 : ∀ x, S.M x * Mi x = 1 := fun x => mul_eq_one_comm.1 (m1 x)
  have sM : IsLocallySmoothRestriction S.toLG Mi := (S.smooth_det_D.comp_at fun x => by
    filter_upwards [isOpen_ne.mem_nhds (S.D_det x)] with v hv using contDiffAt_inv ℝ hv).smul S.smooth_N
  let β : (ι → ℝ) → RealExteriorMatrix ι := fun y => if h : y ∈ S.U then Φ (S.trans y h).choose * Mi (S.trans y h).choose else 0
  have b1 : ∀ x, β (S.pt x) = Φ x * Mi x := fun x => by
    have hk := S.pt_eq (x := x) (S.trans _ (S.pt_mem x)).choose_spec.symm
    simp only [β, dif_pos (S.pt_mem x)]
    generalize (S.trans _ (S.pt_mem x)).choose = x' at hk
    rw [← mul_inv_cancel_left x x', e _ hk]
    simp only [Mi, S.N_R hk, S.D_R hk, det_mul, S.det_adp_eq_one hk, mul_one, mul_smul_comm]
    rw [mul_assoc, ← mul_assoc (Lam _), ← Lam_mul, S.adjointP_orthogonal' hk, Lam_one, one_mul]
  have b2 : ∀ y j, ε < |y j| → β y = 0 := fun y j hj => by
    by_cases hy : y ∈ S.U
    · obtain ⟨x, rfl⟩ := S.trans y hy
      exact (b1 x).trans (by rw [s x j hj, zero_mul])
    · exact dif_neg hy
  have o : ∀ y, y ∉ S.U → ∃ j, ε < |y j| := fun y hy => by
    by_contra c; push Not at c; exact hy (hU y c)
  have b3 : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ S.U
    · obtain ⟨x, rfl⟩ := S.trans y hy
      exact S.descent (h.mul sM) b1 x
    · obtain ⟨j, hj⟩ := o y hy
      refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun y : ι → ℝ => |y j|)).mem_nhds hj]
        with z hz using b2 z j hz
  have b4 : Φ = fun x => β (S.pt x) * S.M x := funext fun x => by rw [b1, mul_assoc, m1, mul_one]
  have k1 : ∀ y, β y * pr 0 = 0 := fun y => by
    by_cases hy : y ∈ S.U
    · obtain ⟨x, rfl⟩ := S.trans y hy
      refine (congrArg (· * _) (b1 x)).trans ?_
      simp only [Mi, N, mul_assoc, smul_mul_assoc, ← pr_mul_Lam_comm, mul_smul_comm]
      rw [← mul_assoc, p]; simp
    · simp [β, hy]
  have k2 : ∀ y, ∑ i, fderiv ℝ β y (Pi.single i 1) * eps ℝ i = 0 := fun y => by
    by_cases hy : y ∈ S.U
    · obtain ⟨x, rfl⟩ := S.trans y hy
      have := d x
      rw [b4, dr, S.dict b3] at this
      have := congrArg (· * Mi x) this
      simp only [mul_assoc, m2, mul_one, zero_mul] at this
      exact this
    · obtain ⟨j, hj⟩ := o y hy
      exact Finset.sum_eq_zero fun i _ => by
        rw [show fderiv ℝ β y (Pi.single i 1) = 0 from (pd i (⟨β, b3, b2⟩ : SmoothBoxSupported ι (RealExteriorMatrix ι) ε)).2.2 y j hj, zero_mul]
  obtain ⟨κ, hκ⟩ := kos_eps h0 ⟨β, b3, b2⟩ k1 k2
  · refine ⟨fun x => κ.1 (S.pt x) * S.M x, (S.smooth_pt₂.comp κ.2.1).mul S.smooth_M, fun k hk x => ?_, fun x j hj => ?_, fun x => ?_⟩
    · simp only [S.pt_R hk, S.M_R hk, mul_assoc]
    · simp only [κ.2.2 _ j hj, zero_mul]
    · rw [dr, S.dict κ.2.1, hκ, b4]
end Sym
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open scoped Pointwise
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
  (μ : Measure G) {Φ Φ' : G → RealExteriorMatrix ι}
variable {S μ}
theorem of_deriv_left_translate_eq_dL (h : IsLocallySmoothRestriction S.toLG Φ) (Z x) : (of fun P Q => deriv (fun t => Φ (S.ex Z t * x) P Q) 0) = dL S.toLG Z Φ x := by
  ext P Q; exact (hasDerivAt_ent (h.hL Z x) P Q).deriv
theorem of_deriv_right_translate_eq_dR (h : IsLocallySmoothRestriction S.toLG Φ) (Z x) : (of fun P Q => deriv (fun t => Φ (x * S.ex Z t) P Q) 0) = rightLieDerivative₂ S.toLG Z Φ x := by
  ext P Q; exact (hasDerivAt_ent (h.hR Z x) P Q).deriv
theorem EulerPoincareKernel.eulerPoincareKernel_smooth (h : EulerPoincareKernel S μ Φ) : IsLocallySmoothRestriction S.toLG Φ := IsLocallySmoothRestriction.mat h.sm
theorem EulerPoincareKernel.cs' (h : EulerPoincareKernel S μ Φ) : HasCompactSupport Φ :=
  HasCompactSupport.intro (isCompact_iUnion fun p : Finset ι × Finset ι => (h.cs p.1 p.2).isCompact) fun x hx => by
    ext P Q; exact image_eq_zero_of_notMem_tsupport (f := fun x => Φ x P Q) fun e => hx (mem_iUnion.2 ⟨(P, Q), e⟩)
theorem EulerPoincareKernel.ch (h : EulerPoincareKernel S μ Φ) (x) : S.dl Φ x = S.dr Φ x := by
  simpa only [of_deriv_left_translate_eq_dL h.eulerPoincareKernel_smooth, of_deriv_right_translate_eq_dR h.eulerPoincareKernel_smooth, Sym.dl, Sym.dr] using h.chain x
theorem EulerPoincareKernel.mk' (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG Φ) (c : HasCompactSupport Φ) (d : ∀ x P Q, P.card ≠ Q.card → Φ x P Q = 0) (l : S.IsLeftEquivariantForm Φ)
    (r : S.IsRightEquivariantForm Φ) (ch : ∀ x, S.dl Φ x = S.dr Φ x) (o : ∫ x, Φ x ∅ ∅ ∂μ = 1) : EulerPoincareKernel S μ Φ :=
  ⟨fun P Q => (h.ent P Q).cont, fun P Q => c.comp_left (g := fun m : RealExteriorMatrix ι => m P Q) rfl, fun P Q => h.ent P Q, d, l, r,
    fun x => by simpa only [of_deriv_left_translate_eq_dL h, of_deriv_right_translate_eq_dR h, Sym.dl, Sym.dr] using ch x, o⟩
theorem c_int {Z V : Type} [NormedAddCommGroup V] [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
    {ν : Measure Z} [IsFiniteMeasureOnCompacts ν] {f : Z → V} (h : Continuous f) (c : HasCompactSupport f) :
    Integrable f ν := h.integrable_of_hasCompactSupport c
abbrev IsIntegrableFunction {Z V : Type} [NormedAddCommGroup V] [MeasurableSpace Z] (f : Z → V) (ν : Measure Z) : Prop := Integrable f ν
theorem cs_L {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : LG G A} {φ : G → V} (c : HasCompactSupport φ) (Z) :
    HasCompactSupport (dL L Z φ) :=
  HasCompactSupport.intro c.isCompact fun x hx => dL_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hx) Z
theorem cs_R {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : LG G A} {φ : G → V} (c : HasCompactSupport φ) (Z) :
    HasCompactSupport (rightLieDerivative₂ L Z φ) :=
  HasCompactSupport.intro c.isCompact fun x hx => dR_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hx) Z
section
variable {R Z : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [MeasurableSpace Z] {ν : Measure Z} {f : Z → R}
theorem int_cm (h : Integrable f ν) (c : R) : ∫ z, c * f z ∂ν = c * ∫ z, f z ∂ν :=
  (ContinuousLinearMap.mul ℝ R c).integral_comp_comm h
theorem int_mc (h : Integrable f ν) (c : R) : ∫ z, f z * c ∂ν = (∫ z, f z ∂ν) * c :=
  ((ContinuousLinearMap.mul ℝ R).flip c).integral_comp_comm h
end
theorem conv [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (h : EulerPoincareKernel S μ Φ) (h' : EulerPoincareKernel S μ Φ') :
    EulerPoincareKernel S μ fun x => of fun P Q => ∫ y, (Φ (x * y) * Φ' y⁻¹) P Q ∂μ := by
  have s := h.eulerPoincareKernel_smooth; have s' := h'.eulerPoincareKernel_smooth
  have cl : ∀ {f : G → RealExteriorMatrix ι}, HasCompactSupport f → ∀ x, HasCompactSupport fun y => f (x * y) := fun c x =>
    c.comp_homeomorph (Homeomorph.mulLeft x)
  have I : ∀ {f f' : G → RealExteriorMatrix ι}, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG f → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG f' → HasCompactSupport f → ∀ x,
      IsIntegrableFunction (fun y => f (x * y) * f' y⁻¹) μ := fun a b c x =>
    c_int ((a.shL x).mul b.inv).cont (cl c x).mul_right
  have I0 := I s s' h.cs'
  have e0 : (fun x => of fun P Q => ∫ y, (Φ (x * y) * Φ' y⁻¹) P Q ∂μ) = fun x => ∫ y, Φ (x * y) * Φ' y⁻¹ ∂μ := by
    ext x P Q; exact (ent P Q).integral_comp_comm (I0 x)
  have en : ∀ x P Q, (∫ y, Φ (x * y) * Φ' y⁻¹ ∂μ) P Q = ∫ y, (Φ (x * y) * Φ' y⁻¹) P Q ∂μ := fun x P Q =>
    (congrFun (congrFun (congrFun e0 x) P) Q).symm
  let m := ContinuousLinearMap.mul ℝ (RealExteriorMatrix ι)
  have ci : HasCompactSupport fun y => Φ' y⁻¹ := h'.cs'.comp_homeomorph (Homeomorph.inv G)
  have B1 : ∀ c, Continuous fun y => m.flip (c * Φ' y⁻¹) := fun c => m.flip.continuous.comp (s'.inv.cm c).cont
  have B1' : ∀ c, HasCompactSupport fun y => m.flip (c * Φ' y⁻¹) := fun c =>
    ci.comp_left (g := fun v => m.flip (c * v)) (by simp)
  have B2 : ∀ c x, Continuous fun y => m (Φ (x * y) * c) := fun c x => m.continuous.comp ((s.shL x).mc c).cont
  have B2' : ∀ c x, HasCompactSupport fun y => m (Φ (x * y) * c) := fun c x =>
    (cl h.cs' x).comp_left (g := fun v => m (v * c)) (by simp)
  have sh : ∀ x g, ∫ y, Φ (x * g * y) * Φ' y⁻¹ ∂μ = ∫ y, Φ (x * y) * Φ' (y⁻¹ * g) ∂μ := fun x g => by
    rw [← integral_mul_left_eq_self (fun y => Φ (x * y) * Φ' (y⁻¹ * g)) g]; simp [mul_assoc]
  have dl : ∀ Z x, dL S.toLG Z (fun x => ∫ y, Φ (x * y) * Φ' y⁻¹ ∂μ) x = ∫ y, dL S.toLG Z Φ (x * y) * Φ' y⁻¹ ∂μ :=
    fun Z x => by simpa [m, dL_mul_right] using s.par_L μ (B1 1) (B1' 1) (continuous_const (y := 1)) continuous_id Z x
  have dr : ∀ Z x, rightLieDerivative₂ S.toLG Z (fun x => ∫ y, Φ (x * y) * Φ' y⁻¹ ∂μ) x = ∫ y, Φ (x * y) * rightLieDerivative₂ S.toLG Z Φ' y⁻¹ ∂μ :=
    fun Z x => by
    have := s'.par_R μ (B2 1 x) (B2' 1 x) continuous_inv (continuous_const (y := 1)) Z 1
    simpa [m, rightLieDerivative₂, sh] using this
  have bp : ∀ Z c x, ∫ y, rightLieDerivative₂ S.toLG Z Φ (x * y) * (c * Φ' y⁻¹) ∂μ = ∫ y, Φ (x * y) * (c * dL S.toLG Z Φ' y⁻¹) ∂μ :=
    fun Z c x => by
    have a := s.par_R μ (B1 c) (B1' c) (continuous_const_mul x) (continuous_const (y := 1)) Z 1
    have b := s'.par_R μ (B2 c x) (B2' c x) (continuous_const (y := 1)) continuous_inv Z 1
    have e : ∀ w, ∫ y, m.flip (c * Φ' y⁻¹) (Φ (x * y * w * 1)) ∂μ = ∫ y, m (Φ (x * y) * c) (Φ' (1 * w * y⁻¹)) ∂μ :=
      fun w => by rw [← integral_mul_right_eq_self (fun y => m (Φ (x * y) * c) (Φ' (1 * w * y⁻¹))) w]; simp [m, mul_assoc]
    simp only [e] at a
    simpa [m, rightLieDerivative₂, dL, mul_assoc] using a.symm.trans b
  rw [e0]
  refine EulerPoincareKernel.mk' ?_ ?_ (fun x P Q hPQ => ?_) (fun k hk x => ?_) (fun k hk x => ?_) (fun x => ?_) ?_
  · simpa [m] using s.par μ (B1 1) (B1' 1) (continuous_const (y := 1)) continuous_id
  · refine HasCompactSupport.intro (h.cs'.isCompact.mul h'.cs'.isCompact) fun x hx => ?_
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    by_contra c
    exact hx ⟨x * y, subset_tsupport _ (left_ne_zero_of_mul c), y⁻¹, subset_tsupport _ (right_ne_zero_of_mul c), by simp⟩
  · rw [en]
    refine integral_eq_zero_of_ae (.of_forall fun y => Finset.sum_eq_zero fun T _ => ?_)
    beta_reduce
    by_cases e : P.card = T.card
    · rw [h'.deg _ T Q (e ▸ hPQ), mul_zero]
    · rw [h.deg _ P T e, zero_mul]
  · simp only [mul_assoc k, h.eqL k hk, mul_assoc (Lam _)]; exact int_cm (I0 x) _
  · simp only [sh, h'.eqR k hk, ← mul_assoc]; exact int_mc (I0 x) _
  · have i1 := fun i => I (s.dL (S.Y i)) s' (cs_L h.cs' _) x
    have i2 := fun i => I (s.smooth_rightLieDerivative (S.Y i)) (s'.cm (eps ℝ i)) (cs_R h.cs' _) x
    have i3 := fun i => I s ((s'.dL (S.Y i)).cm (eps ℝ i)) h.cs' x
    have i4 := fun i => I s (s'.smooth_rightLieDerivative (S.Y i)) h.cs' x
    have i5 := fun i => I s ((s'.smooth_rightLieDerivative (S.Y i)).mc (eps ℝ i)) h.cs' x
    have i6 := fun i => I ((s.dL (S.Y i)).cm (eps ℝ i)) s' (cs_L h.cs' _).mul_left x
    calc _ = ∑ i, ∫ y, eps ℝ i * dL S.toLG (S.Y i) Φ (x * y) * Φ' y⁻¹ ∂μ := by
          simp only [Sym.dl, dl, mul_assoc, int_cm (i1 _)]
      _ = ∑ i, ∫ y, rightLieDerivative₂ S.toLG (S.Y i) Φ (x * y) * (eps ℝ i * Φ' y⁻¹) ∂μ := by
          rw [← integral_finsetSum _ fun i _ => i6 i, ← integral_finsetSum _ fun i _ => i2 i]
          simp only [← mul_assoc, ← Finset.sum_mul]
          exact integral_congr_ae (.of_forall fun y => congrArg (· * _) (h.ch _))
      _ = ∑ i, ∫ y, Φ (x * y) * (rightLieDerivative₂ S.toLG (S.Y i) Φ' y⁻¹ * eps ℝ i) ∂μ := by
          simp only [bp]
          rw [← integral_finsetSum _ fun i _ => i3 i, ← integral_finsetSum _ fun i _ => i5 i]
          simp only [← Finset.mul_sum]
          exact integral_congr_ae (.of_forall fun y => congrArg (_ * ·) (h'.ch _))
      _ = _ := by simp only [Sym.dr, dr, ← mul_assoc, int_mc (i4 _)]
  · have e : ∀ x, (∫ y, Φ (x * y) * Φ' y⁻¹ ∂μ) ∅ ∅ = ∫ y, Φ y ∅ ∅ * Φ' (y⁻¹ * x) ∅ ∅ ∂μ := fun x => by
      rw [en, ← integral_mul_left_eq_self (fun y => Φ y ∅ ∅ * Φ' (y⁻¹ * x) ∅ ∅) x]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single ∅ (fun T _ hT => by rw [h.deg _ ∅ T (by simpa [eq_comm] using hT), zero_mul]) (by simp)]
      simp
    simp only [e]
    have c1 := h.cont ∅ ∅; have c2 := h'.cont ∅ ∅
    rw [integral_integral_swap_of_hasCompactSupport (f := fun x y => Φ y ∅ ∅ * Φ' (y⁻¹ * x) ∅ ∅)
      ((c1.comp continuous_snd).mul (c2.comp (continuous_snd.inv.mul continuous_fst)))
      (HasCompactSupport.intro (((h.cs ∅ ∅).isCompact.mul (h'.cs ∅ ∅).isCompact).prod (h.cs ∅ ∅).isCompact) fun p hp => by
        by_contra c
        exact hp ⟨⟨p.2, subset_tsupport _ (left_ne_zero_of_mul c), p.2⁻¹ * p.1, subset_tsupport _ (right_ne_zero_of_mul c),
          by simp⟩, subset_tsupport _ (left_ne_zero_of_mul c)⟩)]
    simp only [integral_const_mul, integral_mul_left_eq_self (fun x => Φ' x ∅ ∅), h'.one, mul_one, h.one]
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
  (μ : Measure G) {Φ Φ' : G → RealExteriorMatrix ι} {ε : ℝ}
namespace Sym
variable {S}
theorem IsSupportedInBox.mono {ε'} (h : S.IsSupportedInBox ε Φ) (e : ε ≤ ε') : S.IsSupportedInBox ε' Φ := fun x j hj => h x j (e.trans_lt hj)
theorem abs_adp_le_one {k} (hk : k ∈ S.K) (j l) : |S.adp k j l| ≤ 1 := by
  have := congrFun (congrFun (S.adjointP_orthogonal k hk) l) l
  rw [Matrix.mul_apply, one_apply_eq] at this
  have h := Finset.single_le_sum (f := fun i => (S.adp k)ᵀ l i * S.adp k i l) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact abs_le_one_iff_mul_self_le_one.2 (h.trans this.le)
theorem avg (h : IsLocallySmoothRestriction S.toLG Φ) (r : S.IsRightEquivariantForm Φ) (s : S.IsSupportedInBox ε Φ) (l : S.IsLeftEquivariantForm (S.dr Φ)) :
    ∃ Θ, IsLocallySmoothRestriction S.toLG Θ ∧ S.IsLeftEquivariantForm Θ ∧ S.IsRightEquivariantForm Θ ∧ S.IsSupportedInBox (Fintype.card ι * ε) Θ ∧ ∀ x, S.dr Θ x = S.dr Φ x := by
  have : CompactSpace S.K := isCompact_iff_compactSpace.1 S.cpt
  let ν : Measure S.K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  let m := ContinuousLinearMap.mul ℝ (RealExteriorMatrix ι)
  have c : Continuous fun k : S.K => Lam (S.adp k) := (S.smooth_N.inv.cont.comp continuous_subtype_val).congr fun k => by
    have := S.N_R (inv_mem k.2) 1
    simpa [S.adp_inv_eq_transpose k.2, N, D_one, Lam_one] using this
  have B := m.continuous.comp c
  have B' : HasCompactSupport (m ∘ fun k : S.K => Lam (S.adp k)) := HasCompactSupport.of_compactSpace _
  have g : Continuous fun k : S.K => (k : G)⁻¹ := by fun_prop
  have I : ∀ {f : G → RealExteriorMatrix ι}, IsLocallySmoothRestriction S.toLG f → ∀ x, IsIntegrableFunction (fun k : S.K => Lam (S.adp k) * f ((k : G)⁻¹ * x)) ν := fun a x =>
    c_int (c.mul (a.cont.comp (g.mul continuous_const))) (HasCompactSupport.of_compactSpace _)
  refine ⟨fun x => ∫ k : S.K, Lam (S.adp k) * Φ ((k : G)⁻¹ * x) ∂ν, ?_, fun k hk x => ?_, fun k hk x => ?_,
    fun x j hj => ?_, fun x => ?_⟩
  · simpa [m] using h.par ν B B' g (continuous_const (y := 1))
  · beta_reduce
    rw [← int_cm (I h x), ← integral_mul_left_eq_self _ (⟨k, hk⟩ : S.K)]
    refine integral_congr_ae (.of_forall fun k' => ?_)
    simp [S.adjointMatrix_mul₃ hk k'.2, Lam_mul, mul_assoc]
  · simp only [← mul_assoc, r k hk]; exact int_mc (I h x) _
  · refine integral_eq_zero_of_ae (.of_forall fun k => ?_)
    by_cases e : ∃ j, ε < |S.pt ((k : G)⁻¹ * x) j|
    · obtain ⟨j, e⟩ := e
      simp [s _ j e]
    · push Not at e
      have := S.pt_L k.2 ((k : G)⁻¹ * x)
      rw [mul_inv_cancel_left] at this
      rw [this] at hj
      refine absurd hj (not_lt.2 ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      refine (Finset.sum_le_card_nsmul _ _ ε fun i _ => ?_).trans (by simp)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_adp_le_one k.2 _ _)).trans (e i)
  · have d : ∀ Z, rightLieDerivative₂ S.toLG Z (fun x => ∫ k : S.K, Lam (S.adp k) * Φ ((k : G)⁻¹ * x) ∂ν) x =
        ∫ k : S.K, Lam (S.adp k) * rightLieDerivative₂ S.toLG Z Φ ((k : G)⁻¹ * x) ∂ν := fun Z => by
      simpa [m, dR_mul_left] using h.par_R ν B B' g (continuous_const (y := 1)) Z x
    simp only [dr, d, ← int_mc (I (h.smooth_rightLieDerivative _) x), mul_assoc]
    rw [← integral_finsetSum _ fun i _ => I ((h.smooth_rightLieDerivative (S.Y i)).mc (eps ℝ i)) x]
    have : ∀ k : S.K, ∑ i, Lam (S.adp k) * (rightLieDerivative₂ S.toLG (S.Y i) Φ ((k : G)⁻¹ * x) * eps ℝ i) = S.dr Φ x := fun k => by
      rw [← Finset.mul_sum]; exact (l k k.2 _).symm.trans (by rw [mul_inv_cancel_left])
    simp [this, dr]
theorem ex_p : ∃ p : ι → G → ι → ℝ, (∀ i, IsLocallySmoothRestriction S.toLG (p i)) ∧ (∀ i, ∀ k ∈ S.K, ∀ x, p i (x * k) = (S.adp k)ᵀ *ᵥ p i x) ∧
    (∀ i x, ∑ j, rightLieDerivative₂ S.toLG (S.Y j) (fun x => p i x j) x = 0) ∧ ∀ φ : G → ℝ, IsLocallySmoothRestriction S.toLG φ → (∀ k ∈ S.K, ∀ x, φ (x * k) = φ x) →
      ∀ i x, dL S.toLG (S.Y i) φ x = ∑ j, p i x j * rightLieDerivative₂ S.toLG (S.Y j) φ x := by
  obtain ⟨T, -, -, hT⟩ := S.smooth_pt₂.exT 1
  have tY : ∀ j, T (S.Y j).1 = Pi.single j 1 := fun j => by
    ext i
    have := congrFun (congrFun S.D_one i) j
    simpa [D, hT, one_apply, Pi.single_apply] using this
  have tX : ∀ a, T (S.X a).1 = 0 := fun a => by simpa [hT] using S.dR_X_eq_zero_of_right_invariant (fun k h x => S.pt_R h x) a 1
  have dec : ∀ i x, ∃ z : κ → ℝ, S.r x⁻¹ * (S.Y i).1 * S.r x =
      ∑ j, T (S.r x⁻¹ * (S.Y i).1 * S.r x) j • (S.Y j).1 + ∑ a, z a • (S.X a).1 := fun i x => by
    obtain ⟨y, z, e⟩ := S.span _ (S.ad x _ (S.Y i).2)
    refine ⟨z, ?_⟩
    have : T (S.r x⁻¹ * (S.Y i).1 * S.r x) = y := by rw [e]; ext j; simp [tY, tX, Pi.single_apply]
    rw [this]; exact e
  have q : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : G → V), IsLocallySmoothRestriction S.toLG φ →
      (∀ k ∈ S.K, ∀ x, φ (x * k) = φ x) → ∀ i x, dL S.toLG (S.Y i) φ x =
      ∑ j, T (S.r x⁻¹ * (S.Y i).1 * S.r x) j • rightLieDerivative₂ S.toLG (S.Y j) φ x := fun φ h e i x => by
    obtain ⟨T', -, l, r⟩ := h.exT x
    obtain ⟨z, hz⟩ := dec i x
    have := fun a => S.dR_X_eq_zero_of_right_invariant e a x
    simp only [r] at this
    rw [l, ← one_mul (_ * _), ← S.rr' x, mul_assoc, ← mul_assoc (S.r x⁻¹), hz]
    simp [mul_add, Finset.mul_sum, this, r, tY, tX, Pi.single_apply]
  refine ⟨fun i x => T (S.r x⁻¹ * (S.Y i).1 * S.r x), fun i => (((smooth_r₂.inv).mc _).mul smooth_r₂).comp T.contDiff,
    fun i k hk x => ?_, fun i x => ?_, fun φ h e i x => q φ h e i x⟩
  · have a : ∀ x, dL S.toLG (S.Y i) S.pt x = S.D x *ᵥ T (S.r x⁻¹ * (S.Y i).1 * S.r x) := fun x => by
      rw [q _ S.smooth_pt₂ fun k h x => S.pt_R h x]; ext l; simp [D, mulVec, dotProduct, mul_comm]
    have b := a (x * k)
    rw [dL_mul_right, funext (S.pt_R hk), a, S.D_R hk, ← mulVec_mulVec] at b
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (Ne.isUnit (S.D_det x))) b
    beta_reduce
    rw [this, mulVec_mulVec, S.adjointP_orthogonal k hk, one_mulVec]
  · refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨z, hz⟩ := dec i x
    have d := (((S.ex_d (-S.Y j) 0).mul_const (S.r x⁻¹ * (S.Y i).1 * S.r x)).mul (S.ex_d (S.Y j) 0))
    have d2 := (hasDerivAt_pi.1 (T.hasFDerivAt.comp_hasDerivAt _ d) j).deriv
    refine Eq.trans (by simp [rightLieDerivative₂, LG.ex_neg, mul_assoc]) (d2.trans ?_)
    simp only [LG.ex_zero, map_one, one_mul, mul_one, Submodule.coe_neg, neg_mul]
    rw [neg_add_eq_sub, hz]
    have c0 : ∀ a, S.c a j j = 0 := fun a => by
      have := congrFun (congrFun (S.c_anti a) j) j
      simp at this; linarith
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, add_sub_add_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, S.brXY, S.brYY]
    simp [tX, tY, c0, Pi.single_apply]
theorem IsSupportedInBox.cs {V : Type} [Zero V] {φ : G → V} (hU : ∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ S.U) (h0 : 0 < ε)
    (h : ∀ x j, ε < |S.pt x j| → φ x = 0) : HasCompactSupport φ :=
  HasCompactSupport.intro (S.proper (Metric.closedBall 0 ε) (fun y hy => hU y fun j =>
    (norm_le_pi_norm y j).trans (by simpa using hy)) (isCompact_closedBall _ _)) fun x hx => by
    by_contra c
    exact hx (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg h0.le).2 fun j => not_lt.1 fun e => c (h x j e)))
theorem ex_bump [μ.IsHaarMeasure] (h0 : 0 < ε) (hU : ∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ S.U) :
    ∃ φ : G → ℝ, IsLocallySmoothRestriction S.toLG φ ∧ (∀ k ∈ S.K, ∀ x, φ (k * x) = φ x) ∧ (∀ k ∈ S.K, ∀ x, φ (x * k) = φ x) ∧
      (∀ x j, ε < |S.pt x j| → φ x = 0) ∧ ∫ x, φ x ∂μ = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε ^ 2 / 2, ε ^ 2, by positivity, by nlinarith [sq_pos_of_pos h0]⟩
  have s : IsLocallySmoothRestriction S.toLG fun x => b (S.pt x ⬝ᵥ S.pt x) :=
    S.smooth_pt₂.comp (f := fun y => b (y ⬝ᵥ y)) (b.contDiff.comp (by unfold dotProduct; fun_prop))
  have z : ∀ x j, ε < |S.pt x j| → b (S.pt x ⬝ᵥ S.pt x) = 0 := fun x j hj => b.zero_of_le_dist (by
    have := Finset.single_le_sum (f := fun i => S.pt x i * S.pt x i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [Real.dist_eq, sub_zero]
    refine le_trans ?_ (this.trans (le_abs_self _))
    show ε ^ 2 ≤ _
    nlinarith [abs_mul_abs_self (S.pt x j)])
  have p := s.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1) (IsSupportedInBox.cs hU h0 z) (fun x => b.nonneg)
    (by rw [pt_one, dotProduct_zero, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; simp)
  refine ⟨_, s.cm (∫ x, b (S.pt x ⬝ᵥ S.pt x) ∂μ)⁻¹, fun k hk x => ?_, fun k hk x => ?_, fun x j hj => ?_, ?_⟩
  · simp only [S.pt_L hk]
    rw [dotProduct_mulVec, vecMul_mulVec, S.adjointP_orthogonal k hk, vecMul_one]
  · simp only [S.pt_R hk]
  · simp [z x j hj]
  · rw [integral_const_mul, inv_mul_cancel₀ p.ne']
theorem base {φ : G → ℝ} (h : IsLocallySmoothRestriction S.toLG φ) (r : ∀ k ∈ S.K, ∀ x, φ (x * k) = φ x) (s : ∀ x j, ε < |S.pt x j| → φ x = 0) :
    ∃ Θ, IsLocallySmoothRestriction S.toLG Θ ∧ S.IsRightEquivariantForm Θ ∧ S.IsSupportedInBox ε Θ ∧ ∀ x, S.dr Θ x = S.dl (fun x => φ x • pr 0) x := by
  obtain ⟨p, p1, p2, p3, p4⟩ := S.ex_p
  have a := fun i j => h.mul ((p1 i).app j)
  have b := fun i j => (a i j).smul (smooth_const_lieGroup (eps ℝ i * pr 0 * (eps ℝ j)ᵀ))
  refine ⟨fun x => ∑ i, ∑ j, (φ x * p i x j) • (eps ℝ i * pr 0 * (eps ℝ j)ᵀ), IsLocallySmoothRestriction.sum _ fun i => IsLocallySmoothRestriction.sum _ (b i),
    fun k hk x => ?_, fun x j hj => by simp [s x j hj], fun x => ?_⟩
  · have e : ∀ j, pr 0 * (eps ℝ j)ᵀ * Lam (S.adp k) = ∑ l, S.adp k j l • (pr 0 * (eps ℝ l)ᵀ) := fun j => by
      have := congrArg transpose (Lam_eps (S.adp k)ᵀ j)
      rw [transpose_mul, transpose_mul, ← Lam_transpose, transpose_transpose] at this
      rw [mul_assoc, this, ← mul_assoc, pr_zero_mul_Lam]; simp [transpose_sum, Finset.mul_sum]
    simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc (eps ℝ _), e, r k hk, p2 _ k hk x, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc]
  · have e : ∀ j l : ι, pr 0 * (eps ℝ j)ᵀ * eps ℝ l = if l = j then pr 0 else 0 := fun j l => by
      rw [mul_assoc, eq_sub_of_add_eq' (eps_iota (R := ℝ) l j), mul_sub, ← mul_assoc, pr_zero_mul_eps]; simp
    have d : ∀ {f : G → ℝ}, IsLocallySmoothRestriction S.toLG f → ∀ Z (u : RealExteriorMatrix ι), rightLieDerivative₂ S.toLG Z (fun x => f x • u) x = rightLieDerivative₂ S.toLG Z f x • u :=
      fun hf Z u => ((hf.hR Z x).smul_const u).deriv
    have d' : ∀ Z (u : RealExteriorMatrix ι), dL S.toLG Z (fun x => φ x • u) x = dL S.toLG Z φ x • u :=
      fun Z u => ((h.hL Z x).smul_const u).deriv
    have t : ∀ Z, rightLieDerivative₂ S.toLG Z (fun x => ∑ i, ∑ j, (φ x * p i x j) • (eps ℝ i * pr 0 * (eps ℝ j)ᵀ)) x = ∑ i, ∑ j,
        (rightLieDerivative₂ S.toLG Z φ x * p i x j + φ x * rightLieDerivative₂ S.toLG Z (fun x => p i x j) x) • (eps ℝ i * pr 0 * (eps ℝ j)ᵀ) := fun Z =>
      (rightDeriv_fun_sum (fun i => IsLocallySmoothRestriction.sum _ (b i)) Z x).trans (Finset.sum_congr rfl fun i _ => (rightDeriv_fun_sum (b i) Z x).trans
        (Finset.sum_congr rfl fun j _ => by rw [d (a i j), rightDeriv_fun_mul h ((p1 i).app j)]))
    simp only [dr, t]
    simp only [dl, d', Finset.sum_mul, smul_mul_assoc, mul_assoc (eps ℝ _), e, p4 φ h r]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← Finset.sum_smul, Finset.sum_add_distrib, ← Finset.mul_sum, p3, mul_comm]
end Sym
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
  (μ : Measure G)
namespace Sym
def ZZ (n : ℕ) (ε : ℝ) : Prop := ∃ Φ Θ : G → RealExteriorMatrix ι, IsLocallySmoothRestriction S.toLG Φ ∧ S.IsLeftEquivariantForm Φ ∧ S.IsRightEquivariantForm Φ ∧ S.IsSupportedInBox ε Φ ∧
  (∀ x P Q, P.card ≠ Q.card → Φ x P Q = 0) ∧ ∫ x, Φ x ∅ ∅ ∂μ = 1 ∧ IsLocallySmoothRestriction S.toLG Θ ∧ S.IsRightEquivariantForm Θ ∧ S.IsSupportedInBox ε Θ ∧
  (∀ x, S.dl Φ x = S.dr Φ x + S.dr Θ x) ∧ (∀ x, pr (n + 1) * S.dr Θ x * pr n = S.dr Θ x) ∧ ∀ x, S.dl (S.dr Θ) x = 0
variable {S}
theorem dl_pr_mul_mul_pr {Φ : G → RealExteriorMatrix ι} (h : IsLocallySmoothRestriction S.toLG Φ) (p q x) :
    S.dl (fun x => pr p * Φ x * pr q) x = pr (p + 1) * S.dl Φ x * pr q := by
  simp only [dl, dL_mul_const (h.cm _), dL_const_mul h, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, pr_succ_mul_eps]
theorem dr_pr_mul_mul_pr_succ {Φ : G → RealExteriorMatrix ι} (h : IsLocallySmoothRestriction S.toLG Φ) (p q x) :
    S.dr (fun x => pr p * Φ x * pr (q + 1)) x = pr p * S.dr Φ x * pr q := by
  simp only [dr, dR_mul_const (h.cm _), dR_const_mul h]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, pr_succ_mul_eps]
theorem pr_mul_mul_pr_idem (p q) (m : RealExteriorMatrix ι) : pr p * (pr p * m * pr q) * pr q = pr p * m * pr q := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (pr q), pr_mul_pr₃, pr_mul_pr₃]; simp
theorem zigzagStage_of_box_subset [μ.IsHaarMeasure] (n : ℕ) : ∀ ε, 0 < ε → (∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ S.U) → S.ZZ μ n ε := by
  induction n with
  | zero =>
    intro ε h0 hU
    obtain ⟨φ, s, l, r, z, o⟩ := ex_bump μ h0 hU
    obtain ⟨Θ, a, b, c, d⟩ := base s r z
    have s' : IsLocallySmoothRestriction S.toLG fun x => φ x • (pr 0 : RealExteriorMatrix ι) := s.smul (smooth_const_lieGroup _)
    have l' : S.IsLeftEquivariantForm fun x => φ x • (pr 0 : RealExteriorMatrix ι) := fun k hk x => by simp [l k hk, ← pr_mul_Lam_comm, pr_zero_mul_Lam]
    have e : (fun x => φ x • (pr 0 : RealExteriorMatrix ι)) = fun x => pr 0 * (φ x • (pr 0 : RealExteriorMatrix ι)) * pr 0 := by simp [pr_mul_pr₃]
    refine ⟨_, Θ, s', l', fun k hk x => by simp [r k hk, pr_zero_mul_Lam], fun x j hj => by simp [z x j hj], fun x P Q h => ?_,
      by simpa [pr] using o, a, b, c, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · simp [pr, diagonal_apply_ne _ fun e : P = Q => h (e ▸ rfl)]
    · rw [d, right_eq_add, e]; rw [dr]
      exact Finset.sum_eq_zero fun i _ => by rw [dR_mul_const (s'.cm _), mul_assoc, pr_zero_mul_eps, mul_zero]
    · rw [d, e, dl_pr_mul_mul_pr s', pr_mul_mul_pr_idem]
    · rw [funext d]; exact dl_dl_eq_zero s' l' x
  | succ n ih =>
    intro ε h0 hU
    have c0 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    have e1 : ε / (Fintype.card ι + 1) ≤ ε := div_le_self h0.le (by simp)
    have e2 : Fintype.card ι * (ε / (Fintype.card ι + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ c0]; nlinarith
    obtain ⟨Φ, Θ, a1, a2, a3, a4, a5, a6, b1, b2, b3, c1, c2, c3⟩ :=
      ih _ (div_pos h0 c0) fun y hy => hU y fun j => (hy j).trans e1
    obtain ⟨Ξ, d1, d2, d3, d4, d5⟩ := avg b1 b2 b3 fun k hk x => by
      rw [eq_sub_of_add_eq' (c1 _).symm, eq_sub_of_add_eq' (c1 _).symm, a2.dl a1 k hk, a2.dr a1 k hk, mul_sub]
    set Ψ := fun x => pr (n + 1) * Ξ x * pr (n + 1) with hΨ
    have f1 : IsLocallySmoothRestriction S.toLG Ψ := (d1.cm _).mc _
    have f2 : S.IsLeftEquivariantForm Ψ := fun k hk x => by simp only [Ψ, d2 k hk, ← mul_assoc, pr_mul_Lam_comm]
    have f3 : S.IsRightEquivariantForm Ψ := fun k hk x => by simp only [Ψ, d3 k hk, mul_assoc, pr_mul_Lam_comm]
    have f4 : S.IsSupportedInBox ε Ψ := fun x j hj => by simp only [Ψ, d4.mono e2 x j hj, mul_zero, zero_mul]
    have f5 : S.dr Ψ = S.dr Θ := funext fun x => by rw [hΨ, dr_pr_mul_mul_pr_succ d1, d5, c2]
    have f6 : ∀ x P Q, ¬(P.card = n + 1 ∧ Q.card = n + 1) → Ψ x P Q = 0 := fun x P Q h => by
      simp only [Ψ, pr, mul_diagonal, diagonal_mul]; split_ifs <;> simp_all
    obtain ⟨Θ', g1, g2, g3, g4⟩ := solve h0 hU (smooth_toLG_dl f1) (f3.dl f1) f4.dl
      (fun x => by rw [hΨ, dl_pr_mul_mul_pr d1, mul_assoc, pr_mul_pr₃]; simp) (fun x => by rw [← dl_dr_comm f1, f5, c3])
    refine ⟨fun x => Φ x + Ψ x, Θ', a1.add f1, fun k hk x => by simp only [a2 k hk, f2 k hk, mul_add],
      fun k hk x => by simp only [a3 k hk, f3 k hk, add_mul], fun x j hj => by simp [a4.mono e1 x j hj, f4 x j hj],
      fun x P Q h => ?_, ?_, g1, g2, g3, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · simp [a5 x P Q h, f6 x P Q fun e => h (e.1.trans e.2.symm)]
    · simpa [fun x => f6 x ∅ ∅ (by simp)] using a6
    · rw [leftDifferential_add a1 f1, auxOperator_add_eq a1 f1, c1, f5, g4]
    · rw [g4, hΨ, dl_pr_mul_mul_pr d1, pr_mul_mul_pr_idem]
    · rw [funext g4]; exact dl_dl_eq_zero f1 f2 x
theorem small {V : Set G} (hV : IsOpen V) (hK : (S.K : Set G) ⊆ V) : ∃ ε, 0 < ε ∧
    (∀ y : ι → ℝ, (∀ j, |y j| ≤ ε) → y ∈ S.U) ∧ ∀ x ∉ V, ∃ j, ε < |S.pt x j| := by
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (S.U_open.mem_nhds S.U_zero)
  have c := ((S.proper _ hδ (isCompact_closedBall _ _)).diff hV).image S.smooth_pt₂.cont
  obtain ⟨η, e0, hη⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (c.isClosed.isOpen_compl.mem_nhds (x := 0)
    fun ⟨x, hx, e⟩ => hx.2 (hK (S.stab x e)))
  have b : ∀ {y : ι → ℝ}, (∀ j, |y j| ≤ min δ η) → ‖y‖ ≤ min δ η := fun h => (pi_norm_le_iff_of_nonneg (by positivity)).2 h
  refine ⟨min δ η, by positivity, fun y hy => hδ (mem_closedBall_zero_iff.2 ((b hy).trans (min_le_left _ _))), fun x hx => ?_⟩
  by_contra h; push Not at h
  exact hη (mem_closedBall_zero_iff.2 ((b h).trans (min_le_right _ _)))
    ⟨x, ⟨mem_closedBall_zero_iff.2 ((b h).trans (min_le_left _ _)), hx⟩, rfl⟩
end Sym
theorem eulerPoincareExists_holds : EulerPoincareExists := by
  intro G A ι κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S μ _ _
  refine ⟨fun V hV hK => ?_, fun Φ Φ' h h' => conv h h'⟩
  obtain ⟨ε, h0, hU, hs⟩ := Sym.small hV hK
  obtain ⟨Φ, Θ, a1, a2, a3, a4, a5, a6, -, -, -, c1, c2, -⟩ := Sym.zigzagStage_of_box_subset μ (Fintype.card ι) ε h0 hU
  refine ⟨Φ, EulerPoincareKernel.mk' a1 (Sym.IsSupportedInBox.cs hU h0 a4) a5 a2 a3 (fun x => ?_) a6, fun x hx => let ⟨j, e⟩ := hs x hx; a4 x j e⟩
  rw [c1, ← c2, pr_card_add_one_eq_zero]; simp
end UnitaryBaseChange
end
end
