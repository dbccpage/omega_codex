import Gln.AbcConjecture.NumberFields.Torelli.Curve.Main
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open AbcNumberFields.Torelli Metric ComplexConjugate
open scoped InnerProductSpace

variable {S : Surf} {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] {L : AddSubgroup W}
  {L' : AddSubgroup W'}

namespace Jacobians

theorem seg_eq_sub {ψ : ℂ → S.C} {c z w : ℂ} {r : ℝ} (hψ : S.Param ψ (ball c r)) {a : S.C → ℂ}
    (ha : ∀ P, S.HolAt 1 a P) {f : ℂ → ℂ} (hf : ∀ z ∈ ball c r, HasDerivAt f (S.pull 1 0 a ψ z) z)
    (hz : z ∈ ball c r) (hw : w ∈ ball c r) : S.seg ψ z w a 0 = f w - f z := by
  have mem (t : ℝ) := (convex_ball c r).add_smul_sub_mem (t := t) hz hw
  have := intervalIntegral.integral_unitInterval_deriv_eq_sub (f' := S.pull 1 0 a ψ)
    (ContinuousOn.comp (fun y hy => ((hψ.holAt_iff hy).1 (ha _)).continuousAt.continuousWithinAt)
      (by fun_prop) mem) fun t ht => hf _ (mem t ht)
  rw [smul_eq_mul, mul_comm] at this
  simpa [Surf.seg, Surf.pull] using this

theorem curve_derivative_eq_forms {g : ℕ} {φ : Fin g → S.C → ℂ} (hφ : ∀ j P, S.HolAt 1 (φ j) P)
    {L : AddSubgroup (EuclideanSpace ℂ (Fin g))} [DiscreteTopology L] {m : S.Map L}
    (hm : ∀ P Q I, S.Joins P Q I → m.curve.x Q - m.curve.x P - S.vecOf φ I ∈ L) (P : S.C) :
    m.curve.vel P = .toLp 2 (φ · P) := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.1 (chartAt ℂ P).open_target _ (S.pt_mem P)
  have hψ := (S.param_loc P).mono isOpen_ball sub
  have centre := mem_ball_self (x := S.pt P) hr
  choose f hf using fun j => DifferentiableOn.isExactOn_ball fun z hz =>
    ((hψ.holAt_iff hz).1 (hφ j _)).differentiableWithinAt
  let y (z : ℂ) := m.curve.x P + .toLp 2 fun j => f j z - f j (S.pt P)
  have hy {z} (hz : z ∈ ball (S.pt P) r) : HasDerivAt y (.toLp 2 fun j => S.rd 1 0 (φ j) P z) z :=
    ((EuclideanSpace.equiv (Fin g) ℂ).symm.hasFDerivAt.comp_hasDerivAt z
      (hasDerivAt_pi.2 fun j => (hf j z hz).sub_const _)).const_add _
  have := (m.curve.lift_analytic hψ centre (y := y) <| by
    filter_upwards [ball_mem_nhds _ hr] with z hz
    refine ⟨(hy hz).continuousAt, ?_⟩
    simpa only [S.loc_pt, Surf.vecOf, seg_eq_sub hψ (hφ _) (hf _) centre hz, sub_sub, neg_sub]
      using neg_mem (hm _ _ _ (.step hψ centre hz))).2
  simpa [(hy centre).deriv, S.chartCoeff_center, S.loc_pt, S.jac_loc_pt] using this.symm

end Jacobians

theorem exists_joins_of_isIso {S' : Surf} {σ : S.C ≃ₜ S'.C} (hσ : S.IsIso S' σ) {P Q : S.C}
    {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (h : S.Joins P Q I) :
    ∃ J, S'.Joins (σ P) (σ Q) J ∧ ∀ a, I (S.back S' σ 1 0 a) 0 = J a 0 := by
  induction h with
  | step hψ hz hw =>
    refine ⟨_, .step (hσ.fwd _ _ hψ) hz hw, fun a => intervalIntegral.integral_congr fun t ht => ?_⟩
    have := (convex_ball _ _).add_smul_sub_mem hz hw (t := t) (by simpa using ht)
    rw [Complex.real_smul] at this
    simp only [hσ.pull_back hψ this]
    simp [Surf.pull]
  | trans _ _ h h' =>
    obtain ⟨⟨J, hJ, h⟩, J', hJ', h'⟩ := h, h'
    exact ⟨_, hJ.trans hJ', by simp [h, h']⟩

theorem exists_integral_of_joins [DiscreteTopology L] (m : S.Map L) {P Q : S.C}
    {I : (S.C → ℂ) → (S.C → ℂ) → ℂ} (h : S.Joins P Q I) :
    ∃ y : W, (∀ w, I (m.curve.form w) 0 = ⟪w, y⟫_ℂ) ∧ m.curve.x Q - m.curve.x P - y ∈ L := by
  induction h with
  | @step ψ c r z z' hψ hz hz' =>
    obtain ⟨y, -, hy⟩ := m.curve.exists_lift hψ
    refine ⟨y z' - y z, fun w => ?_, by convert sub_mem (hy z hz).2.1 (hy z' hz').2.1 using 1; abel⟩
    rw [inner_sub_right]
    refine Jacobians.seg_eq_sub (f := fun t => ⟪w, y t⟫_ℂ) hψ (m.curve.form_hol w) (fun t ht => ?_) hz hz'
    refine ((innerSL ℂ w).hasFDerivAt.comp_hasDerivAt t (hy t ht).1.differentiableAt.hasDerivAt).congr_deriv ?_
    simp [(hy t ht).2.2, Surf.pull, Curve.form, mul_comm]
  | trans _ _ h h' =>
    obtain ⟨⟨y, hy, h⟩, y', hy', h'⟩ := h, h'
    exact ⟨y + y', by simp [hy, hy'], by convert add_mem h h' using 1; abel⟩

structure IsJacobian (m : S.Map L) : Prop where
  principal : Principal L
  minimal : m.curve.Minimal
  exists_form : ∀ a, (∀ P, S.HolAt 1 a P) → ∃ w, m.curve.form w = a
  closure_eq : .closure {y | ∃ P I, S.Joins P P I ∧ ∀ w, I (m.curve.form w) 0 = ⟪w, y⟫_ℂ} = L

variable (S) in
theorem exists_isJacobian :
    ∃ (L : AddSubgroup (EuclideanSpace ℂ (Fin S.genus))) (m : S.Map L), IsJacobian m := by
  have A := Abel.done
  have exact := A.exact A.localPrim A.joinLaws
  have thom := A.thom A.weakLaws (A.thomStep A.localPrim)
  have solvable := A.solvable (A.dirichlet A.weyl (A.riesz (A.topExact A.divergence))) A.weakLaws thom exact
  obtain ⟨φ, hφ⟩ := A.basisExists S
  obtain ⟨integral, -, discrete⟩ := A.pairing A.joinLaws exact A.weakLaws thom solvable _ _ φ hφ
  obtain ⟨m, minimal, hm⟩ := A.abelMap A.localPrim A.joinLaws _ _ φ hφ
  have form (w) : m.curve.form w = ∑ j, conj (w j) • φ j := by
    ext P
    simp [Curve.form, Jacobians.curve_derivative_eq_forms hφ.hol hm, PiLp.inner_apply, mul_comm]
  refine ⟨_, m, ⟨discrete, fun y => ⟨integral y, fun hy => ?_⟩⟩, minimal, fun a ha => ?_,
    congrArg _ (Set.ext fun y => exists₂_congr fun P I => and_congr_right fun hI => ?_)⟩
  · obtain ⟨n, P, Q, I, hI, rfl⟩ := A.onto A.localPrim A.joinLaws _ _ φ y hφ
    obtain ⟨a, ha⟩ := A.abelDual A.joinLaws exact A.weakLaws thom solvable _ _ φ n P Q I hφ hI hy
    have : Finsupp.linearCombination ℤ m.curve.x _ ∈ S.lattice φ := A.abelSum _ _ m.curve a _ ha
    simpa using sub_mem this (sum_mem (t := .univ) fun i _ => hm _ _ _ (hI i))
  · obtain ⟨v, rfl⟩ := hφ.all a ha
    exact ⟨.toLp 2 (star v), by simp [form]⟩
  · have key {y} (h : ∀ w, I (m.curve.form w) 0 = ⟪w, y⟫_ℂ) : y = S.vecOf φ I := by
      ext j
      simpa [form, EuclideanSpace.inner_single_left, Surf.vecOf] using (h (.single j 1)).symm
    obtain ⟨z, hz, -⟩ := exists_integral_of_joins m hI
    exact ⟨key, fun h => by rwa [h, ← key hz]⟩

variable {m : S.Map L}

omit [FiniteDimensional ℂ W] in
theorem IsJacobian.form_injective (hm : IsJacobian m) : Function.Injective m.curve.form := fun y z h =>
  ext_inner_right ℂ fun w => by rw [← hm.minimal, ← hm.minimal, Curve.gram, h, Curve.gram]

theorem IsJacobian.mem_iff (hm : IsJacobian m) {w : W} :
    w ∈ L ↔ ∀ P I, S.Joins P P I → ∃ n : ℤ, (I (m.curve.form w) 0).im = n := by
  have := hm.principal.1
  refine (hm.principal.2 w).trans ⟨fun h P I hI => ?_, fun h y hy => ?_⟩
  · obtain ⟨y, hy, mem⟩ := exists_integral_of_joins m hI
    exact hy w ▸ h y (by simpa using mem)
  · replace hy := hm.closure_eq.ge hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => obtain ⟨P, I, hI, hy⟩ := hy; simpa only [sy, hy] using h P I hI
    | zero => exact ⟨0, by simp [sy]⟩
    | add _ _ _ _ h h' => obtain ⟨⟨n, h⟩, n', h'⟩ := h, h'; exact ⟨n + n', by simp [← h, ← h', sy]⟩
    | neg _ _ h => obtain ⟨n, h⟩ := h; exact ⟨-n, by simp [← h, sy]⟩

theorem IsJacobian.albanese (hm : IsJacobian m) [DiscreteTopology L'] (m' : S.Map L') :
    ∃ β : W →ₗ[ℂ] W', (∀ l ∈ L, β l ∈ L') ∧ (∀ P, β (m.curve.vel P) = m'.curve.vel P) ∧
      ∀ P Q, m'.curve.x Q - m'.curve.x P - β (m.curve.x Q - m.curve.x P) ∈ L' := by
  have := hm.principal.1
  let b := stdOrthonormalBasis ℂ W'
  choose w hw using fun i => hm.exists_form _ (m'.curve.form_hol (b i))
  let β := ∑ i, (innerₛₗ ℂ (w i)).smulRight (b i)
  have hβ {y y'} (h : ∀ i, ⟪w i, y⟫_ℂ = ⟪b i, y'⟫_ℂ) : β y = y' := by simp [β, h, b.sum_repr']
  have key {P Q I y} (hI : S.Joins P Q I) (hy : ∀ w, I (m.curve.form w) 0 = ⟪w, y⟫_ℂ) :
      m'.curve.x Q - m'.curve.x P - β y ∈ L' := by
    obtain ⟨y', hy', mem⟩ := exists_integral_of_joins m' hI
    rwa [hβ (y' := y') fun i => by rw [← hy, hw, hy']]
  have le : L ≤ L'.comap β.toAddMonoidHom :=
    hm.closure_eq.ge.trans ((AddSubgroup.closure_le _).2 fun y ⟨P, I, hI, hy⟩ => by simpa using key hI hy)
  refine ⟨β, le, fun P => hβ fun i => congrFun (hw i) P, fun P Q => ?_⟩
  obtain ⟨I, hI⟩ := (Abel.done.joinLaws S).1 P Q
  obtain ⟨y, hy, mem⟩ := exists_integral_of_joins m hI
  simpa using L'.sub_mem (key hI hy) (le mem)

end MainClauses.AnabelianReciprocity.Forms.Prym
