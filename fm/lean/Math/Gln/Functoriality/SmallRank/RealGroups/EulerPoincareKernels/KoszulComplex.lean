import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ParametricIntegrals
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
theorem anti_sum {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M] (f : ι → ι → M)
    (h : ∀ i j, f i j + f j i = 0) : ∑ i, ∑ j, f i j = 0 := by
  have : (2 : ℝ) • ∑ i, ∑ j, f i j = 0 := by
    rw [two_smul]; nth_rewrite 2 [Finset.sum_comm]; simp [← Finset.sum_add_distrib, h]
  simpa using this
theorem kos_abs {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℝ M]
    (d I b c : ι → Module.End ℝ M) (u : Module.End ℝ M)
    (dd : ∀ i j, d i * d j = d j * d i) (hI : ∀ i, I i * d i = 1) (Id : ∀ i j, i ≠ j → I i * d j = d j * I i)
    (db : ∀ i j, b j * d i = d i * b j) (dc : ∀ i j, c j * d i = d i * c j) (Ib : ∀ i j, b j * I i = I i * b j)
    (Ic : ∀ i j, c j * I i = I i * c j) (du : ∀ i, u * d i = d i * u) (Iu : ∀ i, u * I i = I i * u)
    (bb : ∀ i j, b i * b j + b j * b i = 0) (b2 : ∀ i, b i * b i = 0)
    (bc : ∀ i j, b j * c i + c i * b j = if i = j then 1 else 0)
    (cb : ∀ i j, i ≠ j → c j * b j * (b i * c i) = b i * c i * (c j * b j)) (ub : ∀ i, u * (b i * c i) = u)
    (fin : ∀ m, u m = 0 → (∀ i, (c i * b i) m = 0) → m = 0)
    (β : M) (h0 : u β = 0) (h1 : (∑ i, d i * b i) β = 0) : ∃ κ, (∑ i, d i * b i) κ = β := by
  set D := ∑ i, d i * b i with hD
  have DD : D * D = 0 := by
    rw [hD, Finset.sum_mul_sum]
    refine anti_sum _ fun i j => ?_
    have e : ∀ i j, d i * b i * (d j * b j) = d i * d j * (b i * b j) := fun i j => by
      rw [mul_assoc, ← mul_assoc (b i), db, ← mul_assoc, ← mul_assoc, mul_assoc]
    rw [e, e, dd j i, ← mul_add, bb, mul_zero]
  have H : ∀ i, D * (I i * c i) + I i * c i * D = 1 - (1 - d i * I i) * (b i * c i) := fun i => by
    rw [hD, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    have e : ∀ j, d j * b j * (I i * c i) + I i * c i * (d j * b j) = d j * I i * (b j * c i) + I i * d j * (c i * b j) :=
      fun j => by
      rw [mul_assoc, ← mul_assoc (b j), Ib, mul_assoc (I i) (c i), ← mul_assoc (c i), dc]; simp only [mul_assoc]
    rw [Finset.sum_eq_single i, e, hI, one_mul, eq_sub_of_add_eq' (show b i * c i + c i * b i = 1 by simpa using bc i i)]
    · noncomm_ring
    · intro j _ hj
      rw [e, Id i j hj.symm, ← mul_add, bc, if_neg hj.symm, mul_zero]
    · simp
  have key : ∀ s : Finset ι, ∃ κ β', β = D κ + β' ∧ D β' = 0 ∧ u β' = 0 ∧ ∀ i ∈ s, (c i * b i) β' = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, β, by simp, h1, h0, by simp⟩
    | insert i s hi ih =>
      obtain ⟨κ, β', a1, a2, a3, a4⟩ := ih
      have e : ((1 - d i * I i) * (b i * c i)) β' = β' - D ((I i * c i) β') := by
        have := congrArg (fun T : Module.End ℝ M => T β') (H i)
        simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply D, Module.End.mul_apply _ D, a2, map_zero,
          add_zero, Module.End.one_apply] at this
        rw [this]; abel
      have q : ∀ v w : Module.End ℝ M, v * d i = d i * v → v * I i = I i * v → v * (b i * c i) = w * v → v β' = 0 →
          v (((1 - d i * I i) * (b i * c i)) β') = 0 := fun v w p1 p2 p3 p4 => by
        have : v * ((1 - d i * I i) * (b i * c i)) = (1 - d i * I i) * w * v := by
          have t : v * (1 - d i * I i) = (1 - d i * I i) * v := by
            rw [mul_sub, sub_mul, ← mul_assoc, p1, mul_assoc, p2, ← mul_assoc, mul_one, one_mul]
          rw [← mul_assoc, t, mul_assoc, p3, ← mul_assoc]
        rw [← Module.End.mul_apply, this, Module.End.mul_apply, p4, map_zero]
      have q1 : ∀ j, c j * b j * d i = d i * (c j * b j) := fun j => by rw [mul_assoc, db, ← mul_assoc, dc, mul_assoc]
      have q2 : ∀ j, c j * b j * I i = I i * (c j * b j) := fun j => by rw [mul_assoc, Ib, ← mul_assoc, Ic, mul_assoc]
      refine ⟨κ + (I i * c i) β', _, by rw [e, a1, map_add]; abel, ?_, q u 1 (du i) (Iu i) (by rw [ub, one_mul]) a3, fun j hj => ?_⟩
      · rw [e, map_sub, a2, ← Module.End.mul_apply D D, DD]; simp
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · have t : c j * b j * (1 - d j * I j) = (1 - d j * I j) * (c j * b j) := by
            rw [mul_sub, sub_mul, ← mul_assoc, q1, mul_assoc (d j), q2, ← mul_assoc (d j), mul_one, one_mul]
          rw [← Module.End.mul_apply, ← mul_assoc, t, mul_assoc, mul_assoc (c j), ← mul_assoc (b j), b2]; simp
        · exact q _ _ (q1 j) (q2 j) (cb i j fun h => hi (h ▸ hj)) (a4 j hj)
  obtain ⟨κ, β', a1, -, a3, a4⟩ := key Finset.univ
  exact ⟨κ, by rw [a1, fin β' a3 fun i => a4 i (Finset.mem_univ i), add_zero]⟩
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
def SmoothBoxSupported (ι R : Type) [Fintype ι] [NormedRing R] [NormedAlgebra ℝ R] (ε : ℝ) : Submodule ℝ ((ι → ℝ) → R) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ y j, ε < |y j| → f y = 0}
  add_mem' h h' := ⟨h.1.add h'.1, fun y j e => by simp [h.2 y j e, h'.2 y j e]⟩
  zero_mem' := ⟨contDiff_const, fun _ _ _ => rfl⟩
  smul_mem' c f h := ⟨h.1.const_smul c, fun y j e => by simp [h.2 y j e]⟩
variable {ε : ℝ}
theorem SmoothBoxSupported.df (f : SmoothBoxSupported ι R ε) (y) : HasFDerivAt f.1 (fderiv ℝ f.1 y) y := (f.2.1.differentiable (by simp) y).hasFDerivAt
def pd (i : ι) : Module.End ℝ (SmoothBoxSupported ι R ε) where
  toFun f := ⟨fun y => fderiv ℝ f.1 y (Pi.single i 1),
    (f.2.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun y j e => by
      have : f.1 =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun y : ι → ℝ => |y j|)).mem_nhds e]
          with z hz using f.2.2 z j hz
      simp [this.fderiv_eq]⟩
  map_add' f g := Subtype.ext (funext fun y => by
    exact congrArg (fun T : (ι → ℝ) →L[ℝ] R => T _) ((SmoothBoxSupported.df f y).add (SmoothBoxSupported.df g y)).fderiv)
  map_smul' c f := Subtype.ext (funext fun y => by
    exact congrArg (fun T : (ι → ℝ) →L[ℝ] R => T _) ((SmoothBoxSupported.df f y).const_smul c).fderiv)
def rm (c : R) : Module.End ℝ (SmoothBoxSupported ι R ε) where
  toFun f := ⟨fun y => f.1 y * c, f.2.1.mul contDiff_const, fun y j e => by simp [f.2.2 y j e]⟩
  map_add' f g := Subtype.ext (funext fun y => add_mul _ _ _)
  map_smul' c f := Subtype.ext (funext fun y => smul_mul_assoc _ _ _)
theorem rm_mul_rm (a b : R) : (rm a : Module.End ℝ (SmoothBoxSupported ι R ε)) * rm b = rm (b * a) :=
  LinearMap.ext fun f => Subtype.ext (funext fun y => mul_assoc _ _ _)
theorem rm_add_rm (a b : R) : (rm a : Module.End ℝ (SmoothBoxSupported ι R ε)) + rm b = rm (a + b) :=
  LinearMap.ext fun f => Subtype.ext (funext fun y => (mul_add _ _ _).symm)
theorem boxMultiplier_zero : (rm 0 : Module.End ℝ (SmoothBoxSupported ι R ε)) = 0 := LinearMap.ext fun f => Subtype.ext (funext fun y => mul_zero _)
theorem boxMultiplier_one : (rm 1 : Module.End ℝ (SmoothBoxSupported ι R ε)) = 1 := LinearMap.ext fun f => Subtype.ext (funext fun y => mul_one _)
theorem rm_mul_pd_comm (a : R) (i : ι) : (rm a : Module.End ℝ (SmoothBoxSupported ι R ε)) * pd i = pd i * rm a :=
  LinearMap.ext fun f => Subtype.ext (funext fun y =>
    (congrArg (fun T : (ι → ℝ) →L[ℝ] R => T _) ((SmoothBoxSupported.df f y).mul_const' a).fderiv).symm)
theorem pd_mul_pd_comm (i j : ι) : (pd i : Module.End ℝ (SmoothBoxSupported ι R ε)) * pd j = pd j * pd i :=
  LinearMap.ext fun f => Subtype.ext (funext fun y => by
    have e : ∀ i j : ι, ((pd i * pd j : Module.End ℝ (SmoothBoxSupported ι R ε)) f).1 y =
        fderiv ℝ (fderiv ℝ f.1) y (Pi.single i 1) (Pi.single j 1) := fun i j => by
      show fderiv ℝ (fun y => fderiv ℝ f.1 y _) y _ = _
      rw [fderiv_clm_apply ((f.2.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _) (by fun_prop)]; simp
    rw [e, e]
    exact (f.2.1.contDiffAt.isSymmSndFDerivAt (by simp; skip)).eq _ _)
def sg (v : ι → ℝ) (ρ : ℝ) (f : (ι → ℝ) → R) (y : ι → ℝ) : R := ∫ s in Icc 0 ρ, f (y + s • v)
theorem contDiff_sg {f : (ι → ℝ) → R} (h : ContDiff ℝ ∞ f) (v ρ) : ContDiff ℝ ∞ (sg v ρ f) :=
  contDiff_infty_parametric_setIntegral volume isCompact_Icc continuous_id (Θ := fun p : (ι → ℝ) × ℝ => f (p.1 + p.2 • v)) (h.comp (by fun_prop))
theorem fderiv_sg {f : (ι → ℝ) → R} (h : ContDiff ℝ ∞ f) (v ρ y w) :
    fderiv ℝ (sg v ρ f) y w = sg v ρ (fun y => fderiv ℝ f y w) y := by
  refine (par_fderiv volume isCompact_Icc continuous_id (Θ := fun p : (ι → ℝ) × ℝ => f (p.1 + p.2 • v))
    (h.comp (by fun_prop)) y w).trans (integral_congr_ae (.of_forall fun s => ?_))
  simp [fderiv_comp_add_right]
theorem integrableOn_comp_add_smul_Icc {f : (ι → ℝ) → R} (h : ContDiff ℝ ∞ f) (v ρ y) : IntegrableOn (fun s : ℝ => f (y + s • v)) (Icc 0 ρ) :=
  (h.continuous.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc
theorem sg_fderiv_eq_sub {f : (ι → ℝ) → R} (h : ContDiff ℝ ∞ f) (v y) {ρ} (h0 : 0 ≤ ρ) :
    sg v ρ (fun y => fderiv ℝ f y v) y = f (y + ρ • v) - f y := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ρ) (f := fun s : ℝ => f (y + s • v))
    (f' := fun s => fderiv ℝ f (y + s • v) v) (fun s _ => (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const v).const_add y))
    (Continuous.intervalIntegrable (((h.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const) _ _)
  rw [intervalIntegral.integral_of_le h0, ← integral_Icc_eq_integral_Ioc] at this
  simpa [sg] using this
theorem sg_eq_zero_of_ray_eq_zero {f : (ι → ℝ) → R} {v ρ y} (h : ∀ s : ℝ, 0 ≤ s → f (y + s • v) = 0) : sg v ρ f y = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun s hs => h s hs.1
def ct (ε : ℝ) (i : ι) (y : ι → ℝ) : ℝ := Real.smoothTransition ((y i + ε) / (2 * ε))
theorem contDiff_ct (ε) (i : ι) : ContDiff ℝ ∞ (ct ε i) := Real.smoothTransition.contDiff.comp (by fun_prop)
theorem ct0 (h : 0 < ε) {i : ι} {y} (e : y i ≤ -ε) : ct ε i y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem ct1 (h : 0 < ε) {i : ι} {y} (e : ε ≤ y i) : ct ε i y = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
def PartialIntegrationOperator (h : 0 < ε) (i : ι) : Module.End ℝ (SmoothBoxSupported ι R ε) where
  toFun f := ⟨fun y => (1 - ct ε i y) • sg (-Pi.single i 1) (2 * ε) f.1 y - ct ε i y • sg (Pi.single i 1) (2 * ε) f.1 y,
    ((contDiff_const.sub (contDiff_ct ε i)).smul (contDiff_sg f.2.1 _ _)).sub ((contDiff_ct ε i).smul (contDiff_sg f.2.1 _ _)), fun y j e => by
      beta_reduce
      by_cases hj : j = i
      · subst hj
        rcases lt_abs.1 e with e | e
        · rw [ct1 h e.le, sg_eq_zero_of_ray_eq_zero (y := y) (v := Pi.single j 1) fun s hs => f.2.2 _ j (lt_abs.2 (.inl (by simp; linarith)))]; simp
        · rw [ct0 h (i := j) (y := y) (by linarith), sg_eq_zero_of_ray_eq_zero (y := y) (v := -Pi.single j 1) fun s hs => f.2.2 _ j (lt_abs.2 (.inr (by simp; linarith)))]; simp
      · rw [sg_eq_zero_of_ray_eq_zero (y := y) (v := -Pi.single i 1) fun s hs => f.2.2 _ j (by simpa [hj] using e),
          sg_eq_zero_of_ray_eq_zero (y := y) (v := Pi.single i 1) fun s hs => f.2.2 _ j (by simpa [hj] using e)]
        simp⟩
  map_add' f g := Subtype.ext (funext fun y => by
    simp only [sg, Submodule.coe_add, Pi.add_apply, integral_add (integrableOn_comp_add_smul_Icc f.2.1 _ _ _) (integrableOn_comp_add_smul_Icc g.2.1 _ _ _)]; module)
  map_smul' c f := Subtype.ext (funext fun y => by
    simp only [sg, Submodule.coe_smul, Pi.smul_apply, integral_smul, RingHom.id_apply]; module)
theorem rm_mul_II_comm (h : 0 < ε) (a : R) (i : ι) : (rm a : Module.End ℝ (SmoothBoxSupported ι R ε)) * PartialIntegrationOperator h i = PartialIntegrationOperator h i * rm a :=
  LinearMap.ext fun f => Subtype.ext (funext fun y => by
    have e : ∀ v, sg v (2 * ε) (rm a f).1 y = sg v (2 * ε) f.1 y * a := fun v =>
      ((ContinuousLinearMap.mul ℝ R).flip a).integral_comp_comm (integrableOn_comp_add_smul_Icc f.2.1 v _ y)
    show (_ • _ - _ • _) * a = _ • sg _ _ (rm a f).1 y - _ • sg _ _ (rm a f).1 y
    rw [e, e, sub_mul, smul_mul_assoc, smul_mul_assoc])
theorem II_mul_pd_self (h : 0 < ε) (i : ι) : (PartialIntegrationOperator h i : Module.End ℝ (SmoothBoxSupported ι R ε)) * pd i = 1 :=
  LinearMap.ext fun f => Subtype.ext (funext fun y => by
    have e1 := sg_fderiv_eq_sub f.2.1 (Pi.single i 1) y (ρ := 2 * ε) (by linarith)
    have e2 := sg_fderiv_eq_sub f.2.1 (-Pi.single i 1) y (ρ := 2 * ε) (by linarith)
    simp only [map_neg, sg, integral_neg] at e2
    show _ • sg _ _ (fun y => fderiv ℝ f.1 y _) y - _ • sg _ _ (fun y => fderiv ℝ f.1 y _) y = f.1 y
    rw [e1, sg, neg_eq_iff_eq_neg.1 e2]
    have p1 : (1 - ct ε i y) • f.1 (y + (2 * ε) • -Pi.single i 1) = 0 := by
      rcases le_or_gt ε (y i) with e | e
      · simp [ct1 h e]
      · rw [f.2.2 _ i (lt_abs.2 (.inr (by simp; linarith))), smul_zero]
    have p2 : ct ε i y • f.1 (y + (2 * ε) • Pi.single i 1) = 0 := by
      rcases le_or_gt (y i) (-ε) with e | e
      · simp [ct0 h e]
      · rw [f.2.2 _ i (lt_abs.2 (.inl (by simp; linarith))), smul_zero]
    rw [smul_neg, smul_sub, smul_sub, p1, p2]; module)
theorem II_mul_pd_comm_of_ne (h : 0 < ε) (i j : ι) (hij : i ≠ j) : (PartialIntegrationOperator h i : Module.End ℝ (SmoothBoxSupported ι R ε)) * pd j = pd j * PartialIntegrationOperator h i :=
  LinearMap.ext fun f => Subtype.ext (funext fun y => by
    have c := ((contDiff_ct ε i).differentiable (by simp) y).hasFDerivAt
    have c0 : fderiv ℝ (ct ε i) y (Pi.single j 1) = 0 := by
      have := c.comp_hasDerivAt_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : ι → ℝ)).const_add y) (by simp)
      have e : (ct ε i ∘ fun x : ℝ => y + id x • (Pi.single j (1 : ℝ) : ι → ℝ)) = fun _ => ct ε i y := by
        funext s; simp [ct, hij]
      rw [e] at this
      simpa using this.unique (hasDerivAt_const _ _)
    have s := fun v => ((contDiff_sg f.2.1 v (2 * ε)).differentiable (by simp) y).hasFDerivAt
    have := congrArg (fun T : (ι → ℝ) →L[ℝ] R => T (Pi.single j 1))
      (((c.const_sub 1).smul (s (-Pi.single i 1))).sub (c.smul (s (Pi.single i 1)))).fderiv
    refine Eq.trans ?_ this.symm
    simp [c0, fderiv_sg f.2.1]; rfl)
theorem kos (h : 0 < ε) (e f : ι → R) (u : R) (ee : ∀ i j, e i * e j + e j * e i = 0) (e2 : ∀ i, e i * e i = 0)
    (ef : ∀ i j, e i * f j + f j * e i = if i = j then 1 else 0)
    (cb : ∀ i j, i ≠ j → f i * e i * (e j * f j) = e j * f j * (f i * e i)) (ub : ∀ i, f i * e i * u = u)
    (fin : ∀ m, m * u = 0 → (∀ i, m * (e i * f i) = 0) → m = 0) (β : SmoothBoxSupported ι R ε) (h0 : ∀ y, β.1 y * u = 0)
    (h1 : ∀ y, ∑ i, fderiv ℝ β.1 y (Pi.single i 1) * e i = 0) :
    ∃ κ : SmoothBoxSupported ι R ε, ∀ y, ∑ i, fderiv ℝ κ.1 y (Pi.single i 1) * e i = β.1 y := by
  have D : ∀ (κ : SmoothBoxSupported ι R ε) y, ((∑ i, pd i * rm (e i) : Module.End ℝ _) κ).1 y =
      ∑ i, fderiv ℝ κ.1 y (Pi.single i 1) * e i := fun κ y => by
    simp only [← rm_mul_pd_comm, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]; rfl
  obtain ⟨κ, hκ⟩ := kos_abs pd (PartialIntegrationOperator h) (fun i => rm (e i)) (fun i => rm (f i)) (rm u) pd_mul_pd_comm (II_mul_pd_self h) (II_mul_pd_comm_of_ne h)
    (fun _ _ => rm_mul_pd_comm _ _) (fun _ _ => rm_mul_pd_comm _ _) (fun _ _ => rm_mul_II_comm h _ _) (fun _ _ => rm_mul_II_comm h _ _) (rm_mul_pd_comm _) (rm_mul_II_comm h _)
    (fun i j => by rw [rm_mul_rm, rm_mul_rm, rm_add_rm, ee, boxMultiplier_zero]) (fun i => by rw [rm_mul_rm, e2, boxMultiplier_zero])
    (fun i j => by rw [rm_mul_rm, rm_mul_rm, rm_add_rm, add_comm, ef]; by_cases i = j <;> simp [*, boxMultiplier_one, boxMultiplier_zero, eq_comm])
    (fun i j hij => by simp only [rm_mul_rm, cb i j hij]) (fun i => by simp only [rm_mul_rm, ub])
    (fun m a b => Subtype.ext (funext fun y => fin _ (congrFun (congrArg Subtype.val a) y) fun i => by
      have := b i; rw [rm_mul_rm] at this; exact congrFun (congrArg Subtype.val this) y))
    β (Subtype.ext (funext h0)) (Subtype.ext (funext fun y => (D β y).trans (h1 y)))
  exact ⟨κ, fun y => by rw [← D, hκ]⟩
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
section mat
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : LG G A} {m n : Type} [Fintype m] [Fintype n]
def ent (P : m) (Q : n) : Matrix m n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ P Q)
def ofL : (m → n → ℝ) →L[ℝ] Matrix m n ℝ := LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
theorem IsLocallySmoothRestriction.ent {φ : G → Matrix m n ℝ} (h : IsLocallySmoothRestriction L φ) (P Q) : IsLocallySmoothRestriction L fun x => φ x P Q := h.comp (UnitaryBaseChange.ent P Q).contDiff
theorem IsLocallySmoothRestriction.mat {φ : G → Matrix m n ℝ} (h : ∀ P Q, IsLocallySmoothRestriction L fun x => φ x P Q) : IsLocallySmoothRestriction L φ :=
  (IsLocallySmoothRestriction.pi (φ := fun x P Q => φ x P Q) fun P => IsLocallySmoothRestriction.pi fun Q => h P Q).comp ofL.contDiff
theorem hasDerivAt_ent {f : ℝ → Matrix m n ℝ} {v t} (h : HasDerivAt f v t) (P Q) : HasDerivAt (fun t => f t P Q) (v P Q) t :=
  (ent P Q).hasFDerivAt.comp_hasDerivAt t h
theorem hasDerivAt_matrix_of_entries {f : ℝ → Matrix m n ℝ} {v : Matrix m n ℝ} {t} (h : ∀ P Q, HasDerivAt (fun t => f t P Q) (v P Q) t) :
    HasDerivAt f v t := by
  have : HasDerivAt (fun t P Q => f t P Q) (fun P Q => v P Q) t := hasDerivAt_pi.2 fun P => hasDerivAt_pi.2 fun Q => h P Q
  exact (ofL (m := m) (n := n)).hasFDerivAt.comp_hasDerivAt t this
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f f' : G → R}
theorem leftDeriv_fun_mul (h : IsLocallySmoothRestriction L f) (h' : IsLocallySmoothRestriction L f') (Z x) : dL L Z (fun x => f x * f' x) x = dL L Z f x * f' x + f x * dL L Z f' x := by
  simpa [L.ex_zero, dL] using ((h.hL Z x).fun_mul (h'.hL Z x)).deriv
theorem rightDeriv_fun_mul (h : IsLocallySmoothRestriction L f) (h' : IsLocallySmoothRestriction L f') (Z x) : rightLieDerivative₂ L Z (fun x => f x * f' x) x = rightLieDerivative₂ L Z f x * f' x + f x * rightLieDerivative₂ L Z f' x := by
  simpa [L.ex_zero, rightLieDerivative₂] using ((h.hR Z x).fun_mul (h'.hR Z x)).deriv
end mat
abbrev RealExteriorMatrix (ι : Type) := Matrix (Finset ι) (Finset ι) ℝ
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ)
namespace Sym
def pt (x : G) : ι → ℝ := S.act (S.r x) 0
theorem pt_mem (x) : S.pt x ∈ S.U := S.act_mem x 0 S.U_zero
theorem pt_mul (x x') : S.pt (x * x') = S.act (S.r x) (S.pt x') := S.act_mul x x' 0 S.U_zero
theorem pt_one : S.pt 1 = 0 := S.act_one 0 S.U_zero
theorem pt_K {k} (h : k ∈ S.K) : S.pt k = 0 := by simp [pt, S.act_K k h 0 S.U_zero]
theorem pt_R {k} (h : k ∈ S.K) (x) : S.pt (x * k) = S.pt x := by rw [pt_mul, S.pt_K h]; rfl
theorem pt_L {k} (h : k ∈ S.K) (x) : S.pt (k * x) = S.adp k *ᵥ S.pt x := by rw [pt_mul, S.act_K k h _ (S.pt_mem x)]
theorem pt_eq {x x'} (h : S.pt x = S.pt x') : x⁻¹ * x' ∈ S.K :=
  S.stab _ (by change S.pt _ = 0; rw [pt_mul, ← h, ← pt_mul, inv_mul_cancel, pt_one])
theorem smooth_pt₂ : IsLocallySmoothRestriction S.toLG S.pt := IsLocallySmoothRestriction.of_ev fun x => ⟨fun M => S.act M 0, by
  have c : Continuous fun M : A => (M, (0 : ι → ℝ)) := by fun_prop
  filter_upwards [c.continuousAt.eventually ((S.actionSmooth x 0 S.U_zero).eventually (by simp))] with N hN
  exact (hN.of_le le_top).comp N (f := fun M : A => (M, (0 : ι → ℝ))) (by fun_prop), .of_forall fun _ => rfl⟩
theorem act_fd (x) {y} (h : y ∈ S.U) : HasFDerivAt (S.act (S.r x)) (fderiv ℝ (S.act (S.r x)) y) y :=
  (((S.actionSmooth x y h).comp y (f := fun y => (S.r x, y)) (by fun_prop)).differentiableAt (by simp)).hasFDerivAt
def D (x : G) : Matrix ι ι ℝ := of fun i j => rightLieDerivative₂ S.toLG (S.Y j) S.pt x i
def ActionJacobianMatrix (x : G) (y : ι → ℝ) : Matrix ι ι ℝ := LinearMap.toMatrix' (fderiv ℝ (S.act (S.r x)) y).toLinearMap
theorem smooth_D : IsLocallySmoothRestriction S.toLG S.D := IsLocallySmoothRestriction.mat fun i j => (S.smooth_pt₂.smooth_rightLieDerivative (S.Y j)).app i
theorem D_mul (x x') : S.D (x * x') = S.ActionJacobianMatrix x (S.pt x') * S.D x' := by
  ext i j
  have := (S.act_fd x (S.pt_mem x')).comp_hasDerivAt_of_eq (0 : ℝ) (S.smooth_pt₂.hR (S.Y j) x') (by simp [LG.ex_zero])
  have e : rightLieDerivative₂ S.toLG (S.Y j) S.pt (x * x') = _ := Eq.trans (by simp [rightLieDerivative₂, mul_assoc, S.pt_mul x, Function.comp_def]) this.deriv
  have e2 := congrFun (LinearMap.toMatrix'_mulVec (fderiv ℝ (S.act (S.r x)) (S.pt x')).toLinearMap
    (rightLieDerivative₂ S.toLG (S.Y j) S.pt x')) i
  simp only [D, of_apply, e]; exact e2.symm
theorem D_one : S.D 1 = 1 := by
  ext i j
  have : rightLieDerivative₂ S.toLG (S.Y j) S.pt 1 = Pi.single j 1 := by simpa [rightLieDerivative₂, pt] using (S.act_Y j).deriv
  simp [D, this, Pi.single_apply, one_apply]
theorem actionJacobianMatrix_eq_adp {k} (h : k ∈ S.K) {y} (hy : y ∈ S.U) : S.ActionJacobianMatrix k y = S.adp k := by
  have : S.act (S.r k) =ᶠ[𝓝 y] LinearMap.toContinuousLinearMap (Matrix.toLin' (S.adp k)) := by
    filter_upwards [S.U_open.mem_nhds hy] with z hz using by simp [S.act_K k h z hz]
  rw [ActionJacobianMatrix, this.fderiv_eq, ContinuousLinearMap.fderiv]; simp
theorem D_L {k} (h : k ∈ S.K) (x) : S.D (k * x) = S.adp k * S.D x := by rw [D_mul, S.actionJacobianMatrix_eq_adp h (S.pt_mem x)]
theorem D_K {k} (h : k ∈ S.K) : S.D k = S.adp k := by simpa [D_one] using S.D_L h 1
theorem D_R {k} (h : k ∈ S.K) (x) : S.D (x * k) = S.D x * S.adp k := by
  have := S.D_mul x 1
  rw [mul_one, D_one, mul_one, pt_one] at this
  rw [D_mul, S.pt_K h, S.D_K h, this]
theorem D_det (x) : (S.D x).det ≠ 0 := fun h => by
  have := congrArg det (S.D_mul x⁻¹ x)
  simp [D_one, h] at this
theorem adjointMatrix_mul₃ {k k'} (h : k ∈ S.K) (h' : k' ∈ S.K) : S.adp (k * k') = S.adp k * S.adp k' := by
  rw [← S.D_K (mul_mem h h'), S.D_L h, S.D_K h']
theorem adjointMatrix_one₂ : S.adp 1 = 1 := by rw [← S.D_K (one_mem _), D_one]
theorem adjointP_orthogonal' {k} (h : k ∈ S.K) : S.adp k * (S.adp k)ᵀ = 1 := mul_eq_one_comm.1 (S.adjointP_orthogonal k h)
theorem adp_inv_eq_transpose {k} (h : k ∈ S.K) : S.adp k⁻¹ = (S.adp k)ᵀ := by
  rw [← mul_one (S.adp k⁻¹), ← S.adjointP_orthogonal' h, ← mul_assoc, ← S.adjointMatrix_mul₃ (inv_mem h) h, inv_mul_cancel, adjointMatrix_one₂, one_mul]
theorem D_pos (x) : 0 < (S.D x).det := by
  have c : Continuous fun x => (S.D x).det := S.smooth_D.cont.matrix_det
  have : ∀ g, 0 < (S.D g).det ↔ 0 < (S.D (g * x)).det := by
    refine Subgroup.closure_induction (p := fun x _ => ∀ g, 0 < (S.D g).det ↔ 0 < (S.D (g * x)).det) ?_ ?_ ?_ ?_ (S.genG x)
    · rintro _ ⟨Z, t, rfl⟩ g
      have c' : Continuous fun t => (S.D (g * S.ex Z t)).det := c.comp (continuous_const.mul (S.ex_cont Z))
      have q : ∀ a b, 0 < (S.D (g * S.ex Z a)).det → 0 < (S.D (g * S.ex Z b)).det := fun a b h => by
        by_contra n
        obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) c' ⟨b, not_lt.1 n⟩ ⟨a, h.le⟩
        exact S.D_det _ hu
      simpa [LG.ex_zero] using (⟨q 0 t, q t 0⟩ : _ ↔ _)
    · simp
    · exact fun x y _ _ a b g => by rw [← mul_assoc]; exact (a g).trans (b _)
    · exact fun x _ a g => by simpa using (a (g * x⁻¹)).symm
  simpa [D_one] using this 1
theorem det_adp_eq_one {k} (h : k ∈ S.K) : (S.adp k).det = 1 := by
  have q : (S.adp k).det * (S.adp k).det = 1 := by simpa using congrArg det (S.adjointP_orthogonal k h)
  have := S.D_pos k
  rw [S.D_K h] at this
  nlinarith
theorem dR_X_eq_zero_of_right_invariant {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V} (h : ∀ k ∈ S.K, ∀ x, φ (x * k) = φ x) (a x) :
    rightLieDerivative₂ S.toLG (S.X a) φ x = 0 := by simp [rightLieDerivative₂, h _ (S.exK a _)]
def C (i : ι) (x : G) : Matrix ι ι ℝ := (S.D x)⁻¹ * rightLieDerivative₂ S.toLG (S.Y i) S.D x
theorem C_symm (i j l x) : S.C i x l j = S.C j x l i := by
  have e : ∀ i j l, rightLieDerivative₂ S.toLG (S.Y i) S.D x l j = rightLieDerivative₂ S.toLG (S.Y i) (rightLieDerivative₂ S.toLG (S.Y j) S.pt) x l := fun i j l =>
    (hasDerivAt_ent (S.smooth_D.hR (S.Y i) x) l j).unique (hasDerivAt_pi.1 ((S.smooth_pt₂.smooth_rightLieDerivative (S.Y j)).hR (S.Y i) x) l)
  have := S.smooth_pt₂.dR_commutator (S.brYY i j) x
  simp only [S.dR_X_eq_zero_of_right_invariant (fun k h x => S.pt_R h x), smul_zero, Finset.sum_const_zero, sub_eq_zero] at this
  simp only [C, mul_apply, e, this]
def N (x : G) : RealExteriorMatrix ι := Lam (S.D x)ᵀ
theorem smooth_N : IsLocallySmoothRestriction S.toLG S.N := IsLocallySmoothRestriction.mat fun P Q =>
  (IsLocallySmoothRestriction.pi (φ := fun x i j => S.D x j i) fun i => IsLocallySmoothRestriction.pi fun j => S.smooth_D.ent j i).comp (contDiff_Lam P Q)
theorem dR_N_eq_dLam_mul (i x) : rightLieDerivative₂ S.toLG (S.Y i) S.N x = dLam (S.C i x)ᵀ * S.N x := by
  have := fun P Q => hasDerivAt_Lam (fun t => (S.D (x * S.ex (S.Y i) t))ᵀ) (S.C i x)ᵀ 0 (fun a b => by
    have := hasDerivAt_ent (S.smooth_D.hR (S.Y i) x) b a
    rw [LG.ex_zero, mul_one, ← transpose_mul, C, mul_nonsing_inv_cancel_left _ _ (Ne.isUnit (S.D_det x))]
    exact this) P Q
  simpa [LG.ex_zero, N, rightLieDerivative₂] using (hasDerivAt_matrix_of_entries this).deriv
theorem N_R {k} (h : k ∈ S.K) (x) : S.N (x * k) = Lam (S.adp k)ᵀ * S.N x := by rw [N, S.D_R h, transpose_mul, Lam_mul, N]
def InverseExteriorFrameMatrix (x : G) : RealExteriorMatrix ι := Lam (S.D x)ᵀ⁻¹
theorem N_mul_inverseExteriorFrameMatrix (x) : S.N x * S.InverseExteriorFrameMatrix x = 1 := by
  rw [N, InverseExteriorFrameMatrix, ← Lam_mul, mul_nonsing_inv _ (by simpa using S.D_det x), Lam_one]
theorem Ni_mul_N (x) : S.InverseExteriorFrameMatrix x * S.N x = 1 := mul_eq_one_comm.1 (S.N_mul_inverseExteriorFrameMatrix x)
theorem smooth_Ni : IsLocallySmoothRestriction S.toLG S.InverseExteriorFrameMatrix := by
  have : S.InverseExteriorFrameMatrix = fun x => Ring.inverse (S.N x) := funext fun x =>
    (Ring.inverse_unit ⟨S.N x, S.InverseExteriorFrameMatrix x, S.N_mul_inverseExteriorFrameMatrix x, S.Ni_mul_N x⟩).symm
  rw [this]
  refine S.smooth_N.comp_at fun x => ?_
  filter_upwards [Units.isOpen.mem_nhds (show S.N x ∈ {M | IsUnit M} from ⟨⟨S.N x, S.InverseExteriorFrameMatrix x, S.N_mul_inverseExteriorFrameMatrix x, S.Ni_mul_N x⟩, rfl⟩)] with N hN
  obtain ⟨u, rfl⟩ := hN
  exact contDiffAt_ringInverse ℝ u
theorem dR_Ni_eq_neg (i x) : rightLieDerivative₂ S.toLG (S.Y i) S.InverseExteriorFrameMatrix x = -(S.InverseExteriorFrameMatrix x * dLam (S.C i x)ᵀ) := by
  have := rightDeriv_fun_mul S.smooth_Ni S.smooth_N (S.Y i) x
  simp only [Ni_mul_N, dR_N_eq_dLam_mul] at this
  rw [show rightLieDerivative₂ S.toLG (S.Y i) (fun _ => (1 : RealExteriorMatrix ι)) x = 0 by simp [rightLieDerivative₂], ← mul_assoc, ← add_mul] at this
  have := congrArg (· * S.InverseExteriorFrameMatrix x) this
  simp only [mul_assoc, N_mul_inverseExteriorFrameMatrix, mul_one, zero_mul] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem Ni_mul_right_of_mem_K {k} (h : k ∈ S.K) (x) : S.InverseExteriorFrameMatrix (x * k) = S.InverseExteriorFrameMatrix x * Lam (S.adp k) := by
  have : S.InverseExteriorFrameMatrix x * Lam (S.adp k) * S.N (x * k) = 1 := by
    rw [S.N_R h, mul_assoc, ← mul_assoc (Lam _), ← Lam_mul, S.adjointP_orthogonal' h, Lam_one, one_mul, Ni_mul_N]
  rw [← mul_one (S.InverseExteriorFrameMatrix x * _), ← S.N_mul_inverseExteriorFrameMatrix (x * k), ← mul_assoc, this, one_mul]
theorem dLam_univ (b : Matrix ι ι ℝ) : dLam b Finset.univ Finset.univ = b.trace := by
  have : ∀ i j : ι, (eps ℝ i * (eps ℝ j)ᵀ) Finset.univ Finset.univ = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun (eps_iota (R := ℝ) i j) Finset.univ) Finset.univ
    rw [Matrix.add_apply, Matrix.mul_apply (M := (eps ℝ j)ᵀ), Finset.sum_eq_zero fun P _ => by simp [eps], add_zero] at this
    rw [this]; split_ifs <;> simp
  simp [dLam, Matrix.sum_apply, this, trace]
theorem smooth_det_D : IsLocallySmoothRestriction S.toLG fun x => (S.D x).det := by
  simpa [N, Lam_univ] using S.smooth_N.ent Finset.univ Finset.univ
theorem dR_det_eq_trace_mul_det (i x) : rightLieDerivative₂ S.toLG (S.Y i) (fun x => (S.D x).det) x = (S.C i x).trace * (S.D x).det := by
  have := (hasDerivAt_ent (S.smooth_N.hR (S.Y i) x) Finset.univ Finset.univ).deriv
  rw [dR_N_eq_dLam_mul, mul_apply, Finset.sum_eq_single Finset.univ (fun P _ hP => by
    rw [dLam_deg _ _ _ (fun e => hP (Finset.eq_univ_of_card _ (by simpa using e.symm))), zero_mul]) (by simp)] at this
  simpa [N, Lam_univ, dLam_univ, rightLieDerivative₂] using this
theorem sum_eps_N (x) : ∑ i, eps ℝ i * rightLieDerivative₂ S.toLG (S.Y i) S.N x = 0 := by
  simp only [dR_N_eq_dLam_mul, ← mul_assoc, ← Finset.sum_mul, dLam, Finset.mul_sum]
  rw [anti_sum _ fun i j => ?_, zero_mul]
  simp only [← Finset.sum_add_distrib, transpose_apply, mul_smul_comm, S.C_symm j i, ← smul_add, ← mul_assoc, ← add_mul, eps_eps]
  simp
def M (x : G) : RealExteriorMatrix ι := (S.D x).det • S.InverseExteriorFrameMatrix x
theorem smooth_M : IsLocallySmoothRestriction S.toLG S.M := S.smooth_det_D.smul S.smooth_Ni
theorem M_R {k} (h : k ∈ S.K) (x) : S.M (x * k) = S.M x * Lam (S.adp k) := by
  simp [M, S.Ni_mul_right_of_mem_K h, S.D_R h, S.det_adp_eq_one h]
theorem sum_M_eps (x) : ∑ i, rightLieDerivative₂ S.toLG (S.Y i) S.M x * eps ℝ i = 0 := by
  have e : ∀ i, rightLieDerivative₂ S.toLG (S.Y i) S.M x = S.M x * ((S.C i x).trace • 1 - dLam (S.C i x)ᵀ) := fun i => by
    have := ((S.smooth_det_D.hR (S.Y i) x).fun_smul (S.smooth_Ni.hR (S.Y i) x)).deriv
    simp only [LG.ex_zero, mul_one, dR_Ni_eq_neg, dR_det_eq_trace_mul_det] at this
    refine Eq.trans this ?_
    simp only [M, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one]; module
  simp only [e, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  have e2 : ∀ i j l : ι, eps ℝ j * (eps ℝ l)ᵀ * eps ℝ i =
      (if i = l then eps ℝ j else 0) - eps ℝ j * eps ℝ i * (eps ℝ l)ᵀ := fun i j l => by
    rw [mul_assoc, mul_assoc, eq_sub_of_add_eq' (eps_iota (R := ℝ) i l), mul_sub]; simp
  simp only [dLam, Finset.sum_mul, smul_mul_assoc, e2, smul_sub, Finset.sum_sub_distrib, transpose_apply, one_mul]
  rw [anti_sum (fun i j => ∑ l, S.C i x l j • (eps ℝ j * eps ℝ i * (eps ℝ l)ᵀ)) fun i j => by
    simp only [← Finset.sum_add_distrib, S.C_symm j i, ← smul_add, ← add_mul, eps_eps]; simp, sub_zero, Finset.sum_comm]
  simp [trace, Finset.sum_smul, S.C_symm _ _ _ x]
theorem eps_M (j x) : eps ℝ j * S.M x = ∑ i, S.D x j i • (S.M x * eps ℝ i) := by
  have := congrArg (fun m => S.InverseExteriorFrameMatrix x * m * S.InverseExteriorFrameMatrix x) (Lam_eps (S.D x)ᵀ j)
  simp only [← N.eq_1, mul_assoc, N_mul_inverseExteriorFrameMatrix, mul_one] at this
  rw [← mul_assoc, Ni_mul_N, one_mul] at this
  simp [M, this, Finset.mul_sum, Finset.smul_sum, smul_comm (S.D x).det]
theorem dict {β : (ι → ℝ) → RealExteriorMatrix ι} (h : ContDiff ℝ ∞ β) (x) :
    ∑ i, rightLieDerivative₂ S.toLG (S.Y i) (fun x => β (S.pt x) * S.M x) x * eps ℝ i =
      (∑ j, fderiv ℝ β (S.pt x) (Pi.single j 1) * eps ℝ j) * S.M x := by
  have e : ∀ i, rightLieDerivative₂ S.toLG (S.Y i) (fun x => β (S.pt x)) x = ∑ j, S.D x j i • fderiv ℝ β (S.pt x) (Pi.single j 1) := fun i => by
    have := ((h.differentiable (by simp) (S.pt x)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (S.smooth_pt₂.hR (S.Y i) x)
      (by simp [LG.ex_zero])).deriv
    refine Eq.trans this ?_
    simp only [← map_smul, ← map_sum]; congr 1; ext j; simp [D, Pi.single_apply]
  simp only [rightDeriv_fun_mul (S.smooth_pt₂.comp h) S.smooth_M, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_M_eps, e]
  simp only [Finset.sum_mul, mul_assoc, eps_M, Finset.mul_sum, mul_zero, add_zero]
  rw [Finset.sum_comm]; simp
theorem descent {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : G → V} (h : IsLocallySmoothRestriction S.toLG ψ) {β : (ι → ℝ) → V}
    (e : ∀ x, β (S.pt x) = ψ x) (x) : ContDiffAt ℝ ∞ β (S.pt x) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  let g : (ι → ℝ) → G := fun s => x * S.ex (∑ i, s i • S.Y i) 1
  have g0 : g 0 = x := by simp [g, LG.ex_z]
  have c : ContDiff ℝ ∞ fun s => S.r (g s) := by
    simp only [g, map_mul, S.r_ex]
    refine contDiff_const.mul (ContDiff.comp (g := NormedSpace.exp)
      (contDiff_iff_contDiffAt.2 fun a => (NormedSpace.exp_analytic a).contDiffAt) ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul]; fun_prop
  have cg : Continuous g := S.emb.continuous_iff.2 c.continuous
  have q : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : G → V}, IsLocallySmoothRestriction S.toLG ψ →
      ContDiffAt ℝ ∞ (fun s => ψ (g s)) 0 := fun h => by
    obtain ⟨F, h1, h2⟩ := h (g 0)
    exact (h1.comp c).contDiffAt.congr_of_eventuallyEq (cg.continuousAt.eventually h2)
  have p := q S.smooth_pt₂
  have d := (p.differentiableAt (by simp)).hasFDerivAt
  have dt : (fderiv ℝ (fun s => S.pt (g s)) 0).det ≠ 0 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    convert S.D_det x
    ext i j
    have := (d.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : ι → ℝ)) (by simp)).deriv
    have e2 : ∀ t : ℝ, g (t • Pi.single j 1) = x * S.ex (S.Y j) t := fun t => by
      simp only [g]; congr 1; apply S.emb.injective; simp [S.r_ex, Pi.single_apply]
    simp only [Function.comp_def, id, e2, one_smul] at this
    simp [D, rightLieDerivative₂, this]
  rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ dt] at d
  have i1 := p.to_localInverse d (by simp)
  have i2 := (p.hasStrictFDerivAt' d (by simp)).eventually_right_inverse
  have i3 := p.localInverse_apply_image d (by simp)
  simp only [g0] at i1 i2 i3
  refine (ContDiffAt.comp _ (i3.symm ▸ q h) i1).congr_of_eventuallyEq ?_
  filter_upwards [i2] with y hy
  exact (congrArg β hy.symm).trans (e _)
end Sym
end UnitaryBaseChange
end
end
