import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SeriesConvergence
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FibreAction
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Filter Topology

variable {n : ℕ} {x : Point n} {B : FormOperator n}

attribute [-simp] Fintype.sum_sum_type

def localOps (n : ℕ) : Subalgebra ℂ (FormOperator n) := Algebra.adjoin ℂ
  {B | (∃ h, B = mul h) ∨ (∃ a, B = cliff (wedge a) ∨ B = cliff (contract a)) ∨ ∃ e X, B = wd e X}

lemma ops_le_local : ops n ≤ localOps n := Algebra.adjoin_le fun B b => by
  have m (h) : mul h ∈ localOps n := Algebra.subset_adjoin (.inl ⟨h, rfl⟩)
  cases b with
  | base | beta => exact m _
  | der => exact Algebra.subset_adjoin (.inr (.inr ⟨_, _, rfl⟩))
  | wedge => exact sum_mem fun _ _ => mul_mem (m _) (Algebra.subset_adjoin (.inr (.inl ⟨_, .inl rfl⟩)))
  | contract => exact sum_mem fun _ _ => mul_mem (m _) (Algebra.subset_adjoin (.inr (.inl ⟨_, .inr rfl⟩)))

lemma sum_coframe (hx : x ∈ dom n) (a c : Period n) : ∑ b, coframe b a x * dualFrame b c x = if a = c then 1 else 0 := by
  rw [Fintype.sum_sum_type]; simp only [coframe_inl, dualFrame_inl]
  cases a <;> cases c <;> simp [coframe, dualFrame, sum_inv_mul hx]

lemma sum_dual (e) (w : Period n → ExteriorFockSpace (Idx n)) (a) (s : Period n → ℂ) (t : Period n → Period n → ℂ)
    (h : ∀ c, ∑ b, s b * t b c = if a = c then 1 else 0) : w a = ∑ b, tw e (s b) • ∑ c, tw e (t b c) • w c := by
  have k (c) : ∑ b, tw e (s b) * tw e (t b c) = if a = c then 1 else 0 := by simpa using congrArg (tw e) (h c)
  simp only [smul_sum, smul_smul]; rw [sum_comm]; simp only [← sum_smul, k]; simp

lemma cliff_wedge_eq (e) (a : Period n) : cliff (wedge (idx e a)) = ∑ b, mul ((dualFrame b a).bar e) * wedgeOp e (coframe b) :=
  FormOperator.ext fun W x hx => by
    simpa [wedgeOp_apply] using sum_dual e (fun a => wedge (idx e a) (W x)) a (dualFrame · a x) (coframe · · x) fun c => by
      simp only [mul_comm (dualFrame _ _ x), sum_coframe hx, eq_comm]

lemma cliff_contract_eq (e) (a : Period n) :
    cliff (contract (idx e a)) = ∑ b, mul ((coframe b a).bar e) * contractOp e (dualFrame b) :=
  FormOperator.ext fun W x hx => by
    simpa [contractOp_apply] using sum_dual e (fun a => contract (idx e a) (W x)) a _ _ (sum_coframe hx a)

theorem diffOps_span (b : B ∈ localOps n) : B ∈ Submodule.span ℂ {T | ∃ h, ∃ A ∈ ops n, T = mul h * A} := by
  set M := Submodule.span ℂ {T : FormOperator n | ∃ h, ∃ A ∈ ops n, T = mul h * A}
  have m (h) {A} (a : A ∈ ops n) : mul h * A ∈ M := Submodule.subset_span ⟨h, A, a, rfl⟩
  let K : Subalgebra ℂ (FormOperator n) := {
    carrier := {B | ∀ T ∈ M, B * T ∈ M}
    mul_mem' a b T t := a _ (b T t)
    add_mem' a b T t := by rw [add_mul]; exact add_mem (a T t) (b T t)
    algebraMap_mem' c T t := M.smul_mem c t }
  have k {B : FormOperator n} (h : ∀ h, ∀ A ∈ ops n, B * mul h * A ∈ M) : B ∈ K := fun T t =>
    Submodule.span_le (p := M.comap (.mulLeft ℂ B)).2 (by rintro _ ⟨c, A, a, rfl⟩; exact h c A a) t
  have km (c : Coef n) : mul c ∈ K := k fun h A a => by rw [← map_mul]; exact m _ a
  have kw (e) (a : Period n) : cliff (wedge (idx e a)) ∈ K := by
    rw [cliff_wedge_eq]
    refine sum_mem fun b _ => mul_mem (km _) (k fun h A a => ?_)
    rw [← (mul_wedgeOp e h _).eq, mul_assoc]; exact m h (mul_mem (IsGen.wedge e b).mem a)
  have kc (e) (a : Period n) : cliff (contract (idx e a)) ∈ K := by
    rw [cliff_contract_eq]
    refine sum_mem fun b _ => mul_mem (km _) (k fun h A a => ?_)
    rw [← (mul_contractOp e h _).eq, mul_assoc]; exact m h (mul_mem (IsGen.contract e b).mem a)
  have kd (e) (X : SmoothVectorField n) : wd e X ∈ K := by
    have c (a) : Smooth fun x => coord (X x) a := fun x hx => by
      have := X.smooth x hx; rcases a with a | a | a <;> simp only [coord, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    let h : CoordinateIndex n → Coef n := Sum.elim (fun a => ∑ k, .of _ (c (.inl (a.1, k))) * invEntryCoef k a.2)
      (Sum.elim (fun i => .of _ (c (.inr (.inl i)))) fun i => ∑ k, .of _ (c (.inr (.inr k))) * invEntryCoef k i)
    rw [wd_eq_sum e h (fun a => frameV (axis a)) fun x hx => ?_]
    · refine sum_mem fun a _ => mul_mem (km _) (k fun h A b => ?_)
      rw [wd_mul, add_mul]; exact add_mem (m h (mul_mem (IsGen.der e _).mem b)) (m _ b)
    have s (r : Fin n → ℂ) (l) : ∑ j, (∑ k, r k * (Matrix.of x.1)⁻¹ k j) * x.1 j l = r l := by
      simp only [sum_mul]; rw [sum_comm]; simp [mul_assoc, ← mul_sum, sum_inv_mul hx]
    simp only [frameV_apply, ← frameAt_smul, ← frameAt_sum]
    rw [show ∑ a, h a x • axis a = (fun i j => h (.inl (i, j)) x, fun i => h (.inr (.inl i)) x, fun i => h (.inr (.inr i)) x) from
      (sum_congr rfl fun a _ => by rcases a with a | a | a <;> rfl).trans (sum_axis _)]
    ext <;> simp [frameAt, h, coord, s]
  have : localOps n ≤ K := Algebra.adjoin_le <| by
    rintro _ (⟨h, rfl⟩ | ⟨a | a, rfl | rfl⟩ | ⟨e, X, rfl⟩)
    exacts [km h, kw false a, kc false a, kw true a, kc true a, kd e X]
  simpa using this b _ (m 1 (one_mem _))

def rapid (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Submodule ℂ (ℕ → Point n → E) where
  carrier := {F | ∀ x ∈ dom n, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ j, ‖F j y‖ ≤ C * (1 / 2) ^ j}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' a b x hx := by
    obtain ⟨C, c⟩ := a x hx; obtain ⟨D, d⟩ := b x hx
    exact ⟨C + D, by filter_upwards [c, d] with y c d j using (norm_add_le_of_le (c j) (d j)).trans (add_mul ..).ge⟩
  smul_mem' t _ a x hx := by
    obtain ⟨C, c⟩ := a x hx
    exact ⟨‖t‖ * C, c.mono fun y c j => by grw [Pi.smul_apply, Pi.smul_apply, norm_smul, c j, mul_assoc]⟩

lemma rapid_pi {κ : Type} [Fintype κ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℕ → Point n → κ → E}
    (h : ∀ s, (fun j y => F j y s) ∈ rapid n E) : F ∈ rapid n _ := fun x hx => by
  choose C c using fun s => h s x hx
  obtain ⟨D, d⟩ := Finite.exists_le C
  exact ⟨|D|, (eventually_all.2 c).mono fun y c j => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => by
    grw [c s j, d s, ← le_abs_self D]⟩

def controlled (n : ℕ) : Filter (ℕ → Forms n) := ⨅ B : ops n, 𝓟 {V | (fun j x => B.1 (V j) x ∅) ∈ rapid n ℂ}

lemma controlled_op (b : B ∈ localOps n) : ∀ᶠ V : ℕ → Forms n in controlled n, (fun j x => B (V j) x ∅) ∈ rapid n ℂ := by
  replace b := diffOps_span b
  induction b using Submodule.span_induction with
  | zero => exact .of_forall fun _ => (rapid n ℂ).zero_mem
  | add A B _ _ a b => filter_upwards [a, b] with V a b; exact (add_mem a b :)
  | smul c A _ a => filter_upwards [a] with V a; exact (Submodule.smul_mem _ c a :)
  | mem T t =>
    obtain ⟨h, A, a, rfl⟩ := t
    have k : ∀ᶠ V : ℕ → Forms n in controlled n, (fun j x => A (V j) x ∅) ∈ rapid n ℂ :=
      mem_iInf_of_mem (⟨A, a⟩ : ops n) (mem_principal_self _)
    filter_upwards [k] with V v x hx
    obtain ⟨C, c⟩ := v x hx
    refine ⟨(‖h x‖ + 1) * C, ?_⟩
    filter_upwards [c, (h.smooth x hx).continuousAt.norm.eventually_le_const (lt_add_one _)] with y c d j
    simp only [mul_assoc, Module.End.mul_apply, mul_apply, Pi.smul_apply, smul_eq_mul]; exact norm_mul_le_of_le d (c j)

lemma tendsto_controlled (b : B ∈ localOps n) : Tendsto (fun (V : ℕ → Forms n) j => B (V j)) (controlled n) (controlled n) :=
  tendsto_iInf.2 fun A => tendsto_principal.2 (controlled_op (mul_mem (ops_le_local A.2) b) :)

lemma controlled_local (b : B ∈ localOps n) :
    ∀ᶠ V : ℕ → Forms n in controlled n, (fun j x => B (V j) x) ∈ rapid n (ExteriorFockSpace (Idx n)) := by
  suffices h : ∀ s, ∀ᶠ V : ℕ → Forms n in controlled n, (fun j x => B (V j) x s) ∈ rapid n ℂ by
    filter_upwards [eventually_all.2 h] with V v using rapid_pi v
  intro s
  induction s using Finset.induction generalizing B with
  | empty => exact controlled_op b
  | insert a s m i =>
    filter_upwards [i (B := cliff (contract a) * B) (mul_mem (Algebra.subset_adjoin (.inr (.inl ⟨a, .inr rfl⟩))) b)] with V v
    refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (sortSign a s) v)
    ext; simp [ExteriorFockSpace.contract_apply, m, ← mul_assoc, ExteriorFockSpace.sortSign_sq]

lemma controlled_rapid : ∀ᶠ V : ℕ → Forms n in controlled n, (fun j x => V j x) ∈ rapid n (ExteriorFockSpace (Idx n)) :=
  (controlled_local (one_mem (localOps n)) :)

lemma summable_rapid {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {F} (h : F ∈ rapid n E)
    (hx : x ∈ dom n) : Summable (F · x) :=
  let ⟨C, c⟩ := h x hx; .of_norm_bounded (summable_geometric_two.mul_left C) c.self_of_nhds

def realDirectionalDeriv (u : Point n) : FormOperator n := wd false (constV u) + wd true (constV u)

lemma realDirectionalDeriv_apply (u) (W : Forms n) (hx : x ∈ dom n) : realDirectionalDeriv u W x = fderiv ℝ W x u := by
  simp [realDirectionalDeriv, wd_apply hx, fderiv_eq_wirtinger_add]

lemma realDirectionalDeriv_mem_localOps (u : Point n) : realDirectionalDeriv u ∈ localOps n :=
  add_mem (Algebra.subset_adjoin (.inr (.inr ⟨_, _, rfl⟩))) (Algebra.subset_adjoin (.inr (.inr ⟨_, _, rfl⟩)))

lemma controlled_deriv : ∀ᶠ V : ℕ → Forms n in controlled n, ∀ x ∈ dom n, DifferentiableAt ℝ (fun y => ∑' j, V j y) x ∧
    ∀ u, HasSum (fun j => fderiv ℝ (V j) x u) (fderiv ℝ (fun y => ∑' j, V j y) x u) := by
  let b := Module.finBasis ℝ (Point n)
  obtain ⟨D, p, d⟩ := b.exists_opNorm_le (F := ExteriorFockSpace (Idx n))
  filter_upwards [controlled_rapid, eventually_all.2 fun i => controlled_local (realDirectionalDeriv_mem_localOps (b i))]
    with V v w x hx
  obtain ⟨C, c⟩ := rapid_pi (F := fun j y i => realDirectionalDeriv (b i) (V j) y) w x hx
  obtain ⟨r, o, c⟩ := Metric.eventually_nhds_iff_ball.1 (c.and (isOpen_dom.mem_nhds hx))
  have l (j y) (m : y ∈ Metric.ball x r) : ‖fderiv ℝ (V j) y‖ ≤ D * (C * (1 / 2) ^ j) :=
    d ((norm_nonneg _).trans ((c y m).1 j)) fun i => by
      rw [← realDirectionalDeriv_apply _ _ (c y m).2]; exact (norm_le_pi_norm (fun i => realDirectionalDeriv (b i) (V j) y) i).trans ((c y m).1 j)
  have s := (summable_geometric_two.mul_left C).mul_left D
  have m := Metric.mem_ball_self (x := x) o
  have f := hasFDerivAt_tsum_of_isPreconnected (f := fun j y => V j y) (f' := fun j y => fderiv ℝ (V j) y) s Metric.isOpen_ball (convex_ball x r).isPreconnected
    (fun j y m => ((V j).smooth.diff (c y m).2).hasFDerivAt) l m (summable_rapid v hx) m
  refine ⟨f.differentiableAt, fun u => ?_⟩
  rw [f.fderiv]
  exact ((Summable.of_norm_bounded s fun j => l j x m).hasSum.mapL (ContinuousLinearMap.apply ℝ (ExteriorFockSpace (Idx n)) u) :)

lemma controlled_smooth (r : ℕ) : ∀ᶠ V : ℕ → Forms n in controlled n, ContDiffOn ℝ r (fun y => ∑' j, V j y) (dom n) := by
  induction r with
  | zero => exact controlled_deriv.mono fun V v => contDiffOn_zero.2 fun x hx => (v x hx).1.continuousAt.continuousWithinAt
  | succ r i =>
    let b := Module.finBasis ℝ (Point n)
    filter_upwards [controlled_deriv, eventually_all.2 fun a => (tendsto_controlled (realDirectionalDeriv_mem_localOps (b a))).eventually i] with V v w
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply (fun x hx => (v x hx).1.differentiableWithinAt) (by simp) fun u =>
      (ContDiffOn.sum (s := univ) fun a _ => (w a).const_smul (b.repr u a)).congr fun x hx => ?_
    conv_lhs => rw [fderivWithin_of_isOpen isOpen_dom hx, ← b.sum_repr u]
    simp only [map_sum, map_smul, realDirectionalDeriv_apply _ _ hx, ((v x hx).2 _).tsum_eq]

def closure (W : Forms n) (x : Point n) : ExteriorFockSpace (Idx n) := Z 0 W x + ∑' j, (Z (j + 1) W - Z j W) x

theorem closure_closed (N r : ℕ) : ∀ᶠ k in atTop, ∀ {wt}, IsWeight N wt → (∀ x ∈ dom n, ∃ C, ∀ᶠ y in 𝓝 x, wt y ≤ C) →
    ∀ {ι : Type} (W : ι → Forms n), each ι d₁ W ∈ higher (tame wt ι) k → each ι d₂ W ∈ higher (tame wt ι) k → ∀ i,
      ContDiffOn ℝ r (closure (W i)) (dom n) ∧
        ∀ x ∈ dom n, Tendsto (fun j => Z j (W i) x) atTop (𝓝 (closure (W i) x)) ∧ ClosedAt (closure (W i)) x := by
  obtain ⟨I, fin, c⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1
    ((controlled_rapid (n := n)).and (controlled_deriv.and (controlled_smooth r)))
  filter_upwards [fin.eventually_all.2 fun B _ => converges B.2 N 1] with k h wt w l ι W p q i
  have g {V : ℕ → ι → Forms n} (h : Grows wt (-(1 : ℕ)) V) : (fun j x => V j i x ∅) ∈ rapid n ℂ := fun x hx => by
    obtain ⟨C, c⟩ := h (size x + 1); obtain ⟨D, d⟩ := l x hx
    have a := (contDiff_detAt (n := n)).continuous
    have y : ContinuousAt yAt x := ((yC.smooth.congr fun _ _ => (yC_apply_eq_yAt _).symm) x hx).continuousAt
    have s : ContinuousAt size x := by unfold size; fun_prop (disch := simp [hx.1, hx.2])
    refine ⟨|C| * D, ?_⟩
    filter_upwards [d, isOpen_dom.mem_nhds hx, s.eventually_le_const (lt_add_one _)] with y d m s j
    have := w.nonneg y
    grw [c j i y m s, ← d, ← le_abs_self C]; simp [mul_right_comm]
  obtain ⟨v, d, s⟩ := @c (fun j => Z (j + 1) (W i) - Z j (W i)) (Set.mem_iInter₂.2 fun B b => g (h B b w W p q).step)
  have z₁ := (@c (fun j => d₁ (Z j (W i))) (Set.mem_iInter₂.2 fun B b => g (h B b w W p q).d₁)).1
  have z₂ := (@c (fun j => d₂ (Z j (W i))) (Set.mem_iInter₂.2 fun B b => g (h B b w W p q).d₂)).1
  have t {a : ℕ → ExteriorFockSpace (Idx n)} {s} (h : HasSum (fun j => a (j + 1) - a j) s) : Tendsto a atTop (𝓝 (a 0 + s)) := by
    simpa only [sum_range_sub, add_sub_cancel] using h.tendsto_sum_nat.const_add (a 0)
  refine ⟨.add (fun x hx => ((Z 0 (W i)).smooth x hx).contDiffWithinAt.of_le (by exact_mod_cast le_top)) s,
    fun x hx => ⟨t (summable_rapid v hx).hasSum, ?_⟩⟩
  have e (j) := (Z j (W i)).smooth.diff hx
  have f (u) : Tendsto (fun j => fderiv ℝ (Z j (W i)) x u) atTop (𝓝 (fderiv ℝ (closure (W i)) x u)) := by
    unfold closure; rw [fderiv_fun_add (e 0) (d x hx).1]
    refine t ?_
    convert (d x hx).2 u using 2 with j
    exact congr($(fderiv_sub (e (j + 1)) (e j)) u).symm
  have f (e a u) : Tendsto (fun j => wedge a (wirtingerDeriv e (Z j (W i)) x u)) atTop (𝓝 (wedge a (wirtingerDeriv e (closure (W i)) x u))) :=
    ((wedge a).continuous.tendsto _).comp (((f u).sub ((f _).const_smul (tw e Complex.I))).const_smul (2⁻¹ : ℂ))
  refine ⟨tendsto_nhds_unique ?_ (summable_rapid z₁ hx).tendsto_atTop_zero,
    tendsto_nhds_unique ?_ (summable_rapid z₂ hx).tendsto_atTop_zero⟩ <;>
    simp only [d₁_apply _ hx, d₂_apply _ hx, D₁, D₂, ← wirtinger_false_eq_dHol, ← wirtinger_true_eq_dAnti]
  exacts [tendsto_finsetSum _ fun a _ => (f ..).add (f ..), tendsto_finsetSum _ fun a _ => (f ..).sub (f ..)]

end FormsAsCovers.Infinity.Newton
