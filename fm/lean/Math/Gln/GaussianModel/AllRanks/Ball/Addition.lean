import Gln.GaussianModel.AllRanks.Ball.Convolution

noncomputable section
namespace Grand.Ball
open Filter Topology Set
open Space (A L)

variable {X : Type*} [Space X] {x y : X}

theorem exists_urysohn {Z Z' : Set X} (c : IsClosed Z) (c' : IsClosed Z') (d : Disjoint Z Z') : ∃ h : C(X, ℝ), (∀ x ∈ Z, h x = 0) ∧ ∀ x ∈ Z', h x = 1 :=
  let ⟨h, a, b, _⟩ := exists_continuous_zero_one_of_isClosed c c' d; ⟨h, a, b⟩

theorem eq_of_forall (e : ∀ h : C(X, ℝ), h x = h y) : x = y := by
  by_contra n
  obtain ⟨h, a, b⟩ := exists_urysohn isClosed_singleton isClosed_singleton (disjoint_singleton.2 n)
  simpa [a x rfl, b y rfl] using e h

theorem isClosedEmbedding_eval : IsClosedEmbedding fun (x : X) (h : C(X, ℝ)) => h x :=
  (continuous_pi fun h : C(X, ℝ) => h.continuous).isClosedEmbedding fun _ _ e => eq_of_forall (congrFun e)

theorem continuous_of_forall {Y : Type*} [TopologicalSpace Y] {f : Y → X} (c : ∀ h : C(X, ℝ), Continuous fun y => h (f y)) : Continuous f :=
  isClosedEmbedding_eval.continuous_iff.2 (continuous_pi c)

theorem tendsto_of_forall {Y : Type*} {l : Filter Y} {f : Y → X} (c : ∀ h : C(X, ℝ), Tendsto (fun y => h (f y)) l (𝓝 (h x))) : Tendsto f l (𝓝 x) :=
  isClosedEmbedding_eval.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 c)

variable (X) in
theorem exists_monoid : ∃ _ : AddCommMonoid X, (0 : X) = L.zero ∧ (∀ x : X, Continuous (x + ·)) ∧ ∀ a (x : X), pt a + x = L.shift a x := by
  have (x y : X) : (fun h => conv (dirac y) h x) ∈ range fun (x : X) (h : C(X, ℝ)) => h x :=
    pt_induction x (isClosedEmbedding_eval.isClosed_range.preimage (by fun_prop)) fun a => ⟨L.shift a y, funext fun h => (conv_pt (dirac y) h a).symm⟩
  choose s e using this
  replace e (x y) (h : C(X, ℝ)) : h (s x y) = conv (dirac y) h x := congrFun (e x y) h
  have comm (x y) : s x y = s y x := eq_of_forall fun h => by rw [e, e]; exact conv_swap (dirac x) (dirac y) h
  have cl (y) : Continuous (s · y) := continuous_of_forall fun h => by simp only [e]; fun_prop
  have cr (x) : Continuous (s x) := (cl x).congr fun _ => comm ..
  have sp (a x) : s (pt a) x = L.shift a x := eq_of_forall fun h => (e ..).trans (conv_pt ..)
  have zero (x) : s L.zero x = x := by simpa [pt, L.shift_zero] using sp 0 x
  let _ : Add X := ⟨s⟩
  let _ : Zero X := ⟨L.zero⟩
  refine ⟨{ add_assoc := fun x y z => ?_, zero_add := zero, add_zero := fun x => (comm ..).trans (zero x), nsmul := nsmulRec, add_comm := comm }, rfl, cr, sp⟩
  refine pt_induction x (isClosed_eq ((cl z).comp (cl y)) (cl _)) fun a => pt_induction y (isClosed_eq ((cl z).comp (cr _)) ((cr _).comp (cl z))) fun b => ?_
  show s (s _ _) _ = s _ (s _ _)
  simp only [sp, shift_pt, L.shift_add]

instance (priority := low) Space.monoid : AddCommMonoid X := (exists_monoid X).choose

theorem zero_eq : (L.zero : X) = 0 := (exists_monoid X).choose_spec.1.symm
@[simp] theorem shift_eq (a) (x : X) : L.shift a x = pt a + x := ((exists_monoid X).choose_spec.2.2 a x).symm

instance instSeparatelyContinuousAdd_gaussianModel : SeparatelyContinuousAdd X :=
  have c (x : X) : Continuous (x + ·) := (exists_monoid X).choose_spec.2.1 x
  ⟨c _, (c _).congr fun _ => add_comm ..⟩

@[simp] theorem pt_zero : pt (0 : A X) = 0 := (L.shift_zero _).trans zero_eq
theorem pt_add (a b : A X) : pt (a + b) = pt a + pt b := by rw [← shift_pt, shift_eq]

def far : X := L.inf

@[simp] theorem add_far (x : X) : x + far = far :=
  pt_induction x (isClosed_eq (continuous_add_const _) continuous_const) fun a => (shift_eq ..).symm.trans (L.shift_inf a)
@[simp] theorem far_add (x : X) : far + x = far := (add_comm ..).trans (add_far x)
theorem zero_ne_far : (0 : X) ≠ far := zero_eq (X := X) ▸ L.zero_ne

theorem scale_pt (k) (a : A X) : L.scale k (pt a) = pt ((k : ℚ) • a) := by rw [pt, L.scale_shift, L.scale_zero, pt]

instance instDistribMulActionUnitsRat : DistribMulAction ℚˣ X where
  smul k := L.scale k
  one_smul x := pt_induction x (isClosed_eq (L.scale _).2 continuous_id) fun a => (scale_pt ..).trans (by simp)
  mul_smul k l x := show L.scale _ x = L.scale k (L.scale l x) from
    pt_induction x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by simp [scale_pt, mul_smul]
  smul_zero k := by rw [← zero_eq]; exact L.scale_zero k
  smul_add k x y := show L.scale k _ = L.scale k x + L.scale k y from
    pt_induction x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [scale_pt, ← shift_eq, L.scale_shift, shift_eq]

instance instContinuousConstSMulUnitsRat : ContinuousConstSMul ℚˣ X := ⟨fun k => (L.scale k).2⟩
@[simp] theorem scale_eq (k) (x : X) : L.scale k x = k • x := rfl
theorem smul_pt (k : ℚˣ) (a : A X) : k • pt a = pt ((k : ℚ) • a) := scale_pt k a
@[simp] theorem smul_far (k : ℚˣ) : k • (far : X) = far := by simpa using smul_add k (far : X) (k⁻¹ • far)

instance (priority := low) Space.neg : InvolutiveNeg X where
  neg x := (-1 : ℚˣ) • x
  neg_neg x := by simp [smul_smul]

theorem neg_def (x : X) : -x = (-1 : ℚˣ) • x := rfl
instance instContinuousNeg_gaussianModel : ContinuousNeg X := ⟨(L.scale _).2⟩
@[simp] theorem neg_sum (x y : X) : -(x + y) = -x + -y := smul_add (-1 : ℚˣ) x y
@[simp] theorem neg_origin : -(0 : X) = 0 := smul_zero (-1 : ℚˣ)
@[simp] theorem neg_far : -(far : X) = far := smul_far _
theorem pt_neg (a : A X) : pt (-a) = -pt a := by simp [neg_def, smul_pt]
@[simp] theorem pt_add_neg (a : A X) : pt a + -pt a = 0 := by simp [← pt_neg, ← pt_add]

variable (X) in
abbrev V := Fin (Space.n X) → 𝔸

def tor : V X →+ X := ⟨⟨fun u => pt (L.tor u), by simp⟩, by simp [pt_add]⟩

theorem pt_tor (u : V X) : pt (L.tor u) = tor u := rfl
theorem smul_tor (k : ℚˣ) (u : V X) : k • tor u = tor ((k : ℚ) • u) := by simp only [← pt_tor, smul_pt, map_smul]
theorem tor_neg (u : V X) : tor (-u) = -tor u := by simp only [← pt_tor, map_neg, pt_neg]
@[simp] theorem tor_add_neg (u : V X) : tor u + -tor u = 0 := pt_add_neg _

theorem continuous_tor_add {Y : Type*} [TopologicalSpace Y] {u : Y → V X} {f : Y → X} (a : Continuous u) (b : Continuous f) :
    Continuous fun y => tor (u y) + f y := (L.continuous_tor.comp (a.prodMk b)).congr fun _ => shift_eq ..

@[fun_prop] theorem continuous_tor : Continuous (tor (X := X)) := by simpa using continuous_tor_add continuous_id (continuous_const (y := (0 : X)))

def T (x : X) : C(X, ℝ) →L[ℝ] C(X, ℝ) := pull ⟨(x + ·), continuous_const_add x⟩
def dil (k : ℚˣ) : C(X, ℝ) →L[ℝ] C(X, ℝ) := pull (L.scale k)

@[simp] theorem T_apply (x : X) (h y) : T x h y = h (x + y) := rfl
@[simp] theorem dil_apply (k h) (y : X) : dil k h y = h (k • y) := rfl
@[simp] theorem neg_one_smul' (x : X) : (-1 : ℚˣ) • x = -x := rfl
theorem T_T (x y : X) (h) : T x (T y h) = T (x + y) h := by ext; simp only [T_apply]; congr 1; abel
@[simp] theorem T_zero (h : C(X, ℝ)) : T 0 h = h := by ext; simp
@[simp] theorem T_one (x : X) : T x 1 = 1 := rfl
theorem pull_shift (a : A X) : pull (L.shift a) = T (pt a) := by ext; simp
theorem norm_T_le (x : X) (h) : ‖T x h‖ ≤ ‖h‖ := norm_pull_le ..
@[simp] theorem conv_dirac (x : X) : conv (dirac x) = T x := ContinuousLinearMap.ext fun h => ext_pt (by simp [conv_pt, add_comm])

theorem conv_apply (σ : Meas X) (h x) : conv σ h x = σ (T x h) := by simpa using conv_swap (dirac x) σ h
theorem continuous_apply_T (σ : Meas X) (h) : Continuous fun x => σ (T x h) := (conv σ h).2.congr (conv_apply σ h)
theorem norm_conv_le (σ : Meas X) (h) : ‖conv σ h‖ ≤ ‖σ‖ * ‖h‖ := norm_le fun x => conv_apply σ h x ▸ abs_apply_le σ (norm_T_le x h)
theorem T_conv (x) (σ : Meas X) (h) : T x (conv σ h) = conv σ (T x h) := by ext; simp [conv_apply, T_T, add_comm]
theorem conv_comm (σ τ : Meas X) (h) : conv σ (conv τ h) = conv τ (conv σ h) := by ext; rw [conv_apply, conv_apply, T_conv, T_conv, conv_swap]
@[simp] theorem conv_zero (σ : Meas X) (h) : conv σ h 0 = σ h := by simp [conv_apply]
@[simp] theorem conv_one (σ : Meas X) : conv σ 1 = σ 1 • 1 := by ext; simp [conv_apply]
theorem T_far (h : C(X, ℝ)) : T far h = h far • 1 := by ext; simp
@[simp] theorem conv_far (σ : Meas X) (h) : conv σ h far = h far * σ 1 := by simp [conv_apply, T_far]

def mul (σ τ : Meas X) : Meas X := σ.comp (conv τ)
@[inherit_doc] scoped infixl:70 " ⊚ " => mul

def push (k : ℚˣ) : Meas X →ₗ[ℝ] Meas X := ⟨⟨(·.comp (dil k)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
abbrev rev : Meas X →ₗ[ℝ] Meas X := push (-1)

variable (σ τ ρ : Meas X)

@[simp] theorem mul_apply (h) : (σ ⊚ τ) h = σ (conv τ h) := rfl
@[simp] theorem push_apply (k h) : push k σ h = σ (dil k h) := rfl
theorem mul_swap : σ ⊚ τ = τ ⊚ σ := ContinuousLinearMap.ext (conv_swap σ τ)
theorem conv_mul (h) : conv (σ ⊚ τ) h = conv σ (conv τ h) := by ext; simp only [conv_apply, mul_apply, T_conv]
theorem mul_mul : σ ⊚ τ ⊚ ρ = σ ⊚ (τ ⊚ ρ) := by ext; simp [conv_mul]
instance : Std.Commutative (mul (X := X)) := ⟨mul_swap⟩
instance : Std.Associative (mul (X := X)) := ⟨mul_mul⟩
theorem mul_diff : σ ⊚ (τ - ρ) = σ ⊚ τ - σ ⊚ ρ := by ext; simp
theorem mul_plus : σ ⊚ (τ + ρ) = σ ⊚ τ + σ ⊚ ρ := by ext; simp
theorem diff_mul : (σ - τ) ⊚ ρ = σ ⊚ ρ - τ ⊚ ρ := rfl
theorem plus_mul : (σ + τ) ⊚ ρ = σ ⊚ ρ + τ ⊚ ρ := rfl
theorem scalar_mul (c : ℝ) : (c • σ) ⊚ ρ = c • (σ ⊚ ρ) := rfl
@[simp] theorem mul_null : σ ⊚ 0 = 0 := by ext; simp
@[simp] theorem mul_unit : σ ⊚ dirac 0 = σ := by ext; simp
@[simp] theorem dirac_mul_dirac (x y : X) : dirac x ⊚ dirac y = dirac (x + y) := by ext; simp [add_comm]
@[simp] theorem push_dirac (k) (x : X) : push k (dirac x) = dirac (k • x) := rfl
theorem dil_dil (k l) (h : C(X, ℝ)) : dil k (dil l h) = dil (l * k) h := by ext; simp [mul_smul]
@[simp] theorem dil_one (h : C(X, ℝ)) : dil 1 h = h := by ext; simp
theorem push_push (k l) : push k (push l σ) = push (k * l) σ := by ext; simp [dil_dil]
@[simp] theorem push_one : push 1 σ = σ := by ext; simp
@[simp] theorem rev_rev : rev (rev σ) = σ := by simp [push_push]

theorem conv_dil (k h) : conv σ (dil k h) = dil k (conv (push k σ) h) := by
  ext; simp only [dil_apply, conv_apply, push_apply]; congr 1; ext; simp

theorem push_mul (k) : push k (σ ⊚ τ) = push k σ ⊚ push k τ := by ext; simp [conv_dil]

theorem norm_mul_le' : ‖σ ⊚ τ‖ ≤ ‖σ‖ * ‖τ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => (abs_apply_le σ (norm_conv_le τ h)).trans_eq (mul_assoc ..).symm

theorem norm_push_le (k) : ‖push k σ‖ ≤ ‖σ‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg σ) fun _ => abs_apply_le σ (norm_pull_le ..)

variable {σ τ}

def Pos (σ : Meas X) : Prop := ∀ ⦃h : C(X, ℝ)⦄, (∀ x, 0 ≤ h x) → 0 ≤ σ h

theorem pos_dirac (x : X) : Pos (dirac x) := fun _ h => h x
theorem Pos.conv (p : Pos σ) {h : C(X, ℝ)} (l : ∀ x, 0 ≤ h x) (x) : 0 ≤ conv σ h x := conv_apply σ h x ▸ p fun _ => l _
theorem Pos.mul (p : Pos σ) (q : Pos τ) : Pos (σ ⊚ τ) := fun _ l => p (q.conv l)
theorem Pos.mono (p : Pos σ) {g h : C(X, ℝ)} (l : ∀ x, g x ≤ h x) : σ g ≤ σ h := by simpa using p (h := h - g) fun x => sub_nonneg.2 (l x)

theorem Pos.norm_le (p : Pos σ) : ‖σ‖ ≤ σ 1 := ContinuousLinearMap.opNorm_le_bound _ (p fun _ => zero_le_one) fun h => abs_le'.2
  ⟨by simpa [mul_comm] using p.mono (g := h) (h := ‖h‖ • 1) fun x => by simpa using (abs_le'.1 (abs_le_norm h x)).1,
   by simpa [mul_comm] using p.mono (g := -h) (h := ‖h‖ • 1) fun x => by simpa using (abs_le'.1 (abs_le_norm h x)).2⟩

end Grand.Ball
