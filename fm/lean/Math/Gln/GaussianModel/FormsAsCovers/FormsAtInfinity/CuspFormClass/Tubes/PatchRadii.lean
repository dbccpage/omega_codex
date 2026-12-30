import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.ThomPolynomialDivisors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.TranslateFamily
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticePartitionOfUnity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.TubeCoordinates

namespace FormsAsCovers.Infinity.True.Tubes

open Filter Topology Real Patch
open Grand (Chain BlurredBall)
open Polar (toReal move complex pol)
open Exact (Sized)
open Tests.Flat (Label std)
open Tests.Global (columns)
open Capelli (Mat)
open Matrix (of)
open scoped Matrix Matrix.Norms.Operator

noncomputable section

variable {n k N : ℕ} (K : Complexify n k) {x y : Point k} {a γ : Matrix (Fin k) (Fin k) ℂ} {R r ε : ℝ}

def leftMap : Vec k →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  ⟨⟨fun α => .toLp 2 fun i => α ⬝ᵥ K.e (Pi.single i 1), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

def rightMap : Vec k →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  ⟨⟨fun p => .toLp 2 fun i => ⟨K.e.symm p i, -K.e.symm (Complex.I • p) i⟩, fun _ _ => by ext; simp [Complex.ext_iff, add_comm]⟩, fun c p => by
    have e (c : ℂ) : K.e.symm (c • p) = c.re • K.e.symm p + c.im • K.e.symm (Complex.I • p) := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext; simp [Complex.ext_iff, sub_eq_add_neg]
    ext; simp [Complex.ext_iff, smul_smul, e c, e (Complex.I * c), add_comm]⟩

def radius (x : Point k) : ℝ := ‖leftMap K x.2.2‖ * ‖rightMap K x.2.1‖

def drift (x : Point k) : ℝ := ‖toReal K (of x.1) - 1‖

def error (x : Point k) : ℝ := ‖fun i => (.toLp 2 fun j => (toReal K (of x.1) - 1) j i : EuclideanSpace ℝ (Fin n))‖

def gap (x : Point k) : ℝ := max (error K x) (radius K x)

theorem phase_invariant_radius : IsUnitScalingInvariant (radius K) := fun c d e x => by
  simp only [radius, rescale, map_smul, norm_smul]; rw [mul_mul_mul_comm, mul_comm ‖d‖, ← norm_mul, e, one_mul]

theorem phase_invariant_gap : IsUnitScalingInvariant (gap K) := fun c d e x => congrArg (max (error K x)) (phase_invariant_radius K c d e x)

@[fun_prop] theorem continuous_toReal : Continuous (toReal K) := (toReal K).toLinearMap.continuous_of_finiteDimensional

@[fun_prop] theorem continuous_radius : Continuous (radius K) := by
  have := (leftMap K).continuous_of_finiteDimensional; have := (rightMap K).continuous_of_finiteDimensional
  unfold radius; fun_prop

theorem continuous_real : Continuous fun x : Point k => toReal K (of x.1) - 1 := ((continuous_toReal K).comp continuous_fst).sub continuous_const

@[fun_prop] theorem continuous_drift : Continuous (drift K) := (continuous_real K).norm

@[fun_prop] theorem continuous_gap : Continuous (gap K) :=
  (continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (continuous_real K).matrix_elem j i)).norm.max (continuous_radius K)

@[fun_prop] theorem continuous_move : Continuous (move a γ) :=
  ((continuous_const.matrix_mul (B := fun x : Point k => of x.1) continuous_fst).matrix_mul continuous_const).prodMk (by fun_prop)

theorem continuousAt_y (ne : detAt x ≠ 0) : ContinuousAt yAt x :=
  (continuous_snd.snd.dotProduct ((Continuous.matrix_adjugate (A := fun x : Point k => of x.1) continuous_fst).matrix_mulVec continuous_snd.fst)).continuousAt.div
    Polar.continuous_det.continuousAt ne

theorem drift_le (h : gap K x ≤ r) : drift K x ≤ n * r := by
  have h : error K x ≤ r := le_of_max_le_left h
  exact Tests.Global.norm_le ((norm_nonneg _).trans h) fun i j => h.trans' ((norm_le_pi_norm _ j).trans' (PiLp.norm_apply_le (.toLp 2 fun i => (toReal K (of x.1) - 1) i j) i))

theorem of_dist (h : n * dist (columns (toReal K (of x.1))) std ≤ r) : drift K x ≤ r ∧ error K x ≤ r := by
  have le i j : |(toReal K (of x.1) - 1) i j| ≤ dist (columns (toReal K (of x.1))) std :=
    le_of_eq_of_le (by simp [columns, std, dist_eq, Pi.single_apply, Matrix.one_apply]) ((dist_le_pi_dist _ _ i).trans (dist_le_pi_dist _ std j))
  refine ⟨(Tests.Global.norm_le dist_nonneg le).trans h, h.trans' ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)⟩
  rw [EuclideanSpace.norm_eq, sqrt_le_left (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le i j) 2).trans ?_
  rw [Finset.card_fin, nsmul_eq_mul, mul_pow]; gcongr; exact_mod_cast Nat.le_self_pow two_ne_zero n

variable {K} {c : Chain n} {b : BlurredBall n n}

theorem g_eq (h : Represents K b.toBallForms x) : b.g = toReal K (of x.1) := Polar.ext_real K (by simp [h.pos])

theorem rho_eq_radius (h : Represents K b.toBallForms x) : Patch.rho b = radius K x := by
  rw [Patch.rho, radius, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, trace_eq, Matrix.trace]
  congr! 3 with i _ i
  · exact h.quad _
  · simpa [rightMap, Complex.sq_norm, ← sq] using h.blur (Pi.single i 1)

theorem inPatch_iff (hb : c.IsSmoothedChain b) (h : Represents K b.toBallForms x) : InPatch c ε b ↔ gap K x ≤ ε := by
  have : NeZero n := ⟨c.dim_ne_zero⟩
  have e i : (.toLp 2 fun j => (b.g - 1) j i : EuclideanSpace ℝ (Fin n)) = b.pos (Pi.single i 1) - EuclideanSpace.single i 1 := by
    ext; simp [Grand.BallForms.pos, Matrix.one_apply]
  rw [gap, max_le_iff, error, pi_norm_le_iff_of_nonempty, ← g_eq h, ← rho_eq_radius h]
  simp only [e]
  exact ⟨fun h => ⟨h.2, h.3⟩, fun h => ⟨hb, h.1, h.2⟩⟩

structure Alike (C a b : ℝ) : Prop where
  nonneg : 0 ≤ C ∧ 0 ≤ a ∧ 0 ≤ b
  le : a ≤ C * b
  ge : b ≤ C * a

theorem Alike.symm {C a b} (h : Alike C a b) : Alike C b a := ⟨h.1.imp_right And.symm, h.3, h.2⟩

theorem Alike.trans {C D a b c} : Alike C a b → Alike D b c → Alike (C * D) a c
  | ⟨⟨_, p, _⟩, h, k⟩, ⟨⟨_, _, q⟩, l, m⟩ => ⟨⟨by positivity, p, q⟩, by grw [h, l, mul_assoc], by grw [m, k]; linarith⟩

theorem Alike.mul {C D a b c d} : Alike C a b → Alike D c d → Alike (C * D) (a * c) (b * d)
  | ⟨⟨_, _, _⟩, h, k⟩, ⟨⟨_, _, _⟩, l, m⟩ => ⟨by and_intros <;> positivity, by grw [h, l]; linarith, by grw [m, k]; linarith⟩

theorem alike_mulVec (s : Sized R a) (p : 0 ≤ R) (v) : Alike (k * R) ‖a *ᵥ v‖ ‖v‖ := by
  have le {a : Matrix (Fin k) (Fin k) ℂ} (s : Sized R a) (v) : ‖a *ᵥ v‖ ≤ k * R * ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Norm.norm_dot (s.le i) (norm_le_pi_norm v)).trans (mul_assoc ..).ge
  exact ⟨by and_intros <;> positivity, le s v, by simpa [Matrix.nonsing_inv_mul _ s.unit] using le s.inv (a *ᵥ v)⟩

theorem exists_alike {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Vec k →ₗ[ℝ] F) (h : ∀ v, A v = 0 → v = 0) : ∃ C, ∀ v, Alike C ‖A v‖ ‖v‖ :=
  ((eventually_ge_atTop 0).and (Polar.exists_equivalent A h)).exists.imp fun _ h v => ⟨by simp [h.1], (h.2 v).1, (h.2 v).2⟩

variable (K)

theorem exists_bound : ∃ B ≥ 0, ∀ g : Mat k, ‖toReal K (of g)‖ ≤ B * ‖g‖ ∧ ‖g‖ ≤ B * ‖toReal K (of g)‖ :=
  ((eventually_ge_atTop 0).and (Polar.exists_equivalent (E := Mat k) ((toReal K).toLinearMap ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap) fun g (z : toReal K (of g) = 0) =>
    show of g = 0 from Matrix.ext_iff_mulVec.2 (K.e.surjective.forall.2 fun v => by rw [← Polar.e_toReal, z]; simp))).exists

theorem exists_sized : ∃ B ≥ 0, ∀ g (G : GL (Fin n) ℝ), G.1 = toReal K g → Sized (B * Tests.Global.size G) g := by
  refine (exists_bound K).imp fun B ⟨p, le⟩ => ⟨p, fun g G e => ?_⟩
  have unit : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 fun v =>
    ⟨K.e (G⁻¹.1 *ᵥ K.e.symm v), by rw [← Polar.e_toReal, ← e]; simp⟩)
  have le (g : Matrix (Fin k) (Fin k) ℂ) i j : ‖g i j‖ ≤ B * ‖toReal K g‖ := ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (of.symm g) i)).trans (le _).2
  refine ⟨unit, fun i j => (le g i j).trans ?_, fun i j => (le g⁻¹ i j).trans ?_⟩ <;> gcongr
  · exact e ▸ le_max_left ..
  rw [← G.inv_eq_of_mul_eq_one_right (a := toReal K g⁻¹) (by rw [e, ← map_mul, g.mul_nonsing_inv unit, map_one])]; exact le_max_right ..

theorem isUnit_of_drift (h : drift K x ≤ 5⁻¹) : IsUnit (toReal K (of x.1)) := by
  simpa using isUnit_one_sub_of_norm_lt_one (x := 1 - toReal K (of x.1)) (by rw [norm_sub_rev]; exact h.trans_lt (by norm_num))

theorem det_ne (h : drift K (move a γ x) ≤ 5⁻¹) : detAt x ≠ 0 := fun (z : (of x.1).det = 0) => by
  simpa [Exact.move_fst, z] using ((exists_sized K).choose_spec.2 _ (isUnit_of_drift K h).unit rfl).unit

theorem y_move (u : IsUnit a.det) (v : IsUnit γ.det) : yAt (move a γ x) = yAt x := by
  rw [← Polar.yAt_eq_inv, ← Polar.yAt_eq_inv, Exact.move_fst]
  simp [move, Matrix.mul_inv_rev, ← Matrix.dotProduct_mulVec, mul_assoc, a.nonsing_inv_mul u, Matrix.mul_nonsing_inv_cancel_left _ _ v]

theorem alike_left : ∃ C, ∀ v, Alike C ‖leftMap K v‖ ‖v‖ := exists_alike ((leftMap K).restrictScalars ℝ) fun v z => dotProduct_eq_zero _ (K.e.surjective.forall.2 fun w =>
  LinearMap.congr_fun (f := dotProductBilin ℝ ℝ v ∘ₗ K.e.toLinearMap) (g := 0) (by ext i; exact congrArg (·.1 i) z) w)

theorem alike_right : ∃ C, ∀ v, Alike C ‖rightMap K v‖ ‖v‖ :=
  exists_alike ((rightMap K).restrictScalars ℝ) fun _ z => K.e.symm.map_eq_zero_iff.1 (funext fun i => congrArg (·.1 i |>.re) z)

theorem isCompact_gap (ε) : IsCompact {x : Point k | ‖rightMap K x.2.1‖ = 1 ∧ gap K x ≤ ε} := by
  obtain ⟨⟨A, left⟩, ⟨B, right⟩, C, _, bound⟩ := And.intro (alike_left K) (And.intro (alike_right K) (exists_bound K))
  have := (rightMap K).continuous_of_finiteDimensional
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (continuous_gap K) continuous_const))
    (isBounded_iff_forall_norm_le.2 ⟨max (C * (‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + n * ε)) (max (B * 1) (A * ε)), fun x ⟨one, le⟩ =>
      max_le_max ?_ (max_le_max (one ▸ (right _).ge) ?_)⟩)
  · grw [(bound _).2, ← drift_le K le, drift, ← norm_le_insert']
  have := (left 0).1.1
  grw [(left _).ge, ← le_of_max_le_right le, radius, one, mul_one]

theorem exists_compare [NeZero n] : ∃ C : ℕ, ∀ R ≥ 2, ∀ a γ (x : Point k), Sized R a → IsUnit γ.det → drift K (move a γ x) ≤ 5⁻¹ →
    Alike (R ^ C) (radius K (move a γ x)) (Thom.rho x) ∧ Sized (R ^ C) (of x.1 * γ) := by
  obtain ⟨B, pB, sized⟩ := exists_sized K
  obtain ⟨⟨A₁, left⟩, A₂, right⟩ := And.intro (alike_left K) (alike_right K)
  obtain ⟨A₃, length⟩ := exists_alike (WithLp.linearEquiv 2 ℝ (Vec k)).symm.toLinearMap (by simp)
  obtain ⟨C, hC⟩ := pol fun R => A₁ * (k * (k * (R * (B * 2)))) * A₃ * (A₂ * (k * R) * A₃) + k * (R * (B * 2))
  refine ⟨C, fun R two a γ x s u near => ?_⟩
  have t := s.inv.mul ((sized _ (isUnit_of_drift K near).unit rfl).mono (mul_le_mul_of_nonneg_left (Tests.Global.size_le (near.trans (by norm_num))) pB))
  rw [Exact.move_fst, mul_assoc a, Matrix.nonsing_inv_mul_cancel_left _ _ s.unit] at t
  have pos : 0 ≤ k * (R * (B * 2)) := by positivity
  have β := alike_mulVec (a := (of x.1 * γ)ᵀ) ⟨by rw [Matrix.det_transpose]; exact t.unit, fun _ _ => t.le .., fun _ _ => by rw [← Matrix.transpose_nonsing_inv]; exact t.ge ..⟩
    pos (x.2.2 ᵥ* (of x.1)⁻¹)
  rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul_cancel_left (of x.1) _ (det_ne K near).isUnit] at β
  have h := (((left _).trans β).trans (length _).symm).mul (((right _).trans (alike_mulVec s (by positivity) x.2.1)).trans (length _).symm)
  have le := (le_add_of_nonneg_right pos).trans (hC R two)
  rw [rho_eq, beta_eq, Near.Copy.len_eq_norm, Near.Copy.len_eq_norm]
  exact ⟨⟨⟨by positivity, h.1.2⟩, h.le.trans (mul_le_mul_of_nonneg_right le h.1.2.2), h.ge.trans (mul_le_mul_of_nonneg_right le h.1.2.1)⟩,
    t.mono ((le_add_of_nonneg_left h.1.1).trans (hC R two))⟩

theorem eventually_small [NeZero n] (p : 0 < r) : ∀ᶠ ε : ℝ in 𝓝[>] 0, n * ε ≤ 10⁻¹ ∧ ∀ x, gap K x ≤ ε → ‖yAt x‖ < r := by
  obtain ⟨⟨C, h⟩, B, two, s⟩ := And.intro (exists_compare K) (Exact.exists_sized (n := k) (h := 1) (by simp))
  have small (c : ℝ) {r} (p : 0 < r) := (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).eventually_le_const p
  filter_upwards [small n (r := 10⁻¹) (by simp), small (k * B ^ C) (half_pos p)] with ε a b
  refine ⟨a, fun x l => ?_⟩
  have h := h B two 1 1 x s (by simp)
  rw [show move 1 1 x = x by simp [move]] at h
  grw [Thom.yAt_le, (h (((drift_le K l).trans a).trans (by norm_num))).1.ge, le_of_max_le_right l]; linarith

abbrev Basis (k : ℕ) := GL (Fin k) GaussianInt

def intBasis : Basis k →* GL (Fin n) ℤ := Units.map (Polar.toInt K : Matrix (Fin k) (Fin k) GaussianInt →* _)

theorem intGL_basis (γ : Basis k) : (Tests.Global.intCastGL ℝ (intBasis K γ)).1 = toReal K (complex γ.1) := Polar.over_real K _

theorem basis_unique [NeZero n] {γ δ : Basis k} (h : drift K (move a (complex γ.1) x) ≤ 5⁻¹) (l : drift K (move a (complex δ.1) x) ≤ 5⁻¹) : γ = δ := by
  have u := isUnit_of_drift K h
  rw [Exact.move_fst, map_mul] at u
  rw [drift, Exact.move_fst, map_mul, ← intGL_basis] at h l
  have e : Polar.toInt K γ.1 = Polar.toInt K δ.1 := congrArg Units.val (Tests.Global.eq_of_near (g := (isUnit_of_mul_isUnit_left u).unit) h l)
  exact Units.ext (Matrix.ext_iff_mulVec.2 (K.f.surjective.forall.2 fun v => by rw [← Polar.f_toInt, e, Polar.f_toInt]))

theorem eventually_basis (u : IsUnit a.det) (ne : detAt x ≠ 0) : ∀ᶠ y in 𝓝 x, ∀ γ, drift K (move a γ y) ≤ 10⁻¹ → drift K (move a γ x) < 5⁻¹ := by
  have unit {x : Point k} (ne : detAt x ≠ 0) : IsUnit (a * of x.1).det := by rw [Matrix.det_mul]; exact u.mul ne.isUnit
  have c : ContinuousAt (fun y : Point k => (a * of y.1)⁻¹) x := (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (unit ne).unit)).tendsto.comp
    (continuous_const.matrix_mul (B := fun x : Point k => of x.1) continuous_fst).continuousAt
  have c : ContinuousAt (fun y : Point k => ‖toReal K (a * of x.1 * (a * of y.1)⁻¹) - 1‖) x :=
    (((continuous_toReal K).continuousAt.comp (continuousAt_const.mul c)).sub continuousAt_const).norm
  filter_upwards [c.eventually_le_const (u := 20⁻¹) (by simp only [Matrix.mul_nonsing_inv _ (unit ne)]; simp),
    Polar.continuous_det.continuousAt.eventually_ne ne] with y h z γ l
  rw [drift, Exact.move_fst] at l ⊢
  rw [← Matrix.nonsing_inv_mul_cancel_left _ γ (unit z), ← mul_assoc, map_mul]
  grw [Tests.Global.norm_mul_sub, h, l]; norm_num

variable (k) in
theorem exists_reduce (three : 3 ≤ N) : ∃ B, ∀ γ : Basis k, ∃ δ ∈ Polar.congruence k N, ∃ c, Sized B c ∧ δ.1 = complex γ.1 * c := by
  have : NeZero N := ⟨by omega⟩
  let q (γ : Basis k) (i j) : ZMod N × ZMod N := ((γ.1 i j).re, (γ.1 i j).im)
  refine (eventually_all.2 fun r => let ⟨B, _, s⟩ := Exact.exists_sized (isUnit_complex (Function.invFun q r)⁻¹.isUnit)
    (eventually_ge_atTop B).mono fun _ => s.mono).exists.imp fun B s γ => ?_
  have s := s (q γ); have e := Function.invFun_eq (f := q) ⟨γ, rfl⟩
  generalize Function.invFun q (q γ) = δ at s e
  have d i j : ((N : ℤ) : GaussianInt) ∣ γ.1 i j - δ.1 i j := (Zsqrtd.intCast_dvd ..).2 (by
    simpa only [q, Prod.ext_iff, ZMod.intCast_eq_intCast_iff_dvd_sub, Zsqrtd.re_sub, Zsqrtd.im_sub] using congrFun₂ e i j)
  choose X d using d
  have e : (γ * δ⁻¹).1 = 1 + N • (of X * δ⁻¹.1) := by
    rw [Units.val_mul, show γ.1 = δ.1 + N • of X from Matrix.ext fun i j => by simpa using eq_add_of_sub_eq' (d i j), add_mul, δ.mul_inv, smul_mul_assoc]
  exact ⟨⟨_, Polar.det_complex.2 (Polar.det_eq_one three (e ▸ Units.isUnit _))⟩, ⟨_, rfl⟩, _, s, (congrArg complex e).symm.trans (map_mul ..)⟩

def label (a γ : Matrix (Fin k) (Fin k) ℂ) : Mat k →L[ℝ] Label n := Near.Copy.columnsL.toContinuousLinearMap ∘L
  ((toReal K).toLinearMap ∘ₗ .mulRight ℝ γ ∘ₗ .mulLeft ℝ a ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap).toContinuousLinearMap

theorem label_apply : label K a γ x.1 = columns (toReal K (of (move a γ x).1)) := rfl

theorem exists_two : ∃ C : ℕ, ∀ R ≥ 2, ∀ {a γ} {x : Point k} {w}, Sized R a → Sized R (of x.1 * γ) → Norm.Bounds R x → Near.Copy.IsGentle w 1 →
    Norm.Two (w ∘ label K a γ) x.1 (R ^ C) := by
  obtain ⟨B, pB, bound⟩ := exists_bound K
  obtain ⟨A, pA, cols⟩ := (Near.Copy.columnsL (n := n)).toContinuousLinearMap.bound
  refine (pol fun R => 1 * (1 + A * (B * (k * (k * R * (k * (R * R)))))) ^ 2).imp fun C hC R two a γ x w s t b gentle i l => ?_
  refine (Near.Copy.two_comp gentle.smooth (gentle.two _) (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_of_le zero_le_one ?_) i l).trans (hC R two)
  have e := Polar.norm_mul_entry b.inv t.le
  rw [Matrix.nonsing_inv_mul_cancel_left (of x.1) _ b.det.isUnit] at e
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => (cols (toReal K (of (of.symm (a * of g * γ))))).trans ?_
  have := Polar.norm_mul_entry (Polar.norm_mul_entry (γ := of g) s.le fun i j => (norm_le_pi_norm _ j).trans (norm_le_pi_norm g i)) e
  grw [(bound _).1, (pi_norm_le_iff_of_nonneg (x := of.symm (a * of g * γ)) ?_).2 fun i => (pi_norm_le_iff_of_nonneg ?_).2 (this i)]
  · linarith
  all_goals positivity

end

end FormsAsCovers.Infinity.True.Tubes
