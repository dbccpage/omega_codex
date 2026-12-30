import Gln.GaussianModel.Arakelov.Hodge.ChernForms.SumsAndTwists
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.InducedMaps
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Kunneth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties Matrix Finset Hodge.Form
open Ext (ι pair)
open scoped ContDiff
variable {S : Blocks} {α : Ambient S} {f g : AmbientAffineSpace S → ℂ} {x : AmbientAffineSpace S}

theorem Basic.d_null (b : Basic α) (z : res α = 0) : res (d α) = 0 := by
  obtain ⟨β, h : Basic β, e : res β = _⟩ := b.d_mem
  refine e.symm.trans ((res_eq (β := 0)).2 fun x m l t => ?_)
  obtain ⟨s, n, u⟩ := exists_unit m.1
  have k := torus_mem n m
  have tan (v) (h : v ∈ l) : ∃ c : ℝ → AmbientAffineSpace S, c 0 = torus s x ∧ HasDerivAt c (torus s v) 0 ∧ ∀ᶠ s in 𝓝 0, c s ∈ locus S :=
    let ⟨c, e, d, h⟩ := Current.exists_curve m (t v h)
    ⟨torus s ∘ c, congrArg _ e, ((torus s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt _ d, h.mono fun _ => torus_mem n⟩
  have : pair (l.map (torus s)) (β (torus s x)) = pair l (β x) := by simpa [show torus 0 x = 0 by ext; simp] using h.invariant (x := x) (v := l.get) n 0
  rw [← this]
  generalize torus s x = x at *
  obtain ⟨ρ, an, near⟩ := Locus.Manifold.out (Y := S.locus) ⟨x, k, fun i => (Current.square_blocks ..).trans (Complex.ofReal_eq_one.1 ((square_eq i).symm.trans (u i)))⟩
  have c : Current.Chart ρ x := ⟨an, near.mono fun _ h => h.1⟩
  have zero := (d_pull c.smooth (b.smooth c.mem)).symm.trans ((d_congr (c.eventually.mono fun y h => (h.pull_eq (β := 0) z).trans (map_zero (Ext.map _)))).trans (d_const 0))
  rw [res_eq.1 e x k _ (List.forall_mem_map.2 fun v m f i => ?_)]
  · have := congr(pair (l.map (torus s)) $zero)
    rwa [pull_apply, Ext.pair_map, near.self_of_nhds.2 k, List.map_map, List.map_congr_left (g := torus s), map_zero, ← map_zero (pair l)] at this
    intro v m
    obtain ⟨γ, rfl, d, h⟩ := tan v m
    exact (c.smooth.diff.hasFDerivAt.comp_hasDerivAt _ d).unique (d.congr_of_eventuallyEq (h.mp ((d.continuousAt.eventually near).mono fun _ => And.right)))
  obtain ⟨γ, rfl, d, h⟩ := tan v m
  exact ((((contDiff_eval f).differentiable (by simp) _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt _ d).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq (h.mono fun _ m => m.2 f i))

variable (S) in
theorem exists_calculus : ∃ C : Calculus (basic S), (∀ a, (C.par a).1 = scale (-1) a.1) ∧ ∀ {α} (h : Basic α), C.d ⟨_, h.mem⟩ = ⟨_, h.d_mem⟩ := by
  obtain ⟨D, e⟩ : ∃ D : basic S → basic S, ∀ {α} (h : Basic α), D ⟨_, h.mem⟩ = ⟨_, h.d_mem⟩ := ⟨fun a => ⟨_, Basic.d_mem a.2.choose_spec.1⟩, fun {α} h => by
    obtain ⟨k : Basic _, e : res _ = _⟩ := h.mem.choose_spec
    have := (k.add (h.smul (-1))).d_null (by simp [e])
    rw [k.d_add (h.smul _), d_smul] at this; simpa [add_neg_eq_zero] using this⟩
  have all {P : basic S → Prop} (h : ∀ α (b : Basic α), P ⟨_, b.mem⟩) : ∀ a, P a := by rintro ⟨_, α, b, rfl⟩; exact h α b
  let par : basic S →ₐ[ℂ] basic S := ((scale (-1)).comp (basic S).val).codRestrict _ (all fun _ b => b.par.mem)
  have add : ∀ a b, D (a + b) = D a + D b := all fun _ a => all fun _ b => (e (a.add b)).trans (by rw [e a, e b]; exact Subtype.ext (a.d_add b))
  have mul : ∀ a b, D (a * b) = D a * b + par a * D b := all fun _ a => all fun _ b => (e (a.mul b)).trans (by rw [e a, e b]; exact Subtype.ext (a.d_mul b))
  have odd : ∀ a, par (D a) = -D (par a) := all fun α a => by
    rw [e a, show D (par _) = _ from e a.par]
    exact Subtype.ext ((res_congr (α := fun x => Ext.scale (-1) (d α x)) fun x m => by simpa using scale_d (a.smooth m).diff (-1)).trans (map_neg res (d _)))
  let L : basic S →ₗ[ℂ] basic S := ⟨⟨D, add⟩, fun c => all fun _ a => (e (a.smul c)).trans (by ext; simp [e a, d_smul])⟩
  refine ⟨⟨L, par, mul, all fun α b => show D (D _) = 0 from ?_, odd⟩, fun _ => rfl, e⟩
  have two {f} (s : Smooth f) : D ⟨_, (Basic.df s).mem⟩ = 0 := (e (.df s)).trans (Subtype.ext ((res_congr fun _ m => d_d (s.smooth m)).trans res.map_zero))
  induction b with
  | fn s => rw [e (.fn s), ← two s]; exact congrArg D (Subtype.ext (res_congr fun _ m => d_fn (s.smooth m).diff))
  | df s => rw [two s]; exact L.map_zero
  | add a b h k => change D (D (⟨_, a.mem⟩ + ⟨_, b.mem⟩)) = 0; rw [add, add, h, k, add_zero]
  | mul a b h k => change D (D (⟨_, a.mem⟩ * ⟨_, b.mem⟩)) = 0; rw [mul, add, mul, mul, h, k, odd]; simp

variable (S) in
def calculus := (exists_calculus S).choose

theorem par_val (a) : ((calculus S).par a).1 = scale (-1) a.1 := (exists_calculus S).choose_spec.1 a

theorem Basic.d_val (h : Basic α) {a : basic S} (e : res α = a) : ((calculus S).d a).1 = res (d α) := by
  obtain rfl : a = ⟨_, h.mem⟩ := Subtype.ext e.symm
  exact congrArg Subtype.val ((exists_calculus S).choose_spec.2 h)

theorem d_exact (a) : ((calculus S).d a).1 ∈ exact S := a.2.imp fun _ h => ⟨h.1, (Basic.d_val h.1 h.2).symm⟩

instance : (calculus S).Super := by
  have (a b : Form S) : a * b + a * b + scale (-1) b * scale (-1) a = b * a + scale (-1) b * a + b * scale (-1) a := by
    induction a; induction b; simp only [scale_res, ← map_mul res, ← map_add res]; exact congrArg res (funext fun _ => Ext.swap ..)
  refine ⟨fun {x} y e => Subtype.ext ?_, fun {x y} e f => Subtype.ext ?_⟩ <;> specialize this x y
  · rw [← par_val x, e] at this; push_cast; linear_combination (norm := module) (2⁻¹ : ℂ) • this
  · simp [← par_val, e, f] at this ⊢; linear_combination (norm := module) (2⁻¹ : ℂ) • this

open Classical in
def lift (f : AmbientAffineSpace S → ℂ) : basic S := if h : Smooth f then ⟨_, (Basic.fn h).mem⟩ else 0

theorem Smooth.lift_val (h : Smooth f) : (lift f).1 = res (fn f) := by simp [lift, h]

theorem Smooth.d_lift (h : Smooth f) : ((calculus S).d (lift f)).1 = df f := ((Basic.fn h).d_val h.lift_val.symm).trans (res_congr fun _ m => d_fn (h.smooth m).diff)

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] {M M' : AmbientAffineSpace S → Matrix I J ℂ} {N : AmbientAffineSpace S → Matrix J K ℂ} {p : AmbientAffineSpace S → Matrix I I ℂ}

def HasSmoothEntries (M : AmbientAffineSpace S → Matrix I J ℂ) : Prop := ∀ i j, Smooth (M · i j)

def lifts (M : AmbientAffineSpace S → Matrix I J ℂ) : Matrix I J (basic S) := .of fun i j => lift (M · i j)

theorem even_lifts : (calculus S).Even (lifts M) := fun i j => by by_cases h : Smooth (M · i j) <;> ext <;> simp [par_val, lifts, lift, h]

theorem HasSmoothEntries.mul (a : HasSmoothEntries M) (b : HasSmoothEntries N) : HasSmoothEntries fun x => M x * N x := fun i k => by
  have : Smooth _ := sum_mem (S := smooths S) (t := univ) fun j _ => (a i j).mul (b j k)
  rwa [Finset.sum_fn] at this

theorem HasSmoothEntries.lifts_mul {P} (a : HasSmoothEntries M) (b : HasSmoothEntries N) (c : HasSmoothEntries P) (e : ∀ x ∈ locus S, M x * N x = P x) : lifts M * lifts N = lifts P := by
  ext; simp only [mul_apply, lifts, of_apply]; push_cast
  simp only [(a _ _).lift_val, (b _ _).lift_val, (c _ _).lift_val, ← map_mul, ← map_sum]
  exact res_congr fun x m => by rw [fn_apply, fn_apply, ← e x m]; simp [mul_apply]

def chern (k : ℕ) (p : AmbientAffineSpace S → Matrix I I ℂ) : Form S := (calculus S).ch k (lifts p)

theorem HasSmoothEntries.closed (a : HasSmoothEntries p) (i : ∀ x ∈ locus S, p x * p x = p x) (k) : chern k p ∈ closed S :=
  ((calculus S).ch k (lifts p)).2.imp fun _ h => ⟨⟨h.1, (Basic.d_val h.1 h.2).symm.trans (congrArg Subtype.val (Calculus.d_chernForm k even_lifts (a.lifts_mul a a i)))⟩, h.2⟩

theorem HasSmoothEntries.type (a : HasSmoothEntries p) (i : ∀ x ∈ locus S, p x * p x = p x) (herm : ∀ x ∈ locus S, (p x).IsHermitian)
    (hol : ∀ i j, Differentiable ℂ (M · i j)) (e : ∀ x ∈ locus S, p x * M x = M x ∧ ∃ N : Matrix J I ℂ, M x * N = p x) (k) : chern k p ∈ type S k k := by
  have one (i j) : ∑ l, df (p · i l) * res (fn (p · l j)) ∈ Hodge.type S 1 0 := by
    rw [show ∑ l, df (p · i l) * res (fn (p · l j)) = res fun x => ι (∑ l, p x l j • fderiv ℝ (p · i l) x) by
      simp only [df, ← map_mul res, ← map_sum res]; congr 1; ext; simp [fn_apply]]
    refine mem_type.2 fun z => ?_
    simp only [scale_res, Ext.scale, Ext.map_ι, ← map_smul res, Pi.smul_def, ← map_smul ι]
    refine res_ι fun x m v t => ?_
    obtain ⟨N, r⟩ := (e x m).2
    have d (i j) := (hol i j x).hasFDerivAt.restrictScalars ℝ
    have key (v) (t : v ∈ tangent S x) : ∑ l, p x l j * fderiv ℝ (p · i l) x v = ∑ n, (fderiv ℂ (M · i n) x - ∑ l, p x i l • fderiv ℂ (M · l n) x) v * N n j := by
      conv_lhs => simp only [← r, mul_apply, sum_mul, mul_right_comm _ (N _ _)]
      refine sum_comm.trans (sum_congr rfl fun n _ => (sum_mul ..).symm.trans (congrArg (· * _) ?_))
      have s := HasFDerivAt.fun_sum (u := univ) fun l _ => ((a i l).smooth m).diff.hasFDerivAt.mul (d l n)
      have := fderiv_tangent s.differentiableAt (d i n).differentiableAt m t (.of_forall fun y m => congrFun₂ (e y m).1 i n)
      rw [s.fderiv, (d i n).fderiv] at this; simpa [sum_add_distrib, eq_sub_iff_add_eq'] using this
    simp [key v t, key (z • v) fun f m => by simp [t f m], mul_sum, mul_assoc, -_root_.sub_apply]
  have two (i j) : ∑ l, res (fn (p · i l)) * df (p · l j) ∈ Hodge.type S 0 1 := by
    convert bar_type (one j i)
    refine (sum_congr rfl fun l _ => ?_).trans (map_sum ..).symm
    have c (i j) := (a i j).congr ((a j i).comp Complex.conjCLE.toContinuousLinearMap) fun x m => ((herm x m).apply i j).symm
    rw [(fn_comm _).eq, (c i l).1, (c l j).2, bar_mul, df, df, bar_res, bar_res]
    congr 2 <;> ext x
    · rw [Ext.bar_ι, ← ContinuousLinearEquiv.comp_fderiv]; rfl
    · simp [fn_apply]
  have mul {p q p' q'} {A B : Matrix I I (basic S)} (a : ∀ i j, (A i j).1 ∈ Hodge.type S p q) (b : ∀ i j, (B i j).1 ∈ Hodge.type S p' q') (i j) :
      ((A * B) i j).1 ∈ Hodge.type S (p + p') (q + q') := by rw [mul_apply]; push_cast; exact sum_mem fun l _ => type_mul (a i l) (b l j)
  suffices ∀ i j, ((lifts p * ((calculus S).matrix I).curvature₂ (lifts p) ^ k) i j).1 ∈ Hodge.type S k k by
    rw [chern, Calculus.ch, trace]; push_cast; exact sum_mem fun l _ => this l l
  induction k with
  | zero => simp [lifts, (a _ _).lift_val, mem_type]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    refine mul ih ?_
    rw [← Calculus.curvature_mul_idempotent even_lifts.par (a.lifts_mul a a i), Calculus.curvature₂, mul_assoc]
    exact mul (p := 0) (q := 1) (p' := 1) (q' := 0) (by simpa [mul_apply, lifts, (a _ _).lift_val, (a _ _).d_lift] using two) (by simpa [mul_apply, lifts, (a _ _).lift_val, (a _ _).d_lift] using one)

def plane (i : S.ι) (x : AmbientAffineSpace S) : Matrix (S.factor i).Var (S.factor i).Var ℂ := .of fun a b => entry i b a x

theorem hasSmoothEntries_plane (i : S.ι) : HasSmoothEntries (plane i) := fun _ _ => smooth_entry ..

theorem plane_mul (i : S.ι) (x) (m : x ∈ locus S) : plane i x * plane i x = plane i x := by
  ext a b
  refine .trans ?_ (mul_inv_cancel_right₀ (square_ne m.1 i) _)
  rw [square.eq_1 x i, mul_sum, sum_mul]; rw [mul_apply]; exact sum_congr rfl fun _ _ => by simp [plane, entry, square]; ring

theorem trace_plane (i : S.ι) : (lifts (plane i)).trace = 1 := by
  ext; simp only [trace, diag_apply, lifts, of_apply]; push_cast
  simp only [(hasSmoothEntries_plane i _ _).lift_val, ← map_sum]
  exact res_congr (β := 1) fun x m => by rw [fn_apply, Finset.sum_apply, show ∑ c, plane i x c c = 1 from (sum_mul ..).symm.trans (mul_inv_cancel₀ (square_ne m.1 i))]; simp

theorem curvature_plane_eq_mul_fubini (i : S.ι) (a b) : (Complex.I / (2 * Real.pi)) • (((calculus S).matrix _).curvature₂ (lifts (plane i)) a b).1 = res (fn (plane i · a b)) * fubini i := by
  simp only [Calculus.curvature₂, mul_apply, Calculus.matrix_d, lifts, of_apply]; push_cast
  simp only [(hasSmoothEntries_plane i _ _).lift_val, (hasSmoothEntries_plane i _ _).d_lift]
  have zero (f) : res (fn f) ∈ ofDegree S 0 := by simp [mem_ofDegree]
  have one (f) : df f ∈ ofDegree S 1 := res_ofDegree fun _ _ => ι_degree _
  refine ext_values (n := 0 + 1 + 1) (Submodule.smul_mem _ _ (sum_mem fun _ _ => mul_ofDegree (sum_mem fun _ _ => mul_ofDegree (zero _) (one _)) (one _)))
    (mul_ofDegree (m := 0) (n := 2) (zero _) (fubini_spec i).1) fun x v t => ?_
  have mul (f a) : t.value (res (fn f) * a) = f x * t.value a := by induction a; rw [← map_mul, t.value_res, t.value_res]; simp [fn_apply]
  have two (f g) : t.value (df f * df g) = fderiv ℝ f x (v 0) * fderiv ℝ g x (v 1) - fderiv ℝ f x (v 1) * fderiv ℝ g x (v 0) := by
    rw [df, df, ← map_mul, t.value_res]; simp [show ∀ w (v : AmbientAffineSpace S), Ext.const (Ext.contract v (ι w)) = w v from pair_ι]
  have nz := square_ne t.1.1 i
  let O (u v : AmbientAffineSpace S) : Matrix _ _ ℂ := .of fun a b => conj (u ⟨i, a⟩) * v ⟨i, b⟩
  have prod (u v u' v') : O u v * O u' v' = herm i u' v • O u v' := by ext; simp [O, mul_apply, herm, sum_mul]; congr! 1; ring
  let D (v) := (square x i)⁻¹ • (O v x + O x v) - ((herm i v x + herm i x v) / square x i ^ 2) • O x x
  have der (a b v) : fderiv ℝ (plane i · a b) x v = D v a b := by
    have c (a b) := (hasFDerivAt_apply (𝕜 := ℝ) ⟨i, a⟩ x).mul (hasFDerivAt_apply (𝕜 := ℝ) ⟨i, b⟩ x).star
    have : HasFDerivAt (plane i · a b) _ x := (c b a).mul ((hasDerivAt_inv nz).comp_hasFDerivAt (f := (square · i)) x (.fun_sum fun j _ => c j j))
    rw [this.fderiv]; simp [D, O, herm, sum_add_distrib, mul_comm (x _)]; ring
  have key : plane i x * D (v 0) * D (v 1) - plane i x * D (v 1) * D (v 0) = (metric i x (v 1) (v 0) - metric i x (v 0) (v 1)) • plane i x := by
    rw [show plane i x = (square x i)⁻¹ • O x x by ext; simp [plane, entry, O]; ring]
    simp only [D, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, prod, metric, herm_self]
    match_scalars <;> field_simp <;> ring
  rw [mul, (fubini_spec i).2, map_smul, mul_left_comm, mul_comm (plane ..)]
  refine congrArg _ (.trans ?_ (congrFun₂ key a b))
  simp only [sum_mul, map_sum, mul_assoc, mul, two, der, Matrix.sub_apply, mul_apply, mul_sub, sum_sub_distrib, mul_sum]
  exact congrArg₂ _ sum_comm sum_comm

theorem chern_plane (i : S.ι) : (Complex.I / (2 * Real.pi)) • chern 1 (plane i) = fubini i := by
  rw [chern, Calculus.chernForm_succ _ ((hasSmoothEntries_plane i).lifts_mul (hasSmoothEntries_plane i) (hasSmoothEntries_plane i) (plane_mul i)), pow_one, trace]; push_cast
  simp only [smul_sum, diag_apply, curvature_plane_eq_mul_fubini]
  simpa [trace, lifts, (hasSmoothEntries_plane i _ _).lift_val, sum_mul] using congr($(trace_plane i).1 * fubini i)

theorem pure_fubini (i : S.ι) : fubini i ∈ closed S ∧ fubini i ∈ type S 1 1 :=
  ⟨chern_plane i ▸ Subalgebra.smul_mem _ ((hasSmoothEntries_plane i).closed (plane_mul i) 1) _, mem_type.2 fun z =>
    ext_values (by rw [mem_ofDegree, scale_scale, mul_comm, ← scale_scale, mem_ofDegree.1 (fubini_spec i).1, map_smul]) (Submodule.smul_mem _ _ (fubini_spec i).1) fun x v t => by
      obtain ⟨s, e⟩ := t.value_scale z
      have l (u v) : herm i (z • u) v = conj z * herm i u v ∧ herm i u (z • v) = z * herm i u v := by simp [herm, mul_sum, mul_assoc, mul_left_comm]
      simp only [e, map_smul, (fubini_spec i).2, metric, Pi.smul_apply, l, smul_eq_mul]; ring⟩

end Arakelov.Hodge
