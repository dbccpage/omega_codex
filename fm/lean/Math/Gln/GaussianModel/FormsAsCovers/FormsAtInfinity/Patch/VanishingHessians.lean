import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.HessianProducts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Filter Topology Complex Matrix
open Newton hiding mul
open _root_.FormsAsCovers.Infinity.Norm (der hessianMatrix curl der_add der_mul der_const contDiff_der hessianMatrix_mul conj_der)
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {x : Point n} {h k w σ w' σ' : Point n → ℂ} {v v' : ℂ} {d d' : Bool → Idx n → ℂ} {H H' : Idx n → Idx n → ℂ}

theorem der_congr (e : h =ᶠ[𝓝 x] k) (s a) : der s a h =ᶠ[𝓝 x] der s a k :=
  (e.fderiv (𝕜 := ℝ)).mono fun y e => by simp only [der, wirtingerDeriv, e]

def Jet (x : Point n) (h : Point n → ℂ) (v : ℂ) (d : Bool → Idx n → ℂ) (H : Idx n → Idx n → ℂ) : Prop :=
  ∃ k, ContDiff ℝ ∞ k ∧ h =ᶠ[𝓝 x] k ∧ k x = v ∧ (∀ s a, der s a k x = d s a) ∧ ∀ a b, hessianMatrix k x a b = H a b

namespace Jet

theorem const (c : ℂ) : Jet x (fun _ => c) c 0 0 := ⟨_, contDiff_const, .rfl, rfl, by simp, by simp [curl]⟩

theorem congr (j : Jet x h v d H) (e : ∀ y, h y = k y) (ev : v = v') (ed : ∀ s a, d s a = d' s a) (eH : ∀ a b, H a b = H' a b) :
    Jet x k v' d' H' := funext e ▸ ev ▸ funext₂ ed ▸ funext₂ eH ▸ j

theorem add : Jet x h v d H → Jet x k v' d' H' → Jet x (fun y => h y + k y) (v + v') (d + d') (H + H')
  | ⟨_, f, e, a, b, c⟩, ⟨_, g, e', a', b', c'⟩ => ⟨_, f.add g, e.add e', by simp [a, a'], by simp [der_add f g, b, b'], fun _ _ => by
    simp only [Pi.add_apply, ← c, ← c', curl, der_add f g, der_add (contDiff_der f _ _) (contDiff_der g _ _)]; ring⟩

theorem mul : Jet x h v d H → Jet x k v' d' H' → Jet x (fun y => h y * k y) (v * v') (fun s a => v * d' s a + d s a * v')
    fun a b => v * H' a b + v' * H a b + (d false a * d' true b - d false b * d' true a) + (d' false a * d true b - d' false b * d true a)
  | ⟨_, f, e, a, b, c⟩, ⟨_, g, e', a', b', c'⟩ => ⟨_, f.mul g, e.mul e', by simp [a, a'], by simp [der_mul f g, a, a', b, b'],
    fun _ _ => by simp [hessianMatrix_mul f g, Norm.cross, a, a', b, b', c, c']⟩

theorem unique : Jet x h v d H → Jet x k v' d' H' → h =ᶠ[𝓝 x] k → v = v' ∧ (∀ s a, d s a = d' s a) ∧ ∀ a b, H a b = H' a b
  | ⟨_, _, e, a, b, c⟩, ⟨_, _, e', a', b', c'⟩, l => by
    have l := (e.symm.trans l).trans e'
    simp only [← a, ← a', ← b, ← b', ← c, ← c', curl, l.eq_of_nhds, (der_congr l _ _).eq_of_nhds,
      (der_congr (der_congr l _ _) _ _).eq_of_nhds, implies_true, and_self]

theorem inv (j : Jet x h v d H) (ne : v ≠ 0) : Jet x (fun y => (h y)⁻¹) v⁻¹ (fun s a => -d s a / v ^ 2)
    fun a b => 2 * (d false a * d true b - d false b * d true a) / v ^ 3 - H a b / v ^ 2 := by
  obtain ⟨k, f, e, a, -⟩ := id j
  have sq : ContDiff ℝ ∞ fun y => ‖k y‖ ^ 2 := f.norm_sq ℝ
  have pv : 0 < ‖v‖ ^ 2 := by positivity
  have J : Jet x (fun y => (h y)⁻¹) _ _ _ := ⟨fun y => (‖k y‖ ^ 2 + expNegInvGlue (‖v‖ ^ 2 / 2 - ‖k y‖ ^ 2))⁻¹ • conj (k y),
    ((sq.add (expNegInvGlue.contDiff.comp (contDiff_const.sub sq))).inv fun y => ne_of_gt <| by
      obtain z | z := eq_or_ne (k y) 0
      · simpa [z] using expNegInvGlue.pos_of_pos (half_pos pv)
      · exact add_pos_of_pos_of_nonneg (by positivity) (expNegInvGlue.nonneg _)).smul (conjCLE.contDiff.comp f), by
      filter_upwards [e, (sq.continuous.tendsto x).eventually_const_le (u := ‖v‖ ^ 2 / 2) (by rw [a]; linarith)] with y e l
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 l), e, Complex.inv_def, Complex.sq_norm]; simp [mul_comm],
    rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨v', d', H', J⟩ : ∃ v d H, Jet x (fun y => (h y)⁻¹) v d H := ⟨_, _, _, J⟩
  obtain ⟨e₁, e₂, e₃⟩ := (j.mul J).unique (const 1) (by
    filter_upwards [e, f.continuous.continuousAt.eventually_ne (a.trans_ne ne)] with y e l using mul_inv_cancel₀ (e ▸ l))
  obtain rfl := eq_inv_of_mul_eq_one_right e₁
  replace e₂ (s a) : d' s a = -d s a / v ^ 2 := by have := e₂ s a; simp at this; field_simp at this ⊢; linear_combination this
  refine J.congr (fun _ => rfl) rfl e₂ fun a b => ?_
  have := e₃ a b
  simp only [e₂, Pi.zero_apply] at this
  field_simp at this ⊢; linear_combination this

end Jet

def FlatAt (x : Point n) (f : Point n → ℝ) : Prop := ∃ v d, Jet x (fun y => f y) v d 0

theorem FlatAt.out {f : Point n → ℝ} (j : FlatAt x f) : ContDiffAt ℝ 2 f x ∧ hessian (fun y => (f y : ℂ)) x = 0 := by
  obtain ⟨-, -, k, s, e, -, -, z⟩ := j
  refine ⟨((reCLM.contDiff.comp s).of_le (by norm_cast)).contDiffAt.congr_of_eventuallyEq (e.fun_comp re), ?_⟩
  refine .trans ?_ ((Norm.hessian_eq s x).trans (by rw [funext₂ z]; simp [Norm.by₂]))
  simp only [hessian, Norm.D₁_eq, Norm.D₂_eq]
  exact (Norm.Dif_congr (Norm.Dif_congr (e.fun_comp (· • exteriorUnit)) _) _).eq_of_nhds

theorem jet_of_zero (f : ContDiff ℝ ∞ h) (s) (z : ∀ a y, der s a h y = 0) : Jet x h (h x) (der · · h x) 0 := by
  refine ⟨h, f, .rfl, rfl, fun _ _ => rfl, fun a b => ?_⟩
  replace z (a) := funext (z a)
  cases s
  · rw [← neg_neg (hessianMatrix h x a b), ← Norm.curl_swap f]; simp [curl, z]
  · simp [curl, z]

theorem der_conj (s) (a : Idx n) (h : Point n → ℂ) (x) :
    der s a (fun y => conj (h y)) x = Norm.sign s * Norm.sign a.isRight * conj (der (!s) a.swap h x) := by
  rw [conj_der]; cases s <;> cases a <;> simp [Norm.sign]

structure IsQuat (w σ : Point n → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  smooth' : ContDiff ℝ ∞ σ
  first (a x) : der false a w x = 0
  second (a x) : der true a σ x = 0
  same (a x) : der true a w x = -der false a σ x

namespace IsQuat

variable (q : IsQuat w σ)
include q

theorem smul (c : ℂ) : IsQuat (fun x => c * w x) fun x => c * σ x :=
  ⟨contDiff_const.mul q.1, contDiff_const.mul q.2, by simp [Norm.der_const_mul q.1, q.3], by simp [Norm.der_const_mul q.2, q.4],
    by simp [Norm.der_const_mul q.1, Norm.der_const_mul q.2, q.5]⟩

theorem jets (x : Point n) : ∃ X Y : Idx n → ℂ, Jet x w (w x) (fun s a => if s then -X a else 0) 0 ∧
    Jet x σ (σ x) (fun s a => if s then 0 else X a) 0 ∧ Jet x (fun y => conj (w y)) (conj (w x)) (fun s a => if s then 0 else Y a) 0 ∧
    Jet x (fun y => conj (σ y)) (conj (σ x)) (fun s a => if s then Y a else 0) 0 := by
  refine ⟨(der false · σ x), (der true · (fun y => conj (σ y)) x), (jet_of_zero q.1 _ q.3).congr (fun _ => rfl) rfl ?_ (by simp),
    (jet_of_zero q.2 _ q.4).congr (fun _ => rfl) rfl ?_ (by simp),
    (jet_of_zero (h := fun y => conj (w y)) (conjCLE.contDiff.comp q.1) true ?_).congr (fun _ => rfl) rfl ?_ (by simp),
    (jet_of_zero (h := fun y => conj (σ y)) (conjCLE.contDiff.comp q.2) false ?_).congr (fun _ => rfl) rfl ?_ (by simp)⟩ <;>
  simp [der_conj, q.3, q.4, q.5, Norm.sign]

theorem flat_product (q' : IsQuat w' σ') (x) : FlatAt x fun y => 2 * ((w y).re * (w' y).re) - (σ y * conj (σ' y)).re := by
  obtain ⟨X, Y, a, b, c, d⟩ := q.jets x
  obtain ⟨X', Y', a', b', c', d'⟩ := q'.jets x
  refine ⟨_, _, (((Jet.const 2⁻¹).mul ((a.add c).mul (a'.add c'))).add ((Jet.const (-2⁻¹)).mul ((b.mul d').add (d.mul b')))).congr
    (fun y => ?_) rfl (fun _ _ => rfl) fun _ _ => by simp; ring⟩
  push_cast; simp only [re_eq_add_conj, map_mul, conj_conj]; ring

theorem flat_ratio (q' : IsQuat w' σ') (ne : σ x ≠ 0) (k : ℕ) : FlatAt x fun y => ((σ' y / σ y) ^ k).re := by
  obtain ⟨X, Y, -, b, -, d⟩ := q.jets x
  obtain ⟨X', Y', -, b', -, d'⟩ := q'.jets x
  have pow {h v d H} (j : Jet x h v d H) (s) (z : ∀ a, d s a = 0) (z' : ∀ a b, H a b = 0) :
      ∃ v d, (∀ a, d s a = 0) ∧ Jet x (fun y => h y ^ k) v d 0 := by
    induction k with
    | zero => exact ⟨1, 0, by simp, by simpa using Jet.const 1⟩
    | succ k ih =>
      obtain ⟨v', d', e, J⟩ := ih
      exact ⟨_, _, by simp [z, e], (J.mul j).congr (fun _ => rfl) rfl (fun _ _ => rfl) (by cases s <;> simp [z, z', e])⟩
  obtain ⟨_, _, -, A⟩ := pow (b'.mul (b.inv ne)) true (by simp) (by simp)
  obtain ⟨_, _, -, B⟩ := pow (d'.mul (d.inv (by simpa))) false (by simp) (by simp)
  exact ⟨_, _, ((A.add B).mul (Jet.const 2⁻¹)).congr (fun y => by rw [re_eq_add_conj]; simp [div_eq_mul_inv]) rfl (fun _ _ => rfl) (by simp)⟩

theorem exists_rules (x : Point n) : ∃ J : (Point n → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop, (∀ c, J (fun _ => c) 0 0 0 0) ∧
    J (fun y => (w y).re) 1 0 0 0 ∧ J (fun y => (w y).im) 0 1 0 0 ∧ J (fun y => normSq (σ y)) 0 0 1 1 ∧
    (∀ {f g a b s L a' b' s' L'}, J f a b s L → J g a' b' s' L' → J (fun y => f y + g y) (a + a') (b + b') (s + s') (L + L')) ∧
    (∀ {f g a b s L a' b' s' L'}, J f a b s L → J g a' b' s' L' → J (fun y => f y * g y) (f x * a' + a * g x) (f x * b' + b * g x)
      (f x * s' + s * g x) (f x * L' + L * g x + (a * a' + b * b') / 2 + 2 * normSq (σ x) * s * s')) ∧
    (∀ {f a b s L}, J f a b s L → f x ≠ 0 → J (fun y => (f y)⁻¹) (-a / f x ^ 2) (-b / f x ^ 2) (-s / f x ^ 2)
      (((a ^ 2 + b ^ 2) / 2 + 2 * normSq (σ x) * s ^ 2) / f x ^ 3 - L / f x ^ 2)) ∧
    ∀ {f g a b s L}, J f a b s L → L = 0 → (∀ y, f y = g y) → FlatAt x g := by
  obtain ⟨X, Y, a, b, c, d⟩ := q.jets x
  refine ⟨fun f a b s L => Jet x (fun y => f y) (f x) (fun t i => if t then s * σ x * Y i - (a - I * b) / 2 * X i
      else s * conj (σ x) * X i + (a + I * b) / 2 * Y i) fun i j => L * (X i * Y j - X j * Y i),
    fun c => (Jet.const _).congr (fun _ => rfl) rfl (by simp) (by simp),
    ((a.add c).mul (.const 2⁻¹)).congr (fun _ => (re_eq_add_conj _).symm) (re_eq_add_conj _).symm (by simp [mul_comm]) (by simp), ?_,
    (b.mul d).congr (fun _ => mul_conj _) (mul_conj _) (by simp [mul_comm]) (by simp),
    fun j k => (j.add k).congr (by simp) (by simp) (fun t i => by cases t <;> simp <;> ring) fun _ _ => by simp; ring,
    fun j k => (j.mul k).congr (by simp) (by simp) (fun t i => by cases t <;> simp <;> ring) fun _ _ => ?_,
    fun j ne => (j.inv (by simpa)).congr (by simp) (by simp) (fun t i => by cases t <;> simp <;> ring) fun _ _ => ?_,
    fun j z e => ⟨_, _, j.congr (by simp [e]) rfl (fun _ _ => rfl) (by simp [z])⟩⟩
  · have e (z : ℂ) : -I / 2 * z + I / 2 * conj z = z.im := by simp [Complex.ext_iff]; constructor <;> ring
    exact (((Jet.const _).mul a).add ((Jet.const _).mul c)).congr (fun _ => e _) (e _) (fun t i => by cases t <;> simp) (by simp)
  all_goals
    simp [← mul_conj]; ring_nf; simp only [I_sq]; ring_nf

theorem flat_harmonic (x) : ∀ F ∈ ([fun a _ => a, fun a s => 2 * (a * a) - s, fun a s => a * (2 * (a * a) - 3 * s),
    fun a s => 8 * (a * (a * (a * a - 3 * s))) + 3 * (s * s)] : List (ℝ → ℝ → ℝ)), FlatAt x fun y => F (w y).re (normSq (σ y)) := by
  obtain ⟨J, C, a, -, s, add, mul, -, out⟩ := q.exists_rules x
  simp only [List.forall_mem_cons]
  exact ⟨out a rfl fun _ => rfl, out (add (mul (C 2) (mul a a)) (mul (C (-1)) s)) (by ring) fun _ => by ring,
    out (mul a (add (mul (C 2) (mul a a)) (mul (C (-3)) s))) (by ring) fun _ => by ring,
    out (add (mul (C 8) (mul a (mul a (add (mul a a) (mul (C (-3)) s))))) (mul (C 3) (mul s s))) (by ring) fun _ => by ring, by simp⟩

end IsQuat

def zonal : Bool → ℝ → ℝ → ℝ
  | false, A, B => (A - B) / (A + B) ^ 3
  | true, A, B => (A ^ 2 - 4 * A * B + B ^ 2) / (A + B) ^ 5

theorem IsQuat.flat_zonal (q : IsQuat w σ) (ne : normSq (w x) + normSq (σ x) ≠ 0) (j) :
    FlatAt x fun y => zonal j (normSq (w y)) (normSq (σ y)) := by
  obtain ⟨J, C, a, b, s, add, mul, inv, out⟩ := q.exists_rules x
  have A := add (mul a a) (mul b b)
  rw [normSq_apply] at ne
  have i := inv (add A s) ne
  have t := mul i (add A (mul (C (-1)) s))
  have ii := mul i i
  obtain ⟨N, e⟩ : ∃ N, (w x).re * (w x).re + (w x).im * (w x).im + normSq (σ x) = N := ⟨_, rfl⟩
  rw [e] at ne
  cases j
  · refine out (mul ii t) ?_ fun y => by simp only [zonal, ← normSq_apply, div_eq_mul_inv, ← inv_pow]; ring
    simp only [e]; rw [eq_sub_of_add_eq' e]; field_simp; ring
  · refine out (mul (mul i ii) (add (mul (C (3 / 2)) (mul t t)) (C (-2⁻¹)))) ?_ fun y => ?_
    · simp only [e]; rw [eq_sub_of_add_eq' e]; field_simp; ring
    simp only [zonal, ← normSq_apply]
    obtain z | z := eq_or_ne (normSq (w y) + normSq (σ y)) 0
    · simp [z]
    · field_simp; ring

theorem isQuat_of (hw : ContDiff ℂ ∞ w) (hσ : ContDiff ℂ ∞ σ) (L : (Fin n → Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (eσ : ∀ x, σ x = x.2.2 ⬝ᵥ L x.1 *ᵥ x.2.1) (only : ∀ g a b, w (g, a) = w (g, b))
    (rank : ∀ g u v y, w (g + fun i k => u i * v k, y) = w (g, y) + v ⬝ᵥ L g *ᵥ u) : IsQuat w σ := by
  have sw := hw.restrict_scalars ℝ
  have sσ := hσ.restrict_scalars ℝ
  have line (x : Point n) (a : Period n) : ∃ u : ℂ, ∀ t : ℂ, w (x + t • dir a) = w x + t • 0 ∧ σ (x + t • dir a) = σ x + t • u ∧
      w (x + t • slide x a) = w x + t • u ∧ σ (x + t • slide x a) = σ x + t • 0 := by
    obtain ⟨g, p, α⟩ := x
    have R (g g' u v) (e : ∀ i k, g' i k = g i k + u i * v k) : w (g', 0) = w (g, 0) + v ⬝ᵥ L g *ᵥ u := by
      rw [← rank, funext₂ e]; rfl
    obtain i | i := a
    · refine ⟨α ⬝ᵥ L g *ᵥ Pi.single i 1, fun t => ?_⟩
      simp only [dir, slide, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, eσ, only _ (_, _) 0]
      generalize (Pi.single i 1 : Fin n → ℂ) = e
      have a := R g (g + t • fun a b => e a * α b) (t • e) α (by simp [mul_assoc])
      have b := R g _ (t • e + p) α fun _ _ => rfl
      rw [R (g + t • fun a b => e a * α b) _ p α fun _ _ => by simp; ring] at b
      simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, true_and] at a b ⊢
      exact ⟨a, by linear_combination b - a⟩
    · refine ⟨Pi.single i 1 ⬝ᵥ L g *ᵥ p, fun t => ?_⟩
      simp only [dir, slide, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, eσ, only _ (_, _) 0]
      generalize (Pi.single i 1 : Fin n → ℂ) = e
      have a := R g (g + t • fun a b => p a * e b) p (t • e) (by simp [mul_left_comm])
      have b := R g _ p (t • e + α) fun _ _ => rfl
      rw [R (g + t • fun a b => p a * e b) _ p α fun _ _ => by simp; ring] at b
      simp only [add_dotProduct, smul_dotProduct, true_and] at a b ⊢
      exact ⟨a, by linear_combination b - a⟩
  choose u H using line
  have a (x a) := wirtinger_of_affine_on_line (Norm.diff sw) fun t => (H x a t).1
  have b (x a) := wirtinger_of_affine_on_line (Norm.diff sσ) fun t => (H x a t).2.1
  have c (x a) := wirtinger_of_affine_on_line (Norm.diff sw) fun t => (H x a t).2.2.1
  have d (x a) := wirtinger_of_affine_on_line (Norm.diff sσ) fun t => (H x a t).2.2.2
  refine ⟨sw, sσ, ?_, ?_, ?_⟩ <;> rintro (i | i) x <;> simp [der, Norm.vec, wirtinger_neg_right, a, b, c, d]

theorem isQuat_entry (i k : Fin n) : IsQuat (fun x : Point n => x.1 i k) fun x => x.2.1 i * x.2.2 k :=
  isQuat_of (by fun_prop) (by fun_prop) (fun _ => single k i 1) (by simp [single_mulVec_eq]) (by simp) (by simp [single_mulVec_eq])

def detSigma (x : Point n) : ℂ := x.2.2 ⬝ᵥ (of x.1).adjugate *ᵥ x.2.1

theorem det_add_rank_one (g : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : (g + vecMulVec u v).det = g.det + v ⬝ᵥ g.adjugate *ᵥ u := by
  have key (g : Matrix (Fin n) (Fin n) ℂ) (h : IsUnit g) : (g + vecMulVec u v).det = g.det + v ⬝ᵥ g.adjugate *ᵥ u := by
    rw [isUnit_iff_isUnit_det] at h
    have : g + vecMulVec u v = g * (1 + vecMulVec (g⁻¹ *ᵥ u) v) := by
      rw [mul_add, mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv _ h]; simp
    rw [this, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, Matrix.inv_def, smul_mulVec, dotProduct_smul]
    simp [mul_add, h.ne_zero]
  simpa using congrFun (Continuous.ext_on ((-g).finite_spectrum.countable.dense_compl ℂ)
    (f := fun t : ℂ => (t • 1 + g + vecMulVec u v).det) (g := fun t => (t • 1 + g).det + v ⬝ᵥ (t • 1 + g).adjugate *ᵥ u)
    (by fun_prop) (by fun_prop) fun t m => key _ (by simpa [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.1 m)) 0

theorem isQuat_det : IsQuat (detAt (n := n)) detSigma := by
  refine isQuat_of ?_ ?_ (fun g => (of g).adjugate) (fun _ => rfl) (fun _ _ _ => rfl) fun g u v _ => det_add_rank_one (of g) u v
  · unfold detAt; simp only [det_apply', of_apply]
    exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => by fun_prop)
  · unfold detSigma; simp only [dotProduct, mulVec, adjugate_apply, det_apply', updateRow_apply, of_apply]
    exact .sum fun _ _ => .mul (by fun_prop) (.sum fun _ _ => .mul
      (.sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => by split_ifs <;> fun_prop)) (by fun_prop))

end FormsAsCovers.Infinity.Patch
