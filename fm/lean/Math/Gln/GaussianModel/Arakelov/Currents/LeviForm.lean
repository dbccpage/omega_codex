import Gln.GaussianModel.Arakelov.Currents.ComplexHessian
import Gln.GaussianModel.Arakelov.Currents.RankOneAffineMinors
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.TypeDecomposition
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace Arakelov.Current
open Finset Filter Topology Complex ComplexConjugate Hodge Hodge.Ext
open scoped ContDiff

section
variable {B B' : Type} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B'] {a b : B} {n : ℕ}

def expo (a : B) : B := letI := Module.compHom B (algebraMap ℚ ℂ); IsNilpotent.exp a

theorem nilpotentExp_eq (h : a ^ n = 0) : expo a = ∑ k ∈ range n, (k.factorial : ℂ)⁻¹ • a ^ k :=
  letI := Module.compHom B (algebraMap ℚ ℂ); (IsNilpotent.exp_eq_sum h).trans (sum_congr rfl fun k _ => congrArg (· • a ^ k : ℂ → B) (by simp))

theorem nilpotentExp_add (c : Commute a b) : IsNilpotent a → IsNilpotent b → expo (a + b) = expo a * expo b :=
  letI := Module.compHom B (algebraMap ℚ ℂ); IsNilpotent.exp_add_of_commute c

@[simp] theorem nilpotentExp_zero : expo (0 : B) = 1 := by simp [nilpotentExp_eq (pow_one 0)]

theorem map_nilpotentExp (φ : B →ₐ[ℂ] B') (h : IsNilpotent a) : φ (expo a) = expo (φ a) := h.elim fun n h => by simp [nilpotentExp_eq h, nilpotentExp_eq (show φ a ^ n = 0 by simp [← map_pow, h])]

theorem sum_nilpotentExp (h : a ^ (n + 1) = 0) (L : Polynomial ℝ →ₗ[ℝ] ℝ) : ∑ j ∈ range (n + 1), (L (Lagrange.basis (range (n + 1)) Nat.cast j) : ℂ) • expo ((j : ℂ) • a) =
    ∑ k ∈ range (n + 1), (L (.X ^ k) : ℂ) • (k.factorial : ℂ)⁻¹ • a ^ k := by
  simp only [fun j : ℂ => nilpotentExp_eq (show (j • a) ^ (n + 1) = 0 by simp [_root_.smul_pow, h]), smul_sum]
  refine sum_comm.trans (sum_congr rfl fun k m => ?_)
  rw [Lagrange.eq_interpolate (f := (.X ^ k : Polynomial ℝ)) (s := range (n + 1)) Nat.cast_injective.injOn (by rw [Polynomial.degree_X_pow, card_range]; exact mod_cast mem_range.1 m)]
  simp only [Lagrange.interpolate_apply, Polynomial.C_mul', map_sum, map_smul, ofReal_sum, sum_smul, _root_.smul_pow]
  congr! 1; simp; module
end

section
variable {E E' : Type} [Plane E] [Plane E'] {x : E} {u w : E → ℝ} {f g : E → ℂ} {a : Ext E} {α : E → Ext E}

theorem pow_finrank (h : scale 2 a = (4 : ℂ) • a) : a ^ Module.finrank ℂ (Ext E) = 0 := by
  by_contra n
  simpa using (Module.End.eigenvectors_linearIndependent' (scale 2).toLinearMap (fun k : Fin (_ + 1) => (4 : ℂ) ^ k.1)
    (fun _ _ e => Fin.ext (Nat.pow_right_injective (a := 4) (by simp) (Nat.cast_injective (R := ℂ) (by simpa using e)))) (a ^ ·.1)
    fun k => ⟨by simp [h, _root_.smul_pow], fun z => n (pow_eq_zero_of_le k.is_le z)⟩).fintype_card_le_finrank

theorem smooth_d (h : ContDiffAt ℝ ∞ α x) : ContDiffAt ℝ ∞ (d α) x := .sum fun _ _ => contDiffAt_const.mul (h.along contDiffAt_const)

theorem d_sum_smul {κ : Type} [Fintype κ] {f : κ → E → ℂ} (h : ∀ k, DifferentiableAt ℝ (f k) x) (a : κ → Ext E) :
    d (fun x => ∑ k, f k x • a k) x = ∑ k, ι (fderiv ℝ (f k) x) * a k := by
  simp only [← sum_coord (fderiv ..), sum_mul]
  rw [d, (HasFDerivAt.fun_sum fun k _ => (h k).hasFDerivAt.smul_const (a k)).fderiv, sum_comm]; simp [mul_sum]

theorem d_twice (h : ContDiffAt ℝ ∞ α x) : d (d α) x = 0 := by
  let b := Module.finBasis ℂ (Ext E)
  have s k := smooth_linear (b.coord k) h
  have t k := (smooth_ι ((s k).fderiv_right le_rfl)).diff
  rw [d_congr (α := d α) (β := ∑ k, (ι <| fderiv ℝ (b.coord k <| α ·) ·) * fun _ => b k) ((eventually_all.2 fun k => (s k).near).mono fun y h => Eq.trans (by simp) ((d_sum_smul h b).trans (by rw [Finset.sum_apply]; rfl))),
    d_sum fun k => (t k).mul (by fun_prop)]
  exact sum_eq_zero fun k _ => by rw [d_mul (t k) (by fun_prop), d_d (s k)]; simp

def theta (u : E → ℝ) : E → Ext E := (I / (2 * Real.pi)) • d (del I (u ·))

theorem _root_.ContDiffAt.complex (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (u · : E → ℂ) x := ofRealCLM.contDiff.comp_contDiffAt _ h

theorem del_eq (c) : del c f x = ι (fderiv ℝ f x) + c • scale I (ι (fderiv ℝ f x)) := by rw [scale, map_ι, ← map_smul, ← map_add]; rfl

theorem d_del (h : ContDiffAt ℝ ∞ f x) : d (del (-I) f) x = -d (del I f) x := by
  rw [eq_neg_iff_add_eq_zero, ← d_add (smooth_del _ h).diff (smooth_del _ h).diff, show del (-I) f + del I f = (2 : ℂ) • (ι <| fderiv ℝ f ·) by ext; simp [del_eq]; module]
  simp [d_smul, d_d h]

theorem smooth_theta (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (theta u) x := (smooth_d (smooth_del I h.complex)).const_smul (I / (2 * Real.pi))

theorem d_theta (h : ContDiffAt ℝ ∞ u x) : d (theta u) x = 0 := by simp [theta, d_smul, d_twice (smooth_del I h.complex)]

theorem scale_theta (t : ℝ) : scale t (theta u x) = (t ^ 2 : ℂ) • theta u x := by
  by_cases h : DifferentiableAt ℝ (del I (u ·)) x
  · rw [theta, Pi.smul_apply, map_smul, scale_d h, show (scale t <| del I (u ·) ·) = (t : ℂ) • del I (u ·) from funext fun _ => scale_ι .., d_smul, Pi.smul_apply]; module
  · simp [theta, d, fderiv_zero_of_not_differentiableAt h]

theorem commute_even (h : scale (-1) a = a) (b) : Commute a b := by
  induction b with
  | one c => simp [Commute, SemiconjBy]
  | add _ _ h k => exact h.add_right k
  | ι_mul w _ k => exact .mul_right ((ι_mul w a).trans (by rw [h])).symm k

theorem commute_theta (α) : Commute (theta u) α := funext fun x => commute_even (by simpa using scale_theta (u := u) (x := x) (-1)) _

theorem theta_pow : theta u ^ Module.finrank ℂ (Ext E) = 0 := funext fun x => pow_finrank (a := theta u x) ((scale_theta 2).trans (by norm_num))

theorem bar_theta (h : ContDiffAt ℝ ∞ u x) : bar (theta u x) = theta u x := by
  rw [theta, Pi.smul_apply, map_smulₛₗ, ← d_bar (smooth_del _ h.complex).diff, d_congr (β := del (-I) (u ·)) (h.near.mono fun y k => ?_), d_del h.complex]
  · simp [neg_div, map_ofNat]
  simp only [del, bar_ι, show fderiv ℝ (u · : _ → ℂ) y = _ from (ofRealCLM.hasFDerivAt.comp y k.hasFDerivAt).fderiv]; congr 1; ext; simp

theorem theta_congr (h : u =ᶠ[𝓝 x] w) : theta u x = theta w x :=
  congrArg (fun a : Ext E => (I / (2 * Real.pi)) • a) (d_congr (((h.fun_comp ofReal).fderiv (𝕜 := ℝ)).mono fun _ e => congrArg (ι <| part I ·) e))

theorem theta_add (a : ContDiffAt ℝ ∞ u x) (b : ContDiffAt ℝ ∞ w x) : theta (u + w) x = theta u x + theta w x := by
  simp only [theta, Pi.smul_apply, ← smul_add, ← d_add (smooth_del _ a.complex).diff (smooth_del _ b.complex).diff]
  exact congrArg _ (d_congr ((a.complex.near.and b.complex.near).mono fun _ h => by simp [del, fderiv_fun_add h.1 h.2]))

theorem theta_smul (t : ℝ) : theta (t • u) = (t : ℂ) • theta u := by
  rw [theta, theta, smul_comm (t : ℂ), ← d_smul (t : ℂ), show (fun x => ((t • u) x : ℂ)) = (t : ℂ) • (u · : _ → ℂ) by ext; simp]
  congr 2; ext; rw [del, fderiv_const_smul_field, Pi.smul_apply, map_smul, map_smul]; rfl

theorem pull_theta {φ : E' → E} {z} (an : AnalyticAt ℂ φ z) (h : ContDiffAt ℝ ∞ u (φ z)) : pull φ (theta u) z = theta (u ∘ φ) z := by
  rw [theta, map_smul, Pi.smul_apply, ← d_pull (an.contDiffAt.restrict_scalars ℝ) (smooth_del _ h.complex)]
  refine congrArg (_ • ·) (d_congr ((an.eventually_analyticAt.and (an.continuousAt.eventually h.complex.near)).mono fun y ⟨a, b⟩ => ?_))
  rw [pull_apply, del, del, map_ι, show fderiv ℝ (fun x => ((u ∘ φ) x : ℂ)) y = _ from fderiv_comp y b (a.differentiableAt.restrictScalars ℝ), a.differentiableAt.fderiv_restrictScalars ℝ]
  congr 1; ext; simp

theorem differentiableAt_and_closed_exp_theta (h : ContDiffAt ℝ ∞ u x) : DifferentiableAt ℝ (expo (theta u)) x ∧ d (expo (theta u)) x = 0 := by
  let C : Subalgebra ℂ (E → Ext E) :=
    { carrier := {α | DifferentiableAt ℝ α x ∧ d α x = 0}
      add_mem' a b := ⟨a.1.add b.1, by simp [d_add a.1 b.1, a.2, b.2]⟩
      mul_mem' a b := ⟨a.1.mul b.1, by simp [d_mul a.1 b.1, a.2, b.2]⟩
      algebraMap_mem' _ := ⟨differentiableAt_const _, d_const _⟩ }
  exact nilpotentExp_eq (theta_pow (u := u)) ▸ C.sum_mem fun k _ => C.smul_mem (C.pow_mem ⟨(smooth_theta h).diff, d_theta h⟩ k) _
end

variable {σ : Type} [Fintype σ] [DecidableEq σ] {u : (σ → ℂ) → ℝ} {x : σ → ℂ}

def dz (j : σ) : Ext (σ → ℂ) := ι (.proj j)

def dbar (j : σ) : Ext (σ → ℂ) := ι (conjCLE.toContinuousLinearMap.comp (.proj j))

theorem ι_eq (w : (σ → ℂ) →L[ℝ] ℂ) : ι w = ∑ j, ((part (-I) w (Pi.single j 1) / 2) • dz j + (part I w (Pi.single j 1) / 2) • dbar j) := by
  simp only [dz, dbar, ← map_smul, ← map_add, ← map_sum]; congr 1; ext1 v
  rw [map_eq_sum w, _root_.sum_apply]; congr! 1; apply Complex.ext <;> simp <;> ring

theorem scale_area (z : ℂ) (j l : σ) : scale z (dz j * dbar l) = (z * conj z) • (dz j * dbar l) := by
  rw [map_mul, ← smul_mul_smul_comm]; simp only [dz, dbar, scale, map_ι, ← map_smul]; congr 2 <;> ext1 <;> simp

theorem theta_eq (h : ContDiffAt ℝ ∞ u x) : theta u x = ∑ j, ∑ l, ((I / (4 * Real.pi)) • hess u x) j l • (dz j * dbar l) := by
  have s := (h.of_le (m := 2) ENat.LEInfty.out).isSymmSndFDerivAt (by simp)
  have k b := ofRealCLM.hasFDerivAt.comp x ((h.fderiv_right le_rfl).diff.hasFDerivAt.clm_apply (hasFDerivAt_const b _))
  have k (l : σ) := (k (Pi.single l 1)).fun_add ((k (I • Pi.single l 1)).const_mul I)
  rw [theta, Pi.smul_apply, Eq.trans (d_congr (α := del I (u ·)) (h.near.mono fun y k => ?_)) (d_sum_smul (fun l => (k l).differentiableAt) dbar)]
  · simp only [(k _).fderiv]
    simp only [ι_eq (_ + _), sum_mul, smul_sum]
    rw [sum_comm, ← sub_eq_zero, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← sum_sub_distrib, ← smul_eq_zero_iff_right (two_ne_zero' ℂ), two_smul]
    nth_rw 2 [← (Equiv.prodComm σ σ).sum_comp]
    refine sum_add_distrib.symm.trans (sum_eq_zero fun ⟨j, l⟩ _ => ?_)
    simp [add_mul, show dbar l * dbar j = _ from ι_swap .., ← dbar.eq_1, hess, levi, mk_eq_add_mul_I, s (Pi.single l 1), s (I • Pi.single l 1)]
    match_scalars <;> ring_nf <;> simp [I_pow_three] <;> ring
  · rw [del, show fderiv ℝ (u · : _ → ℂ) y = _ from (ofRealCLM.hasFDerivAt.comp y k.hasFDerivAt).fderiv, ι_eq]
    refine sum_congr rfl fun j _ => ?_
    simp [smul_smul]; match_scalars <;> ring_nf <;> simp <;> ring

theorem exists_pair (s : Finset σ) : ∃ l, l.length = 2 * #s ∧ pair l ((∑ j ∈ s, dz j * dbar j) ^ #s) ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨[], by simp⟩
  | cons j s m ih =>
    obtain ⟨l, e, n⟩ := ih
    have z (c : ℂ) (k : ℕ) : contract (Pi.single j c) ((∑ j ∈ s, dz j * dbar j) ^ k) = 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', sum_mul, map_sum]; generalize (∑ j ∈ s, dz j * dbar j) ^ k = a at ih
        exact sum_eq_zero fun i k => by simp [dz, dbar, mul_assoc, ih, ne_of_mem_of_not_mem k m]
    have pow (a) (k : ℕ) : (dz j * dbar j + a) ^ (k + 1) = a ^ (k + 1) + (k + 1 : ℂ) • (dz j * dbar j * a ^ k) := by
      have c := commute_even (a := dz j * dbar j) (by rw [scale_area]; simp)
      have z : dz j * dbar j * (dz j * dbar j) = 0 := by rw [← mul_assoc, (c _).eq, ← mul_assoc]; simp [dz]
      generalize dz j * dbar j = b at c z
      induction k with
      | zero => simp [add_comm]
      | succ k ih => rw [pow_succ', ih]; simp only [mul_add, add_mul, mul_smul_comm, ← mul_assoc b b, z, ← (c a).left_comm, ← pow_succ', zero_mul]; module
    refine ⟨Pi.single j 1 :: Pi.single j I :: l, by simp [e, m]; ring, ?_⟩
    rw [sum_cons, card_cons, pow]; generalize ∑ j ∈ s, dz j * dbar j = a at z n
    convert mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero #s) (show -2 * I ≠ 0 by simp)) n using 1
    simp [dz, dbar, mul_assoc, z]; ring

theorem exists_det (n : ℕ) : ∃ l, ∃ c ≠ (0 : ℂ), ∀ (u : (Fin n → ℂ) → ℝ) x, ContDiffAt ℝ ∞ u x → pair l (expo (theta u) x) = (hess u x).det * c := by
  obtain ⟨l, e, ne⟩ := exists_pair (univ : Finset (Fin n))
  rw [card_fin] at e ne
  refine ⟨l, (n.factorial : ℂ)⁻¹ * (I / (4 * Real.pi)) ^ n * _, mul_ne_zero (by simp [n.factorial_ne_zero]) ne, fun u x h => ?_⟩
  let y (j l : Fin n) : Subalgebra.center ℂ (Ext _) := ⟨dz j * dbar l, Subalgebra.mem_center_iff.2 fun _ => (commute_even (by rw [scale_area]; simp) _).symm⟩
  have swap j l j' l' : y j l' * y j' l = -(y j l * y j' l') := Subtype.ext <| by
    have k l l' : (y j l' * y j' l).1 = dz j * dz j' * (dbar l * dbar l') := by
      rw [Subalgebra.coe_mul, mul_assoc (dz j), Subalgebra.mem_center_iff.1 (y j' l).2 (dbar l')]; simp only [y, mul_assoc]
    rw [Subalgebra.coe_neg, k, k, ← mul_neg]; exact congrArg _ (ι_swap ..)
  have pow (H : Matrix _ _ ℂ) : (∑ j, ∑ l, H j l • y j l) ^ n = H.det • (∑ j, ∑ l, (1 : Matrix _ _ ℂ) j l • y j l) ^ n := by
    refine smul_right_injective _ (Nat.cast_ne_zero (R := ℂ).2 n.factorial_ne_zero) ?_
    simp only [smul_comm _ H.det, pow_eq_minors swap, smul_sum, smul_smul H.det]
    congr! 3 with J _ L
    have e (H : Matrix _ _ ℂ) : H.submatrix J L = (1 : Matrix _ _ ℂ).submatrix J id * H * (1 : Matrix _ _ ℂ).submatrix id L := by ext; simp [Matrix.mul_apply, Matrix.one_apply]
    rw [e, e]; simp; ring
  rw [nilpotentExp_eq (pow_eq_zero_of_le (Nat.le_add_right _ (n + 1)) theta_pow), Finset.sum_apply, map_sum, sum_eq_single_of_mem n (by simp; omega) fun k _ ne => ?_]
  · have := congr(pair l ($(pow ((I / (4 * Real.pi)) • hess u x))).1)
    simp [y, Matrix.one_apply] at this; simp [theta_eq h, this]; ring
  have := pair_scale (theta u x ^ k) 2 l
  rw [map_pow, scale_theta, _root_.smul_pow, map_smul, ← pow_mul, e, smul_eq_mul, mul_eq_mul_right_iff] at this
  simp [this.resolve_left (by norm_cast; simpa)]

end Arakelov.Current
