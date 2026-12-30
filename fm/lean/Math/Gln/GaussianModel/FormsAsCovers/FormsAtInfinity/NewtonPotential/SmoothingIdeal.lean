import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SmoothKernels
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.PolynomialTranslates

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open MeasureTheory Finset
open scoped ContDiff

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

def Kernel.weight (k : Kernel n Ω) {q : Flat n → ℂ} (c : Continuous q) : Kernel n Ω :=
  { k with
    φ := fun a => k.φ a * q (k.pos a)
    integrable := k.integrable_smul c
    bounded := k.bounded.imp fun _ b a z => b a (left_ne_zero_of_mul z) }

def Bump.weight (φ : Bump n) {q : Flat n → ℂ} (c : ContDiff ℝ ∞ q) : Bump n :=
  ⟨fun v => φ v * q v, φ.smooth.mul c, φ.compact.mul_right⟩

theorem exists_pass {B : FormOperator n} (b : B ∈ ops n) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (q : ι → Flat n → ℂ) (A : ι → FormOperator n) (m : ∀ i, IsMono (d i) (q i)),
      (∀ i, A i ∈ ops n) ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) (R : ℝ),
        conv k R * B = ∑ i, (R : ℂ) ^ d i • (A i * conv (k.weight (m i).smooth.continuous) R) ∧
        B * conv k R = ∑ i, (-R : ℂ) ^ d i • (conv (k.weight (m i).smooth.continuous) R * A i) := by
  obtain ⟨ι, _, d, q, A, m, a, e⟩ := exists_expansion b
  refine ⟨ι, inferInstance, d, q, A, m, a, fun k R => ⟨FormOperator.ext fun W x hx => ?_, FormOperator.ext fun W x hx => ?_⟩⟩ <;>
    simp only [Module.End.mul_apply, LinearMap.sum_apply, Forms.sum_apply, LinearMap.smul_apply, Forms.smul_apply]
  · simp only [op_conv _ R (ops_le (a _)) W hx, conv_apply k R _ hx, ← integral_smul]
    refine Eq.trans ?_ (integral_finsetSum (μ := k.μ) _ fun i _ => ((k.weight (m i).smooth.continuous).integrable_smul
        (((smoothFam_move W R).op (ops_le (a i))).contDiff hx).continuous).smul ((R : ℂ) ^ d i))
    congr 1; ext1 t
    have := congr($(e (R • k.pos t)) (move (R • k.pos t) W) x)
    rw [← Module.End.mul_apply, mul_assoc, move_move] at this
    simp [(m _).smul] at this
    simp only [this, smul_sum]
    exact sum_congr rfl fun i _ => by simp only [Kernel.weight, Pi.smul_apply, Module.End.mul_apply]; module
  · simp only [op_conv _ R (ops_le b) W hx, conv_apply _ R _ hx, ← integral_smul]
    refine Eq.trans ?_ (integral_finsetSum (μ := k.μ) _ fun i _ =>
      (conv_integrable (k.weight (m i).smooth.continuous) R (A i W) hx).smul ((-R : ℂ) ^ d i))
    congr 1; ext1 t
    have := congr($(e ((-R) • k.pos t)) W (shift (R • k.pos t) x))
    simp only [(m _).smul] at this
    simp [shift_shift] at this
    simp only [Module.End.mul_apply, this, smul_sum]
    exact sum_congr rfl fun i _ => by simp only [Kernel.weight, Pi.smul_apply]; module

def smoothing (n : ℕ) : Submodule ℂ (ℝ → FormOperator n) :=
  .span ℂ {T | ∃ (d : ℕ) (φ : Bump n), ∃ B ∈ ops n, T = fun R : ℝ => (R : ℂ) ^ d • (B * mollify φ R)}

lemma mem_smoothing (d : ℕ) (φ : Bump n) {B} (b : B ∈ ops n) :
    (fun R : ℝ => (R : ℂ) ^ d • (B * mollify φ R)) ∈ smoothing n := Submodule.subset_span ⟨d, φ, B, b, rfl⟩

lemma mollify_mem (φ : Bump n) : mollify φ ∈ smoothing n := by simpa using mem_smoothing 0 φ (one_mem _)

inductive IsMild : (ℝ → FormOperator n) → Prop
  | op {B : FormOperator n} : B ∈ ops n → IsMild fun _ => B
  | radius : IsMild fun R => (R : ℂ) • 1
  | conv {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) : IsMild (conv k)

def mild (n : ℕ) : Subalgebra ℂ (ℝ → FormOperator n) := Algebra.adjoin ℂ {T | IsMild T}

lemma IsMild.mem {T : ℝ → FormOperator n} (h : IsMild T) : T ∈ mild n := Algebra.subset_adjoin h

variable {S T : ℝ → FormOperator n}

theorem smoothing_mul (t : T ∈ mild n) (s : S ∈ smoothing n) : T * S ∈ smoothing n ∧ S * T ∈ smoothing n := by
  induction t using Algebra.adjoin_induction generalizing S with
  | algebraMap c => rw [← Algebra.commutes, ← Algebra.smul_def, and_self]; exact Submodule.smul_mem _ c s
  | add A B _ _ a b => rw [add_mul, mul_add]; exact ⟨add_mem (a s).1 (b s).1, add_mem (a s).2 (b s).2⟩
  | mul A B _ _ a b => exact ⟨(a (b s).1).1, (b (a s).2).2⟩
  | mem T t =>
    induction s using Submodule.span_induction with
    | zero => simp
    | add A B _ _ a b => rw [add_mul, mul_add]; exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
    | smul c A _ a =>
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      exact ⟨Submodule.smul_mem _ c a.1, Submodule.smul_mem _ c a.2⟩
    | mem S s =>
      obtain ⟨d, φ, B, b, rfl⟩ := s
      cases t with
      | op a =>
        obtain ⟨ι, _, d', q, A, m, a', e⟩ := exists_pass a
        refine ⟨by convert mem_smoothing d φ (mul_mem a b) using 1; ext1; simp [mul_assoc], ?_⟩
        convert sum_mem (t := univ) fun i _ => mem_smoothing (d + d' i) (φ.weight (m i).smooth) (mul_mem b (a' i)) using 1
        ext1 R
        simp only [Pi.mul_apply, smul_mul_assoc, mul_assoc, mollify, (e _ R).1, mul_sum, smul_sum, Finset.sum_apply,
          mul_smul_comm, pow_add, mul_smul]
        rfl
      | radius =>
        constructor <;> convert mem_smoothing (d + 1) φ b using 1 <;> ext1 R <;>
          simp only [Pi.mul_apply, smul_mul_smul_comm, one_mul, mul_one] <;> module
      | conv k =>
        obtain ⟨ι, _, d', q, A, m, a, e⟩ := exists_pass b
        choose ψ c using fun i => conv_mollify (k.weight (m i).smooth.continuous) φ
        obtain ⟨χ, h⟩ := conv_mollify k φ
        refine ⟨?_, by convert mem_smoothing d χ b using 1; ext1 R; simp [mul_assoc, (h R).2]⟩
        convert sum_mem (t := univ) fun i _ => mem_smoothing (d + d' i) (ψ i) (a i) using 1
        ext1 R
        rw [Pi.mul_apply, mul_smul_comm, ← mul_assoc, (e k R).1]
        simp only [sum_mul, smul_mul_assoc, mul_assoc, (c _ R).1, smul_sum, Finset.sum_apply, pow_add, mul_smul]

theorem smoothing_dilate (s : S ∈ smoothing n) {c : ℝ} (h : c ≠ 0) : (fun R => S (c * R)) ∈ smoothing n := by
  induction s using Submodule.span_induction with
  | zero => exact zero_mem _
  | add A B _ _ a b => exact add_mem a b
  | smul c A _ a => exact Submodule.smul_mem _ c a
  | mem S s =>
    obtain ⟨d, φ, B, b, rfl⟩ := s
    obtain ⟨ψ, e⟩ := mollify_dilate φ h
    convert Submodule.smul_mem _ ((c : ℂ) ^ d) (mem_smoothing d ψ b) using 1
    ext1 R; simp only [e, Complex.ofReal_mul, mul_pow, mul_smul, Pi.smul_apply]

theorem mild_dilate (t : T ∈ mild n) (c : ℝ) : (fun R => T (c * R)) ∈ mild n := by
  induction t using Algebra.adjoin_induction with
  | algebraMap c => exact algebraMap_mem _ c
  | add A B _ _ a b => exact add_mem a b
  | mul A B _ _ a b => exact mul_mem a b
  | mem T t =>
    cases t with
    | op a => exact (IsMild.op a).mem
    | radius =>
      convert Subalgebra.smul_mem _ (IsMild.radius (n := n)).mem (c : ℂ) using 1
      ext1 R; simp only [Complex.ofReal_mul, mul_smul, Pi.smul_apply]
    | conv k =>
      obtain ⟨r, b⟩ := k.bounded
      convert (IsMild.conv ⟨k.μ, k.φ, fun a => c • k.pos a, k.finite, k.integrable, k.measurable.const_smul c,
        ‖c‖ * r, fun a z => by rw [norm_smul]; gcongr; exact b a z⟩).mem using 1
      exact funext fun R => FormOperator.ext fun W x hx => by simp only [conv_apply _ _ _ hx, mul_comm c, mul_smul]

end FormsAsCovers.Infinity.Newton
