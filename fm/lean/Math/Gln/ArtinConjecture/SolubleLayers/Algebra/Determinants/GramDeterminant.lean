import Mathlib

namespace ArtinSoluble.Gram

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {B : Type} [CommRing B]

def gram (e : n × n → Matrix n n B) : Matrix (n × n) (n × n) B := of fun i k => (e i * e k).trace

variable (e : n × n → Matrix n n B)

theorem sum_entries (a b c d : n) :
    ∑ i, ∑ k, (gram e).adjugate i k * (e i a b * e k c d) = if b = c ∧ a = d then (gram e).det else 0 := by
  let U : Matrix (n × n) (n × n) B := of fun i x => e i x.1 x.2
  let V : Matrix (n × n) (n × n) B := of fun x k => e k x.2 x.1
  have h : gram e = U * V := by
    ext i k
    simp [gram, U, V, trace, mul_apply, Fintype.sum_prod_type]
  have h2 : V * ((gram e).adjugate * U) = (gram e).det • 1 := by
    rw [h, adjugate_mul_distrib, mul_assoc, adjugate_mul, ← mul_assoc, mul_adjugate, det_mul]
    simp [smul_smul]
  have := congr_fun₂ h2 (b, a) (c, d)
  simp only [mul_apply, Finset.mul_sum, Matrix.smul_apply, one_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp only [U, V, of_apply]; ring

private theorem swap {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (f : α → β → γ → δ → B) :
    ∑ i, ∑ k, ∑ a, ∑ b, f i k a b = ∑ a, ∑ b, ∑ i, ∑ k, f i k a b := by
  simpa only [Fintype.sum_prod_type] using
    Finset.sum_comm (s := .univ) (t := .univ) (f := fun (x : α × β) (y : γ × δ) => f x.1 x.2 y.1 y.2)

theorem det_smul (x : Matrix n n B) :
    (gram e).det • x = ∑ i, ∑ k, ((gram e).adjugate i k * (x * e i).trace) • e k := by
  ext c d
  have : (gram e).det * x c d = ∑ b, ∑ a, x b a * ∑ i, ∑ k, (gram e).adjugate i k * (e i a b * e k c d) := by
    simp only [sum_entries]
    simp [ite_and, mul_comm]
  simp only [Matrix.smul_apply, smul_eq_mul, this, Matrix.sum_apply, trace, diag, mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [swap]
  congr! 4
  ring

theorem sum_sandwich (x : Matrix n n B) :
    ∑ i, ∑ k, (gram e).adjugate i k • (e i * x * e k) = ((gram e).det * x.trace) • 1 := by
  ext a d
  have : (gram e).det * x.trace * (1 : Matrix n n B) a d =
      ∑ c, ∑ b, x b c * ∑ i, ∑ k, (gram e).adjugate i k * (e i a b * e k c d) := by
    simp only [sum_entries]
    simp [ite_and, one_apply, trace, Finset.mul_sum, mul_comm]
  simp only [Matrix.smul_apply, smul_eq_mul, this, Matrix.sum_apply, mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [swap]
  congr! 4
  ring

theorem det_mul_trace_mul (x y : Matrix n n B) :
    (gram e).det * (x * y).trace = ∑ i, ∑ k, (gram e).adjugate i k * ((x * e i).trace * (y * e k).trace) := by
  have := congrArg (fun z => (y * z).trace) (det_smul e x)
  simpa [Finset.mul_sum, mul_assoc, trace_mul_comm y x] using this

theorem det_mul_trace_mul_trace (x y : Matrix n n B) :
    (gram e).det * (x.trace * y.trace) = ∑ i, ∑ k, (gram e).adjugate i k * (e i * x * e k * y).trace := by
  have := congrArg (fun z => (z * y).trace) (sum_sandwich e x)
  simpa [Finset.sum_mul, mul_assoc] using this.symm

theorem span_eq_top (h : IsUnit (gram e).det) : Submodule.span B (Set.range e) = ⊤ := by
  refine eq_top_iff.2 fun x _ => (Submodule.smul_mem_iff_of_isUnit _ h).1 ?_
  rw [det_smul]
  exact sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem ext (h : IsLeftRegular (gram e).det) {x y : Matrix n n B} (H : ∀ i, (x * e i).trace = (y * e i).trace) :
    x = y := by
  have : (gram e).det • x = (gram e).det • y := by simp only [det_smul, H]
  ext a b
  exact h (congr_fun₂ this a b)

theorem exists_det_ne_zero {K G : Type} [Field K] (r : G → Matrix n n K) (h : Submodule.span K (Set.range r) = ⊤) :
    ∃ g : n × n → G, (gram fun i => r (g i)).det ≠ 0 := by
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' K r
  let b := Module.Basis.mk hl (by rw [hs, h])
  let σ := b.indexEquiv (stdBasis K n n)
  refine ⟨fun i => a (σ.symm i), ?_⟩
  have hb : (fun i => r (a (σ.symm i))) = b.reindex σ := by ext1 i; simp [b]
  rw [hb]
  generalize b.reindex σ = e
  intro h0
  obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine hv (funext (Fintype.linearIndependent_iff.1 e.linearIndependent v (ext_iff_trace_mul_left.2 fun x => ?_)))
  have h2 (i) : (e i * ∑ k, v k • e k).trace = 0 := by
    simpa [mulVec, dotProduct, gram, Finset.mul_sum, mul_comm] using congr_fun h1 i
  rw [mul_zero, ← e.sum_repr x, Finset.sum_mul]
  simp [h2]

end ArtinSoluble.Gram
