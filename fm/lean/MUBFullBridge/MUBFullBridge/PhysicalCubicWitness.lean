import MUBFullBridge.QuaternionicBridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Coefficient witnesses for the physical cubic obstruction

The finite comparison uses the unweighted monomials with weakly increasing indices
in `pluecker_kernel.rs`. The cost for a residual polynomial is the Euclidean norm
of its complex coefficient row. Evaluation uses ordinary complex multiplication.
-/

namespace MUBFullBridge.PhysicalCubicWitness

open Finset
noncomputable section

abbrev Vec (ι : Type*) := EuclideanSpace ℂ ι

def pack {ι : Type*} (a : ι → ℂ) : Vec ι := WithLp.toLp 2 a

theorem pack_apply {ι : Type*} (a : ι → ℂ) (i : ι) : pack a i = a i := rfl

/-- Frobenius cost of an array, including a matrix flattened into a product index. -/
def coeffNorm {ι : Type*} [Fintype ι] (a : ι → ℂ) : ℝ := ‖pack a‖

theorem coeffNorm_sq {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    coeffNorm a ^ 2 = ∑ i, ‖a i‖ ^ 2 := EuclideanSpace.norm_sq_eq (pack a)

private theorem restrict_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, f (e i)) ≤ ∑ j, f j := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

private theorem sumsq_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (b : κ → ℂ) :
    (∑ ij : ι × κ, ‖a ij.1 * b ij.2‖ ^ 2) = coeffNorm a ^ 2 * coeffNorm b ^ 2 := by
  rw [Fintype.sum_prod_type, coeffNorm_sq, coeffNorm_sq, Finset.sum_mul]
  simp only [norm_mul, mul_pow, Finset.mul_sum]

theorem eval_bound {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖ ≤ coeffNorm a * coeffNorm b := by
  calc
    _ ≤ ∑ i, ‖a i * b i‖ := norm_sum_le _ _
    _ ≤ _ := by
      simpa only [norm_mul, coeffNorm, EuclideanSpace.norm_eq, pack_apply] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)

def bilinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ι → κ → ℂ) (z : ι → ℂ) (q : κ → ℂ) : ℂ := ∑ h, ∑ r, L h r * z h * q r

theorem bilinear_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : ι → κ → ℂ) (z : ι → ℂ) (q : κ → ℂ) :
    ‖bilinear L z q‖ ≤ coeffNorm (fun ij : ι × κ => L ij.1 ij.2) * coeffNorm z * coeffNorm q := by
  let zz := fun ij : ι × κ => z ij.1 * q ij.2
  have sqz : coeffNorm zz ^ 2 = (coeffNorm z * coeffNorm q) ^ 2 := by
    rw [coeffNorm_sq, mul_pow]
    exact sumsq_tensor z q
  have hz := (sq_eq_sq₀ (norm_nonneg (pack zz))
    (mul_nonneg (norm_nonneg (pack z)) (norm_nonneg (pack q)))).mp sqz
  have h := eval_bound (fun ij : ι × κ => L ij.1 ij.2) zz
  change coeffNorm zz = coeffNorm z * coeffNorm q at hz
  rw [hz, Fintype.sum_prod_type] at h
  simpa only [zz, bilinear, mul_assoc] using h

abbrev Mon2 (k : ℕ) := {ij : Fin k × Fin k // ij.1 ≤ ij.2}
abbrev Mon3 (k : ℕ) := {ijl : Fin k × Fin k × Fin k // ijl.1 ≤ ijl.2.1 ∧ ijl.2.1 ≤ ijl.2.2}

def sort2 {k : ℕ} (p : Fin k × Fin k) : Mon2 k :=
  if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨(p.2,p.1), le_of_not_ge h⟩

def insert3 {k : ℕ} (p : Fin k × Mon2 k) : Mon3 k :=
  if ha : p.1 ≤ p.2.val.1 then ⟨(p.1, p.2.val.1, p.2.val.2), ha, p.2.property⟩
  else if hb : p.1 ≤ p.2.val.2 then ⟨(p.2.val.1, p.1, p.2.val.2), le_of_not_ge ha, hb⟩
  else ⟨(p.2.val.1, p.2.val.2, p.1), p.2.property, le_of_not_ge hb⟩

def mon2 {k : ℕ} (z : Fin k → ℂ) (ij : Mon2 k) : ℂ := z ij.val.1 * z ij.val.2

def mon3 {k : ℕ} (z : Fin k → ℂ) (ijl : Mon3 k) : ℂ :=
  z ijl.val.1 * (z ijl.val.2.1 * z ijl.val.2.2)

theorem mon2_bound {k : ℕ} (z : Fin k → ℂ) :
    coeffNorm (mon2 z) ≤ coeffNorm z ^ 2 := by
  have h := restrict_le (ι := Mon2 k) (Function.Embedding.subtype _) (fun p : Fin k × Fin k => ‖z p.1 * z p.2‖ ^ 2)
    (fun _ => sq_nonneg _)
  change (∑ ij : Mon2 k, ‖mon2 z ij‖ ^ 2) ≤ _ at h
  rw [← coeffNorm_sq, sumsq_tensor] at h
  apply (sq_le_sq₀ (show 0 ≤ coeffNorm _ from norm_nonneg _) (sq_nonneg _)).mp
  nlinarith only [h]

theorem mon3_bound {k : ℕ} (z : Fin k → ℂ) :
    coeffNorm (mon3 z) ≤ coeffNorm z ^ 3 := by
  have h := restrict_le (ι := Mon3 k) (Function.Embedding.subtype _)
    (fun p : Fin k × Fin k × Fin k => ‖z p.1 * (z p.2.1 * z p.2.2)‖ ^ 2) (fun _ => sq_nonneg _)
  change (∑ c : Mon3 k, ‖mon3 z c‖ ^ 2) ≤ _ at h
  rw [← coeffNorm_sq, sumsq_tensor z (fun p : Fin k × Fin k => z p.1 * z p.2), coeffNorm_sq (fun p : Fin k × Fin k => z p.1 * z p.2), sumsq_tensor z z] at h
  apply (sq_le_sq₀ (show 0 ≤ coeffNorm _ from norm_nonneg _) (pow_nonneg (show 0 ≤ coeffNorm _ from norm_nonneg _) _)).mp
  nlinarith only [h]

/-- Sum coefficients of repeated copies of the same commutative monomial. -/
def collect {ι κ : Type*} [Fintype ι] [DecidableEq κ] (key : ι → κ) (a : ι → ℂ) (j : κ) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => key i = j), a i

theorem collect_eval {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (key : ι → κ) (a : ι → ℂ) (v : κ → ℂ) :
    (∑ j, collect key a j * v j) = ∑ i, a i * v (key i) := by
  classical
  simp only [collect, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

def quadEval {k : ℕ} {ρ : Type*} (Q : ρ → Mon2 k → ℂ) (z : Fin k → ℂ) (r : ρ) : ℂ :=
  ∑ p, Q r p * mon2 z p

def traceEval {k : ℕ} (T z : Fin k → ℂ) : ℂ := ∑ i, T i * z i

def traceSquare {k : ℕ} (T : Fin k → ℂ) : Mon2 k → ℂ :=
  collect sort2 (fun ij => T ij.1 * T ij.2)

private theorem sort2_eval {k : ℕ} (z : Fin k → ℂ) (p : Fin k × Fin k) :
    mon2 z (sort2 p) = z p.1 * z p.2 := by
  unfold sort2
  split
  · rfl
  · exact mul_comm _ _

private theorem insert3_eval {k : ℕ} (z : Fin k → ℂ) (p : Fin k × Mon2 k) :
    mon3 z (insert3 p) = z p.1 * mon2 z p.2 := by
  unfold insert3
  split
  · rfl
  · split <;> simp only [mon3,mon2] <;> ring

theorem traceSquare_eval {k : ℕ} (T z : Fin k → ℂ) :
    (∑ p, traceSquare T p * mon2 z p) = traceEval T z ^ 2 := by
  rw [traceSquare, collect_eval, Fintype.sum_prod_type, sq, traceEval,
    Finset.sum_mul]
  simp only [sort2_eval, Finset.mul_sum]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Unweighted cubic coefficient row for `T(z)^3 − L(z,Q(z))`. Sorting the trace
indices gives multiplicities 1, 3, or 6. Sorting the multiplier index with the
already sorted quadric pair counts each distinct choice of that index once. -/
def residual {k : ℕ} {ρ : Type*} [Fintype ρ] (T : Fin k → ℂ)
    (L : Fin k → ρ → ℂ) (Q : ρ → Mon2 k → ℂ) : Mon3 k → ℂ :=
  collect insert3 (fun p => T p.1 * traceSquare T p.2 - ∑ r, L p.1 r * Q r p.2)

theorem residual_eval {k : ℕ} {ρ : Type*} [Fintype ρ] (T z : Fin k → ℂ)
    (L : Fin k → ρ → ℂ) (Q : ρ → Mon2 k → ℂ) :
    (∑ p, residual T L Q p * mon3 z p) =
      traceEval T z ^ 3 - bilinear L z (quadEval Q z) := by
  rw [residual, collect_eval, Fintype.sum_prod_type]
  simp only [insert3_eval, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [pow_succ, mul_comm (traceEval T z ^ 2), ← traceSquare_eval]
    unfold traceEval
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  · unfold bilinear quadEval
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro c _
    ring

theorem residual_bound {k : ℕ} {ρ : Type*} [Fintype ρ] (T z : Fin k → ℂ)
    (L : Fin k → ρ → ℂ) (Q : ρ → Mon2 k → ℂ) {rem : ℝ}
    (h : coeffNorm (residual T L Q) ≤ rem) :
    ‖traceEval T z ^ 3 - bilinear L z (quadEval Q z)‖ ≤ rem * coeffNorm z ^ 3 := by
  rw [← residual_eval]
  exact (eval_bound _ _).trans (mul_le_mul h (mon3_bound z)
    (norm_nonneg _) ((norm_nonneg _).trans h))

/-- Distinct choices of the singled-out variable in the cubic monomial.
Repeated entries of a weak triple collapse in this finite set. -/
def splits {k : ℕ} (c : Mon3 k) : Finset (Fin k × Mon2 k) :=
  let a := c.val.1
  let b := c.val.2.1
  let d := c.val.2.2
  {(a, ⟨(b,d), c.property.2⟩), (b, ⟨(a,d), c.property.1.trans c.property.2⟩),
    (d, ⟨(a,b), c.property.1⟩)}

theorem collect_pair {k : ℕ} (F : Fin k × Fin k → ℂ) (p : Mon2 k) :
    collect sort2 F p = ∑ x ∈ ({p.val,(p.val.2,p.val.1)} : Finset _), F x := by
  classical
  unfold collect
  congr 1
  ext x
  obtain ⟨i,j⟩ := x
  obtain ⟨⟨a,b⟩,hab⟩ := p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  unfold sort2
  split <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] <;> grind

theorem collect_triple {k : ℕ} (F : Fin k × Mon2 k → ℂ) (c : Mon3 k) :
    collect insert3 F c = ∑ x ∈ splits c, F x := by
  classical
  unfold collect
  congr 1
  ext x
  obtain ⟨i,⟨⟨j,l⟩,hjl⟩⟩ := x
  obtain ⟨⟨a,b,d⟩,hab,hbd⟩ := c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, splits, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Subtype.mk.injEq]
  unfold insert3
  split
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    grind
  · split <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] <;> grind

/-- Directly evaluable on the weakly sorted cubic triple. The three distinct
splits with a symmetric quadratic tensor give the trace multiplicities 1, 3, 6. -/
theorem residual_by_splits {k : ℕ} {ρ : Type*} [Fintype ρ] (T : Fin k → ℂ)
    (L : Fin k → ρ → ℂ) (Q : ρ → Mon2 k → ℂ) (c : Mon3 k) :
    residual T L Q c = ∑ x ∈ splits c,
      (T x.1 * (∑ ij ∈ ({x.2.val,(x.2.val.2,x.2.val.1)} : Finset _), T ij.1 * T ij.2)
          - ∑ r, L x.1 r * Q r x.2) := by
  rw [residual, collect_triple]
  simp only [traceSquare, collect_pair]

theorem matrix_eval_bound {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : ρ → ι → ℂ) (x : ι → ℂ) :
    coeffNorm (fun r => ∑ i, A r i * x i) ≤
      coeffNorm (fun p : ρ × ι => A p.1 p.2) * coeffNorm x := by
  apply (sq_le_sq₀ (show 0 ≤ coeffNorm _ from norm_nonneg _)
    (mul_nonneg (show 0 ≤ coeffNorm _ from norm_nonneg _) (show 0 ≤ coeffNorm _ from norm_nonneg _))).mp
  rw [coeffNorm_sq, mul_pow, coeffNorm_sq, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  rw [← coeffNorm_sq]
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (eval_bound (A r) x)

abbrev PIndex := {p : Fin 8 × Fin 8 // p.1 < p.2}
abbrev Quad8 := {q : Fin 8 × Fin 8 × Fin 8 × Fin 8 //
  q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2}

/-- The three disjoint ordered pair-pairs in the four-index exterior equation. -/
def pairSlots (q : Quad8) (j : Fin 3) : PIndex × PIndex :=
  let a := q.val.1
  let b := q.val.2.1
  let c := q.val.2.2.1
  let d := q.val.2.2.2
  if j = 0 then (⟨(a,b),q.property.1⟩, ⟨(c,d),q.property.2.2⟩)
  else if j = 1 then (⟨(a,c),q.property.1.trans q.property.2.1⟩,
    ⟨(b,d),q.property.2.1.trans q.property.2.2⟩)
  else (⟨(a,d),q.property.1.trans (q.property.2.1.trans q.property.2.2)⟩, ⟨(b,c),q.property.2.1⟩)

private theorem slots_injective : Function.Injective (fun p : Quad8 × Fin 3 => pairSlots p.1 p.2) := by
  rintro ⟨⟨⟨a,b,c,d⟩,hab,hbc,hcd⟩,j⟩ ⟨⟨⟨a',b',c',d'⟩,hab',hbc',hcd'⟩,j'⟩ h
  fin_cases j <;> fin_cases j' <;> simp_all [pairSlots, Prod.mk.injEq] <;> grind

def plBilin (p q : PIndex → ℂ) (f : Quad8) : ℂ :=
  let v := fun j : Fin 3 => p (pairSlots f j).1 * q (pairSlots f j).2
  v 0 - v 1 + v 2

/-- Twice the alternating Plücker relation, matching the coefficient scaling used
in the Rust cubic branch. -/
def plQuad (p : PIndex → ℂ) (f : Quad8) : ℂ := 2 * plBilin p p f

theorem plQuad_decomposable (a b : Fin 8 → ℂ) (f : Quad8) :
    plQuad (fun p => a p.val.1 * b p.val.2 - a p.val.2 * b p.val.1) f = 0 := by
  rcases f with ⟨⟨i,j,k,l⟩,h⟩
  simp [plQuad, plBilin, pairSlots]
  ring

private theorem three_sq (a b c : ℂ) :
    ‖a - b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have hh := (norm_add_le (a-b) c).trans (add_le_add_left (norm_sub_le a b) _)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hh
  nlinarith only [hs, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

theorem plBilin_bound (p q : PIndex → ℂ) :
    coeffNorm (plBilin p q) ≤ (7 / 4 : ℝ) * coeffNorm p * coeffNorm q := by
  let u := fun x : PIndex × PIndex => ‖p x.1 * q x.2‖ ^ 2
  have h1 : coeffNorm (plBilin p q) ^ 2 ≤ 3 * ∑ j : Quad8 × Fin 3, u (pairSlots j.1 j.2) := by
    rw [coeffNorm_sq, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    simpa [u, plBilin, Fin.sum_univ_succ, add_assoc] using three_sq
      (p (pairSlots f 0).1 * q (pairSlots f 0).2)
      (p (pairSlots f 1).1 * q (pairSlots f 1).2)
      (p (pairSlots f 2).1 * q (pairSlots f 2).2)
  have hs := restrict_le ⟨_,slots_injective⟩ u (fun _ => sq_nonneg _)
  change (∑ j : Quad8 × Fin 3, u (pairSlots j.1 j.2)) ≤ _ at hs
  have ht : (∑ x, u x) = coeffNorm p ^ 2 * coeffNorm q ^ 2 := sumsq_tensor p q
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hs.trans_eq ht) (by norm_num))
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold coeffNorm; positivity)).mp
  change ‖pack (plBilin p q)‖ ^ 2 ≤ _ at h2
  nlinarith only [h2, sq_nonneg (coeffNorm p * coeffNorm q)]

private theorem plQuad_diff (p q : PIndex → ℂ) (f : Quad8) :
    plQuad p f - plQuad q f =
      2 * (plBilin (p - q) p f + plBilin q (p - q) f) := by
  simp only [plQuad, plBilin, Pi.sub_apply]
  ring

/-- Perturbation of all 70 physical quadrics. The Euclidean input costs are the
distance between the pair-coordinate vectors and the sum of their norms. -/
theorem plQuad_perturbation (p q : PIndex → ℂ) :
    coeffNorm (fun f => plQuad p f - plQuad q f) ≤
      (7 / 2 : ℝ) * coeffNorm (p-q) * (coeffNorm p + coeffNorm q) := by
  have he : pack (fun f => plQuad p f - plQuad q f) =
      (2 : ℂ) • (pack (plBilin (p-q) p) + pack (plBilin q (p-q))) := by
    ext i
    exact plQuad_diff p q i
  unfold coeffNorm at ⊢
  rw [he, norm_smul]
  have ha := norm_add_le (pack (plBilin (p-q) p)) (pack (plBilin q (p-q)))
  have hb := plBilin_bound (p-q) p
  have hc := plBilin_bound q (p-q)
  change ‖pack (plBilin (p-q) p)‖ ≤ _ at hb
  change ‖pack (plBilin q (p-q))‖ ≤ _ at hc
  norm_num only [Complex.norm_ofNat]
  unfold coeffNorm at hb hc
  linarith only [ha, hb, hc]

def rawQuad {k : ℕ} (V : PIndex → Fin k → ℂ) (f : Quad8) (p : Mon2 k) : ℂ :=
  collect sort2 (fun ij => 2 * plBilin (fun a => V a ij.1) (fun b => V b ij.2) f) p

theorem rawQuad_eval {k : ℕ} (V : PIndex → Fin k → ℂ) (f : Quad8) (z : Fin k → ℂ) :
    quadEval (rawQuad V) z f = plQuad (fun a => ∑ j, V a j * z j) f := by
  unfold quadEval rawQuad
  rw [collect_eval, Fintype.sum_prod_type]
  simp only [sort2_eval, plQuad, plBilin, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rounded_quad_error {k : ℕ} (V : PIndex → Fin k → ℂ) (Q : Quad8 → Mon2 k → ℂ)
    (z : Fin k → ℂ) :
    coeffNorm (fun f => quadEval Q z f - plQuad (fun a => ∑ i, V a i * z i) f) ≤
      coeffNorm (fun p : Quad8 × Mon2 k => Q p.1 p.2 - rawQuad V p.1 p.2) * coeffNorm z ^ 2 := by
  have he (f : Quad8) : (quadEval Q z f - plQuad (fun a => ∑ i, V a i * z i) f) =
      ∑ p, (Q f p - rawQuad V f p) * mon2 z p := by
    rw [← rawQuad_eval]
    simp only [quadEval,sub_mul,Finset.sum_sub_distrib]
  simp_rw [he]
  exact (matrix_eval_bound (fun f p => Q f p - rawQuad V f p) (mon2 z)).trans
    (mul_le_mul_of_nonneg_left (mon2_bound z) (norm_nonneg _))

/-- Rounding the unweighted monomial coefficients and perturbing the kernel
coordinates contribute separately to the measured quadratic defect. -/
theorem quad_bound_on_physical {k : ℕ} (V : PIndex → Fin k → ℂ)
    (Q : Quad8 → Mon2 k → ℂ) (z : Fin k → ℂ)
    (a b : Fin 8 → ℂ) {ev vnorm rounding : ℝ}
    (hv : coeffNorm (fun c => ∑ j, V c j * z j) ≤ vnorm * coeffNorm z)
    (he : coeffNorm (fun c : PIndex => (∑ j, V c j * z j) -
      (a c.val.1 * b c.val.2 - a c.val.2 * b c.val.1)) ≤ ev * coeffNorm z)
    (hr : coeffNorm (fun c : Quad8 × Mon2 k => Q c.1 c.2 - rawQuad V c.1 c.2) ≤ rounding) :
    coeffNorm (quadEval Q z) ≤
      ((7 / 2 : ℝ) * ev * (2 * vnorm + ev) + rounding) * coeffNorm z ^ 2 := by
  let p := fun c => ∑ j, V c j * z j
  let y := fun c : PIndex => a c.val.1 * b c.val.2 - a c.val.2 * b c.val.1
  change coeffNorm p ≤ _ at hv
  change coeffNorm (p-y) ≤ _ at he
  have hpy : pack y = pack p - pack (p-y) := by ext i; change y i = p i - (p i-y i); ring
  have hny : coeffNorm y ≤ (vnorm + ev) * coeffNorm z := by
    calc
      _ ≤ coeffNorm p + coeffNorm (p-y) := by
        unfold coeffNorm
        rw [hpy]
        exact norm_sub_le _ _
      _ ≤ _ := by linarith only [hv,he]
  have hvan : ∀ f, plQuad y f = 0 := plQuad_decomposable a b
  have hdiff := plQuad_perturbation p y
  simp only [hvan, sub_zero] at hdiff
  have hround : coeffNorm (fun f => quadEval Q z f - plQuad p f) ≤ rounding * coeffNorm z ^ 2 := by
    exact (rounded_quad_error V Q z).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  have split : pack (quadEval Q z) =
      pack (fun f => quadEval Q z f - plQuad p f) + pack (plQuad p) := by
    ext i
    change quadEval Q z i = (quadEval Q z i - plQuad p i) + plQuad p i
    ring
  have hns : coeffNorm (quadEval Q z) ≤ coeffNorm (fun f => quadEval Q z f - plQuad p f) +
      coeffNorm (plQuad p) := by
    unfold coeffNorm
    rw [split]
    exact norm_add_le _ _
  have hb := mul_le_mul he (add_le_add hv hny)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans he)
  linarith only [hns,hround,hdiff,hb]

/-- Evaluate the physical cubed-trace comparison directly from the rounded
matrix coefficients, using their finite Frobenius costs for both terms. -/
theorem polynomial_trace_upper {k : ℕ} {ρ : Type*} [Fintype ρ] (T z : Fin k → ℂ)
    (L : Fin k → ρ → ℂ) (Q : ρ → Mon2 k → ℂ) {rem normL dQ : ℝ}
    (hr : coeffNorm (residual T L Q) ≤ rem)
    (hL : coeffNorm (fun ij : Fin k × ρ => L ij.1 ij.2) ≤ normL)
    (hquad : coeffNorm (quadEval Q z) ≤ dQ * coeffNorm z ^ 2) :
    ‖traceEval T z‖ ^ 3 ≤ (rem + normL * dQ) * coeffNorm z ^ 3 := by
  have hres := residual_bound T z L Q hr
  have hbil := bilinear_bound L z (quadEval Q z)
  have hlz := mul_le_mul_of_nonneg_right hL (show 0 ≤ coeffNorm z from norm_nonneg _)
  have hnorm : 0 ≤ normL := (norm_nonneg _).trans hL
  have hprod := mul_le_mul hlz hquad (norm_nonneg _) (mul_nonneg hnorm (norm_nonneg _))
  have hsum := norm_le_norm_sub_add (traceEval T z ^ 3) (bilinear L z (quadEval Q z))
  rw [norm_pow] at hsum
  linarith only [hsum, hres, hbil, hprod]

/-- The complex row acts linearly, using the coefficients as stored (without
complex conjugation). -/
def rowMap {ι : Type*} [Fintype ι] (a : ι → ℂ) : Vec ι →L[ℂ] ℂ :=
  ∑ i, a i • PiLp.proj 2 (fun _ : ι => ℂ) i

theorem rowMap_apply {ι : Type*} [Fintype ι] (a : ι → ℂ) (x : Vec ι) :
    rowMap a x = ∑ i, a i * x i := by
  simp [rowMap]

def multiplierMap {ι ρ : Type*} [Fintype ι] [Fintype ρ] (L : ι → ρ → ℂ) :
    Vec ι →L[ℂ] (Vec ρ →L[ℂ] ℂ) :=
  ∑ i, (PiLp.proj 2 (fun _ : ι => ℂ) i).smulRight (rowMap (L i))

theorem multiplierMap_apply {ι ρ : Type*} [Fintype ι] [Fintype ρ] (L : ι → ρ → ℂ)
    (z : Vec ι) (q : Vec ρ) : multiplierMap L z q = bilinear L z q := by
  simp only [multiplierMap, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, PiLp.proj_apply, smul_eq_mul, rowMap_apply, bilinear,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem multiplierMap_norm_le {ι ρ : Type*} [Fintype ι] [Fintype ρ] (L : ι → ρ → ℂ) :
    ‖multiplierMap L‖ ≤ coeffNorm (fun ij : ι × ρ => L ij.1 ij.2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro q
  rw [multiplierMap_apply]
  exact bilinear_bound L z q

/-- The explicit 1, 3 and 6 trace multiplicities and single-index subtraction
used by the integer replay for a sorted triple. -/
theorem residual_sorted {n : ℕ} {ρ : Type*} [Fintype ρ] (T : Fin n → ℂ)
    (L : Fin n → ρ → ℂ) (Q : ρ → Mon2 n → ℂ) (i j k : Fin n)
    (hij : i ≤ j) (hjk : j ≤ k) :
    residual T L Q ⟨(i,j,k),hij,hjk⟩ =
      (if i = k then 1 else if i = j ∨ j = k then 3 else 6 : ℂ) * (T i*T j*T k) -
        ((∑ r, L i r * Q r ⟨(j,k),hjk⟩) +
          (if j = i then 0 else ∑ r, L j r * Q r ⟨(i,k),hij.trans hjk⟩) +
          (if k = j then 0 else ∑ r, L k r * Q r ⟨(i,j),hij⟩)) := by
  rw [residual_by_splits]
  rcases lt_or_eq_of_le hij with h | rfl <;> rcases lt_or_eq_of_le hjk with h' | rfl
  · simp [splits, h.ne, h.ne', h'.ne, h'.ne', (h.trans h').ne, (h.trans h').ne']
    ring
  · simp [splits, h.ne, h.ne']
    ring
  · simp [splits, h'.ne, h'.ne']
    ring
  · simp [splits]
    ring

#print axioms residual_sorted

/-- A Gaussian integer numerator interpreted at its exact product denominator. -/
def gaussAt (d : ℕ) (a : ℤ × ℤ) : ℂ := ⟨(a.1 : ℝ)/d, (a.2 : ℝ)/d⟩

/-- A cross-multiplied integer energy bound supplies the coefficient norm at
the stated scale, including the cubic denominator S³ and a cap measured at S. -/
theorem gauss_coeffNorm_le {ι : Type*} [Fintype ι] (a : ι → ℤ × ℤ)
    {d s cap : ℕ} (hd : 0 < d) (hs : 0 < s)
    (h : (∑ i, ((a i).1.natAbs^2 + (a i).2.natAbs^2))*s^2 ≤ (cap*d)^2) :
    coeffNorm (fun i => gaussAt d (a i)) ≤ (cap : ℝ) / s := by
  have he : coeffNorm (fun i => gaussAt d (a i))^2 =
      ((∑ i, ((a i).1.natAbs^2 + (a i).2.natAbs^2) : ℕ) : ℝ) / (d : ℝ)^2 := by
    rw [coeffNorm_sq, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp [gaussAt, Complex.sq_norm, Complex.normSq_apply, Nat.cast_natAbs, Int.cast_abs, sq_abs,
      ← sq, div_pow, add_div]
  have hcast : ((∑ i, ((a i).1.natAbs^2 + (a i).2.natAbs^2) : ℕ) : ℝ) * (s : ℝ)^2 ≤
      ((cap : ℝ)*(d : ℝ))^2 := by exact_mod_cast h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change coeffNorm (fun i => gaussAt d (a i))^2 ≤ _
  rw [he, div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa [mul_pow, mul_comm] using hcast

#print axioms gauss_coeffNorm_le

#print axioms pack_apply
#print axioms coeffNorm_sq
#print axioms eval_bound
#print axioms bilinear_bound
#print axioms mon2_bound
#print axioms mon3_bound
#print axioms collect_eval
#print axioms traceSquare_eval
#print axioms residual_eval
#print axioms residual_bound
#print axioms collect_pair
#print axioms collect_triple
#print axioms residual_by_splits
#print axioms matrix_eval_bound
#print axioms plQuad_decomposable
#print axioms plBilin_bound
#print axioms plQuad_perturbation
#print axioms rawQuad_eval
#print axioms rounded_quad_error
#print axioms quad_bound_on_physical
#print axioms polynomial_trace_upper
#print axioms rowMap_apply
#print axioms multiplierMap_apply
#print axioms multiplierMap_norm_le

end
end MUBFullBridge.PhysicalCubicWitness
