import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Basic
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Frame
open ComplexConjugate
open scoped Kronecker

variable {ι κ τ Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

def Cont (v : ι → Y → ℂ) (w : κ → Y → ℂ) : Prop := ∀ i j, Continuous fun y => v i y * conj (w j y)

structure Good (v : ι → Y → ℂ) : Prop where
  ne : ∀ y, ∃ i, v i y ≠ 0
  cont : Cont v v

variable {v : ι → Y → ℂ} {w : κ → Y → ℂ} {u : τ → Y → ℂ}

theorem Cont.symm (h : Cont v w) : Cont w v := fun i j => (h j i).star.congr fun y => by simp [mul_comm]

theorem Good.comp (h : Good v) (f : C(Y', Y)) : Good fun i y => v i (f y) := ⟨fun _ => h.ne _, fun i j => (h.cont i j).comp f.2⟩

theorem Good.mul (hv : Good v) (hw : Good w) : Good fun (i : ι × κ) y => v i.1 y * w i.2 y := by
  refine ⟨fun y => ?_, fun i j => ((hv.cont i.1 j.1).mul (hw.cont i.2 j.2)).congr fun y => by simp; ring⟩
  obtain ⟨i, hi⟩ := hv.ne y
  obtain ⟨j, hj⟩ := hw.ne y
  exact ⟨(i, j), mul_ne_zero hi hj⟩

theorem Good.pow (hv : Good v) (k : ℕ) : Good fun i y => v i y ^ k :=
  ⟨fun y => (hv.ne y).imp fun _ => pow_ne_zero _, fun i j => ((hv.cont i j).pow k).congr fun y => by simp [mul_pow]⟩

variable [Fintype ι] [Fintype κ] [Fintype τ]

def den (v : ι → Y → ℂ) (y : Y) : ℂ := ∑ i, v i y * conj (v i y)

theorem Good.den_ne (h : Good v) (y : Y) : den v y ≠ 0 := by
  obtain ⟨i, hi⟩ := h.ne y
  simp only [den, Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  exact (Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, by simpa⟩).ne'

def mat (hv : Good v) (h : Cont v w) : Matrix ι κ C(Y, ℂ) := Matrix.of fun i j =>
  ⟨fun y => v i y * conj (w j y) / den v y, (h i j).div (continuous_finset_sum _ fun i _ => hv.cont i i) hv.den_ne⟩

omit [Fintype κ] in
@[simp] theorem mat_apply (hv : Good v) (h : Cont v w) (i j y) : mat hv h i j y = v i y * conj (w j y) / den v y := rfl

omit [Fintype τ] in
theorem mat_mul (hv : Good v) (hw : Good w) (h : Cont v w) (h' : Cont w u) (h'' : Cont v u) : mat hv h * mat hw h' = mat hv h'' := by
  ext i k y
  have : (∑ j, w j y * conj (w j y)) / den w y = 1 := div_self (hw.den_ne y)
  rw [← one_mul (mat hv h'' i k y), ← this, Finset.sum_div, Finset.sum_mul, Matrix.mul_apply, ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

def lb (hv : Good v) : K Y := cls (mat hv hv.cont) (mat_mul ..)

theorem cls_congr {R : Type} [CommRing R] {e f : Matrix ι ι R} {he hf} (h : e = f) : cls e he = cls f hf := by subst h; rfl

theorem lb_eq (hv : Good v) (hw : Good w) (h : Cont v w) : lb hv = lb hw :=
  cls_eq _ _ (mat hv h) (mat hw h.symm) (mat_mul ..) (mat_mul ..)

theorem pull_lb (hv : Good v) (f : C(Y', Y)) : pull f (lb hv) = lb (hv.comp f) := (map_cls _ _).trans (cls_congr rfl)

theorem lb_eq_one (hv : Good v) (s : Y → ℂ) (h0 : ∀ y, s y ≠ 0) (h1 : Continuous fun y => s y * conj (s y))
    (h : ∀ i, Continuous fun y => v i y * conj (s y)) : lb hv = 1 := by
  have hs : Good fun _ : Unit => s := ⟨fun y => ⟨(), h0 y⟩, fun _ _ => h1⟩
  rw [lb_eq hv hs fun i _ => h i]
  refine (cls_congr ?_).trans (cls_one.trans (by simp))
  ext i j y
  simp [den, h0]

theorem lb_of_continuous (hv : Good v) (h : ∀ i, Continuous (v i)) : lb hv = 1 :=
  lb_eq_one hv (fun _ => 1) (by simp) continuous_const (by simpa using h)

theorem lb_mul (hv : Good v) (hw : Good w) : lb (hv.mul hw) = lb hv * lb hw := by
  have h : mat (hv.mul hw) (hv.mul hw).cont = mat hv hv.cont ⊗ₖ mat hw hw.cont := by
    ext i j y
    have : den (fun (i : ι × κ) y => v i.1 y * w i.2 y) y = den v y * den w y := by
      simp only [den, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp [this]; ring
  exact (cls_congr h).trans (cls_kronecker _ _ (by rw [← h, mat_mul]))

theorem lb_pow (hv : Good v) (k : ℕ) : lb (hv.pow k) = lb hv ^ k := by
  induction k with
  | zero => exact (lb_of_continuous _ fun i => by simpa using continuous_const).trans (pow_zero _).symm
  | succ k ih =>
    rw [pow_succ (lb hv), ← ih, ← lb_mul]
    exact lb_eq _ _ fun i j => (((hv.cont i j.1).pow k).mul (hv.cont i j.2)).congr fun y => by simp; ring

theorem lb_nilpotent [CompactSpace Y] [T2Space Y] (hv : Good v) : (lb hv - 1) ^ Fintype.card ι = 0 := by
  have hc (i) : Continuous fun y => Complex.normSq (v i y) :=
    (Complex.continuous_re.comp (hv.cont i i)).congr fun y => by simp [Complex.mul_conj]
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine prod_eq_zero (fun i => ⋂ j, {y | Complex.normSq (v j y) ≤ Complex.normSq (v i y)})
    (fun i => isClosed_iInter fun j => isClosed_le (hc j) (hc i)) (fun y => ?_) _ fun i => ?_
  · have := (hv.ne y).nonempty
    simpa using Finite.exists_max fun i => Complex.normSq (v i y)
  · rw [map_sub, map_one, pull_lb, sub_eq_zero]
    refine lb_eq_one _ (fun y => v i y.1) (fun y => ?_) ((hv.cont i i).comp continuous_subtype_val)
      fun j => (hv.cont j i).comp continuous_subtype_val
    obtain ⟨j, hj⟩ := hv.ne y
    exact Complex.normSq_pos.1 ((Complex.normSq_pos.2 hj).trans_le (Set.mem_iInter.1 y.2 j))

theorem torsion_of_nilpotent {R : Type} [CommRing R] {L : R} {p N : ℕ} (h : L ^ p = 1) (hN : (L - 1) ^ N = 0) :
    p ^ N • (L - 1) = 0 := by
  obtain ⟨r, hr⟩ := sq_dvd_add_pow_sub_sub (L - 1) 1 p
  rw [add_sub_cancel, h, one_pow, one_pow] at hr
  have (k : ℕ) : (p : R) ^ k * (L - 1) = (L - 1) ^ k * (-r) ^ k * (L - 1) := by
    induction k with
    | zero => simp
    | succ k ih => linear_combination p * ih - (L - 1) ^ k * (-r) ^ k * hr
  rw [nsmul_eq_mul, Nat.cast_pow, this, hN, zero_mul, zero_mul]

theorem lb_torsion [CompactSpace Y] [T2Space Y] (hv : Good v) {p : ℕ} (h : ∀ i, Continuous fun y => v i y ^ p) :
    p ^ Fintype.card ι • (lb hv - 1) = 0 :=
  torsion_of_nilpotent ((lb_pow hv p).symm.trans (lb_of_continuous _ h)) (lb_nilpotent hv)

end ArtinAllFields.ComplexKTheory.Frame
