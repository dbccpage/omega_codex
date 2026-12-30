import Gln.GaussianModel.Arakelov.Hodge.ChernForms.ChernWeil

noncomputable section
namespace Arakelov.Hodge.Calculus
open Matrix Finset
open scoped Kronecker
variable {A I J : Type} [Ring A] [Algebra ℂ A] (C : Calculus A) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

class Super : Prop where
  even {x} (y) : C.par x = x → Commute x y
  odd {x y} : C.par x = -x → C.par y = -y → x * y = -(y * x)

variable (I) in
def matrix : Calculus (Matrix I I A) where
  d := C.d.mapMatrix
  par := C.par.mapMatrix
  d_mul _ _ := by ext; simp [mul_apply, C.d_mul, sum_add_distrib]
  d_d _ := by ext; simp
  par_d _ := by ext; simp

@[simp] theorem matrix_d (p : Matrix I I A) (i j) : (C.matrix I).d p i j = C.d (p i j) := rfl

def Even (p : Matrix I J A) : Prop := ∀ i j, C.par (p i j) = p i j

def ch (k : ℕ) (p : Matrix I I A) : A := (p * (C.matrix I).curvature₂ p ^ k).trace

variable {C} {p : Matrix I I A} {q : Matrix J J A} {ℓ : A →ₗ[ℂ] ℂ} (k : ℕ)

theorem Even.par (h : C.Even p) : (C.matrix I).par p = p := Matrix.ext h

theorem chernForm_fromBlocks : C.ch k (fromBlocks p 0 0 q) = C.ch k p + C.ch k q := by
  have : (C.matrix _).d (fromBlocks p 0 0 q) = fromBlocks ((C.matrix _).d p) 0 0 ((C.matrix _).d q) := by ext (_ | _) (_ | _) <;> simp
  simp [ch, curvature₂, this, fromBlocks_multiply, fromBlocks_diagonal_pow, trace]

@[simp] theorem chernForm_zero : C.ch k (0 : Matrix I I A) = 0 := by simp [ch]

theorem chernForm_succ (i : p * p = p) : C.ch (k + 1) p = ((C.matrix I).curvature₂ p ^ (k + 1)).trace := by simp [ch, pow_succ', curvature₂, ← mul_assoc, i]

variable [s : C.Super]

theorem isTrace (h : ∀ a, ℓ (C.d a) = 0) : (C.matrix I).IsTrace (ℓ ∘ₗ traceLinearMap I ℂ A) where
  closed _ := by simp [trace, h]
  even _ e := congrArg ℓ (sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => s.even _ (congrFun₂ e j i)))
  odd {x y} e f := by
    simp only [LinearMap.comp_apply, traceLinearMap_apply, trace, diag_apply, mul_apply, ← map_neg, ← sum_neg_distrib]
    exact congrArg ℓ (sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => s.odd (congrFun₂ e j i) (congrFun₂ f i j)))

theorem d_chernForm (e : C.Even p) (i : p * p = p) : C.d (C.ch k p) = 0 := by
  have comm (x : Matrix I I A) : (p * x).trace = (x * p).trace := sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => s.even _ (e j i))
  have rule := d_idem e.par i
  have one : Commute p ((C.matrix I).d p * (C.matrix I).d p) := by simp [Commute, SemiconjBy, mul_assoc, rule, mul_sub]; simp [← mul_assoc, rule, sub_mul]
  have z : (C.matrix I).d (((C.matrix I).d p * (C.matrix I).d p) ^ k) = 0 := by clear * -; induction k <;> simp [pow_succ, d_mul, *]
  rw [ch, curvature₂, mul_assoc, one.mul_pow, ← mul_assoc, ← pow_succ', IsIdempotentElem.pow_succ_eq _ i]
  refine (map_sum ..).trans (show ((C.matrix I).d (p * _)).trace = 0 from ?_)
  rw [d_mul, z, mul_zero, add_zero]
  replace one := one.pow_right k
  generalize (_ : Matrix I I A) ^ k = y at one ⊢
  generalize (C.matrix I).d p = x at rule ⊢
  have a := congr(($rule * y).trace)
  have b := congr((p * ($rule * y)).trace)
  rw [mul_assoc, one.eq, ← mul_assoc x] at a b
  rw [← mul_assoc p] at b
  simp only [← comm, sub_mul, mul_sub, ← mul_assoc, i, trace_sub, sub_self] at a b
  simpa [b] using a.symm

theorem chernForm_swap (h : ∀ a, ℓ (C.d a) = 0) {u : Matrix I J A} {v : Matrix J I A} (a : C.Even u) (b : C.Even v) (hu : u * (v * u) = u) (hv : v * u * v = v) :
    ℓ (C.ch k (u * v)) = ℓ (C.ch k (v * u)) := by
  have x : C.Even (fromBlocks (0 : Matrix I I A) u 0 (0 : Matrix J J A)) := by rintro (_ | _) (_ | _) <;> simp [a _ _]
  have y : C.Even (fromBlocks (0 : Matrix I I A) 0 v (0 : Matrix J J A)) := by rintro (_ | _) (_ | _) <;> simp [b _ _]
  suffices ∀ u v : Matrix (I ⊕ J) (I ⊕ J) A, C.Even u → C.Even v → u * (v * u) = u → v * u * v = v → ℓ (C.ch k (u * v)) = ℓ (C.ch k (v * u)) by
    simpa [fromBlocks_multiply, hu, hv, chernForm_fromBlocks] using this _ _ x y
  intro u v x y hu hv
  obtain _ | k := k
  · simpa [ch] using (isTrace h).even v x.par
  rw [chernForm_succ _ (by rw [mul_assoc, ← mul_assoc v, hv]), chernForm_succ _ (by rw [← mul_assoc, hv])]
  exact (isTrace h).trace_curvature_pow_mul_comm x.par y.par hu hv k

theorem chernForm_add (h : ∀ a, ℓ (C.d a) = 0) {q : Matrix I I A} (a : C.Even p) (b : C.Even q) (i : p * p = p) (j : q * q = q) (l : p * q = 0) (r : q * p = 0) :
    ℓ (C.ch k (p + q)) = ℓ (C.ch k p) + ℓ (C.ch k q) := by
  simpa [fromBlocks_multiply, i, j, l, r, chernForm_fromBlocks] using chernForm_swap k h (u := fromBlocks p q 0 (0 : Matrix I I A)) (v := fromBlocks p 0 q (0 : Matrix I I A))
    (by rintro (_ | _) (_ | _) <;> simp [a _ _, b _ _]) (by rintro (_ | _) (_ | _) <;> simp [a _ _, b _ _])

theorem chernForm_kronecker_line {c : A} (a : C.Even p) (b : C.Even q) (i : p * p = p) (j : q * q = q) (e : C.par c = c) (line : (C.matrix J).curvature₂ q = c • q) (one : q.trace = 1) :
    C.ch k (p ⊗ₖ q) = ∑ t ∈ antidiagonal k, k.choose t.1 • (c ^ t.1 * C.ch t.2 p) := by
  have mul {x x' : Matrix I I A} {y y' : Matrix J J A} (h : C.Even y ∨ C.Even x') : x ⊗ₖ y * x' ⊗ₖ y' = (x * x') ⊗ₖ (y * y') := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp only [mul_apply, kronecker_apply, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Commute.mul_mul_mul_comm (h.elim (fun h => s.even _ (h ..)) fun h => (s.even _ (h ..)).symm) ..
  have der : (C.matrix _).d (p ⊗ₖ q) = (C.matrix _).d p ⊗ₖ q + p ⊗ₖ (C.matrix _).d q := by ext; simp [C.d_mul, a _ _]
  have z {I : Type} [Fintype I] [DecidableEq I] {q : Matrix I I A} (e : C.Even q) (i : q * q = q) : q * (C.matrix _).d q * q = 0 := by
    rw [mul_assoc, d_idem e.par i, mul_sub, ← mul_assoc, i, sub_self]
  have cross : p ⊗ₖ (q * (C.matrix _).d q) * (C.matrix _).d p ⊗ₖ q = 0 := by
    rw [show (C.matrix _).d p ⊗ₖ q = (1 : Matrix I I A) ⊗ₖ q * (C.matrix _).d p ⊗ₖ q by rw [mul (.inl b), j, one_mul], ← mul_assoc,
      mul (x' := 1) (.inr (by simp [Even, one_apply])), z b j]; simp
  have eq : (C.matrix _).curvature₂ (p ⊗ₖ q) = (scalar I c * p + (C.matrix _).curvature₂ p) ⊗ₖ q := by
    simp only [curvature₂, der, mul_add, add_mul, mul (.inl b), mul (.inr a), i, j, cross, z a i] at line ⊢
    rw [line]; ext; simp [add_mul, ← mul_assoc, (s.even _ e).eq, add_comm, (s.even _ e).right_comm]
  have left : p * (C.matrix _).curvature₂ p = (C.matrix _).curvature₂ p := by simp [curvature₂, ← mul_assoc, i]
  have central (x) := scalar_commute (n := I) c (fun _ => s.even _ e) x
  have pow : p ⊗ₖ q * (C.matrix _).curvature₂ (p ⊗ₖ q) ^ k = ((scalar I c + (C.matrix _).curvature₂ p) ^ k * p) ⊗ₖ q := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, eq, mul (.inl b), j, pow_succ, mul_assoc, mul_assoc, mul_add, left, ← (central p).left_comm, i, add_mul, curvature_mul_idempotent a.par i]
  rw [ch, pow, trace_kronecker, one, mul_one, (central _).add_pow', Finset.sum_mul, trace_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, trace_smul, mul_assoc, ← (Commute.pow_right (left.trans (curvature_mul_idempotent a.par i).symm) _).eq, ← map_pow, scalar_apply, ← smul_eq_diagonal_mul, trace_smul]; rfl

end Arakelov.Hodge.Calculus
