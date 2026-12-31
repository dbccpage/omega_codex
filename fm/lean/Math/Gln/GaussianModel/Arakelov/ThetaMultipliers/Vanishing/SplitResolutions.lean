import Gln.GaussianModel.Varieties.Jets.FreeComplex

noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties.Jets Matrix

attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {A σ ι κ μ : Type} [Ring A] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {s : Scale A σ} {c c' : ℕ} {a b e : ℤ} {f : Matrix ι κ A} {g : Matrix κ μ A} {tw : ℕ → ℤ}

variable (s c a b f) in
def Quasi : Prop := s.Maps a b f ∧ ∀ j, ∃ h : Matrix κ ι A, s.Maps b (a + c) h ∧ f * h * f = s.pow ι j c * f

theorem quasi_left (h : s.Splits c a b e f g) : Quasi s c a b f := ⟨h.left, fun j => by
  obtain ⟨u, v, -, q, w⟩ := h.out j
  exact ⟨v, q, by rw [s.pow_comm, ← w]; simp [Matrix.mul_add, ← Matrix.mul_assoc, h.zero]⟩⟩

theorem quasi_right (h : s.Splits c a b e f g) : Quasi s c b e g := ⟨h.right, fun j => by
  obtain ⟨u, v, p, -, w⟩ := h.out j
  exact ⟨u, p, by rw [← w]; simp [Matrix.add_mul, Matrix.mul_assoc, h.zero]⟩⟩

theorem splits_mono (h : s.Splits c a b e f g) (l : c ≤ c') : s.Splits c' a b e f g := ⟨h.1, h.2, h.3, fun j => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨u, v, p, q, w⟩ := h.out j
  refine ⟨u * s.pow κ j k, v * s.pow ι j k, p.mul (s.maps_pow j (by omega)), q.mul (s.maps_pow j (by omega)), ?_⟩
  rw [s.pow_add, ← w, Matrix.mul_assoc v, s.pow_comm]; simp [Matrix.add_mul, Matrix.mul_assoc]⟩

theorem splits_cast (h : s.Splits c a b e f g) {a' b' e'} (k : b - a = b' - a' ∧ e - b = e' - b' := by grind) : s.Splits c a' b' e' f g :=
  ⟨h.1.cast, h.2.cast, h.3, fun j => (h.out j).imp fun _ => .imp fun _ h => ⟨h.1.cast, h.2.1.cast, h.2.2⟩⟩

theorem Quasi.exists_left (h : Quasi s c a b f) : ∃ d : Matrix (σ × ι) ι A, s.Splits c (a - c) a b d f := by
  choose u p w using h.2
  let k (j) := s.pow ι j c - f * u j
  refine ⟨.of fun i => k i.1 i.2, fun i => (((s.maps_pow i.1 rfl).sub (h.1.mul (p i.1))).cast : s.Maps (a - c) a _) i.2,
    h.1, funext fun i => congrFun (show k i.1 * f = 0 by simp [k, Matrix.sub_mul, w]) i.2,
    fun j => ⟨u j, .submatrix (1 : Matrix (σ × ι) (σ × ι) A) (j, ·) id, p j, fun _ _ => ((s.maps_one (a := 0)).cast : s.Maps a (a - c + c) _) _ _, add_eq_of_eq_sub' ?_⟩⟩
  ext; rw [mul_apply]; simp [one_apply, k]

theorem Quasi.exists_right (h : Quasi s c a b f) : ∃ d : Matrix κ (σ × κ) A, s.Splits c a b (b + c) f d := by
  choose u p w using h.2
  let k (j) := s.pow κ j c - u j * f
  refine ⟨.of fun i l => k l.1 i l.2, h.1, fun i l => (s.maps_pow l.1 rfl).sub ((p l.1).mul (h.1.cast : s.Maps (a + c) (b + c) f)) i l.2,
    funext₂ fun i l => congrFun₂ (show f * k l.1 = 0 by simp [k, Matrix.mul_sub, ← Matrix.mul_assoc, w, s.pow_comm]) i l.2,
    fun j => ⟨.submatrix (1 : Matrix (σ × κ) (σ × κ) A) id (j, ·), u j, fun _ _ => s.maps_one _ _, p j, add_eq_of_eq_sub ?_⟩⟩
  ext; rw [mul_apply]; simp [one_apply, k]

abbrev cons (L : Cx s tw) {V : Idx} {d : Matrix (L.V 0) V A} (h : s.Splits c (tw 1) (tw 0) a (L.d 0) d) : Cx s (·.casesOn a tw) :=
  ⟨(·.casesOn V L.V), (·.casesOn d L.d), (·.casesOn h.right L.maps), (·.casesOn h.zero L.d_d)⟩

variable (c) in
def Local (L : Cx s tw) : Prop := ∀ p, s.Splits c (tw (p + 2)) (tw (p + 1)) (tw p) (L.d (p + 1)) (L.d p)

theorem Local.cons {L : Cx s tw} (k : Local c L) {V : Idx} {d : Matrix (L.V 0) V A} (h : s.Splits c (tw 1) (tw 0) a (L.d 0) d) : Local c (cons L h)
  | 0 => h
  | p + 1 => k p

theorem Local.split {L : Cx s tw} (k : Local c L) (n) : L.Split (c + c) n := fun j => by
  choose u v p q w using (k · |>.out j)
  have x (i) : L.d i * u i * L.d i = s.pow _ j c * L.d i := by rw [← w]; simp [Matrix.add_mul, Matrix.mul_assoc, L.d_d]
  have y (i) : L.d (i + 1) * v i * L.d (i + 1) = s.pow _ j c * L.d (i + 1) := by rw [s.pow_comm, ← w]; simp [Matrix.mul_add, ← Matrix.mul_assoc, L.d_d]
  let h : ∀ i, Matrix (L.V i) (L.V (i + 1)) A | 0 => s.pow (L.V 0) j c * u 0 | i + 1 => v i * (L.d (i + 1) * u (i + 1))
  refine ⟨h, fun | 0 => (s.maps_pow j rfl).mul (p 0).cast | i + 1 => (q i).mul (((L.maps (i + 1)).mul (p (i + 1))).cast (by grind)), fun i _ => ?_⟩
  rw [s.pow_add]; nth_rw 2 [← w]; rw [Matrix.mul_add]; congr 1
  · obtain _ | i := i
    · simp only [h, ← Matrix.mul_assoc, s.pow_comm j c (L.d 0)]
    · simp only [h, ← Matrix.mul_assoc, y]
  · simp only [h]; rw [Matrix.mul_assoc, x, ← Matrix.mul_assoc, ← s.pow_comm, Matrix.mul_assoc]

variable (s c) in
structure Ray where
  V : ℕ → Idx
  d (q) : Matrix (V q) (V (q + 1)) A
  splits (q) : s.Splits c 0 c (c + c) (d q) (d (q + 1))

variable (s c) in
structure Step where
  {U V : Idx}
  {src tgt : ℤ}
  {d : Matrix U V A}
  quasi : Quasi s c src tgt d

namespace Step
variable (x : Step s c)

def left : ℕ → Step s c := Nat.rec x fun _ y => .mk (U := .of _) (quasi_left y.quasi.exists_left.choose_spec)
def right : ℕ → Step s c := Nat.rec x fun _ y => .mk (V := .of _) (quasi_right y.quasi.exists_right.choose_spec)

abbrev cx : Cx s (x.left · |>.tgt) := ⟨(x.left · |>.V), (x.left · |>.d), (x.left · |>.quasi.1), fun p => (x.left p).quasi.exists_left.choose_spec.zero⟩

theorem local_complex : Local c x.cx := fun p => (x.left p).quasi.exists_left.choose_spec

theorem tgt_left (p : ℕ) : (x.left (p + 1)).tgt = x.src - p * c := by
  induction p with
  | zero => simp; rfl
  | succ p h => change (x.left (p + 1)).tgt - c = _; grind

def ray : Ray s c := ⟨(x.right · |>.V), fun q => (x.right (q + 1)).d, fun q => splits_cast (x.right (q + 1)).quasi.exists_right.choose_spec
  ⟨show (x.right q).tgt + c - (x.right q).tgt = _ by simp, by simp⟩⟩

theorem splits_ray : s.Splits c x.src x.tgt (x.tgt + c) x.d (x.ray.d 0) := x.quasi.exists_right.choose_spec

end Step
end Arakelov.Theta.Core
