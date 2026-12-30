import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.CountableConstants
import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.RelationModule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties GaussianVarieties.Jets MulOpposite
open GaussianVarieties.Heart (Toric toric)

variable {R : Type} [Ring R] [Algebra Qbar R] {r c : ℕ} {a b e t : ℤ} {U V W Z : Idx}

theorem pow_mul {A σ ι κ : Type} [Ring A] [Fintype ι] [DecidableEq ι] (s : Scale A σ) (j) (m : Matrix ι κ A) : s.pow ι j c * m = s.axis j ^ c • m :=
  Matrix.ext (Matrix.diagonal_mul _ m)

theorem Linear.exists_tate (Θ : Linear R r) (t : ℤ) : ∃ Ξ : Tate R r, Ξ.1 = Θ ∧ t ≤ Ξ.t ∧ Ξ.Generates := by
  obtain ⟨n, l⟩ := exists_nat_gt t
  have d : (toric R r).Maps (-2) (-1) (Θ.L.d 0) := (Θ.L.maps 0).cast
  choose u p w using (quasi_right (Θ.resolves.splits 0)).2
  replace p (j) : (toric R r).Maps (-1) (-2 + Θ.b) (u j) := (p j).cast
  let k (j) := (toric R r).pow (Θ.L.V 0) j Θ.b - u j * Θ.L.d 0
  let V : Idx := .of ((Fin (r + 1) × List.Vector (Fin (r + 1)) n) × Θ.L.V 0)
  let gen : Matrix (Θ.L.V 0) V (Toric R r) := .of fun i x => (x.1.2.1.map (toric R r).axis).prod * k x.1.1 i x.2
  have word (l : List (Fin (r + 1))) : (l.map (toric R r).axis).prod ∈ (toric R r).deg l.length ∧ ∀ f, Commute (l.map (toric R r).axis).prod f :=
    l.rec ⟨(toric R r).one_mem, .one_left⟩ fun j l h =>
      ⟨(congrArg (toric R r).deg (by simp [add_comm])).le ((toric R r).mul_mem ((toric R r).axis_mem j) h.1),
        fun f => ((toric R r).central j f).mul_left (h.2 f)⟩
  have pick (j) (l : List _) (h : l.length = n) : ∃ v : Matrix V (Θ.L.V 0) _, (toric R r).Maps 0 0 v ∧ gen * v = (l.map (toric R r).axis).prod • k j :=
    ⟨.submatrix (1 : Matrix V V _) id ((j, ⟨l, h⟩), ·), fun _ _ => Scale.maps_one _ _, by ext1; rw [Matrix.mul_apply]; simp [Matrix.one_apply, gen]⟩
  have first : (toric R r).Splits (n + Θ.b) (-2) (-1) (n + Θ.b - 1) (Θ.L.d 0) gen := by
    refine ⟨d, fun i x => ?_, Matrix.ext fun i x => ?_, fun j => ?_⟩
    · exact (congrArg (toric R r).deg (by rw [x.1.2.2]; ring)).le ((toric R r).mul_mem (word _).1
        ((((toric R r).maps_pow _ rfl).sub ((p _).mul (d.cast : (toric R r).Maps _ (-1 + Θ.b) _))) i x.2))
    · have : Θ.L.d 0 * k x.1.1 = 0 := by simp only [k, Matrix.mul_sub, ← Matrix.mul_assoc, w, Scale.pow_comm, sub_self]
      simpa only [gen, Matrix.mul_apply, Finset.mul_sum, ((word _).2 _).left_comm, Matrix.zero_apply, mul_zero, Matrix.of_apply] using
        congr((x.1.2.1.map (toric R r).axis).prod * $this i x.2)
    obtain ⟨v, m, e⟩ := pick j (.replicate n j) (by simp)
    refine ⟨v, (toric R r).pow _ j n * u j, m.cast, ((toric R r).maps_pow j rfl).mul (p j).cast, ?_⟩
    rw [e, List.map_replicate, List.prod_replicate, Scale.pow_add, Matrix.mul_assoc, pow_mul, pow_mul, ← smul_add, sub_add_cancel]
  let x : Step (toric R r) (n + Θ.b) := ⟨quasi_right first⟩
  exact ⟨⟨Θ, x.ray, gen, by simp, first, x.splits_ray⟩, rfl, by dsimp only; omega, fun j => ⟨u j, fun l h => pick j l (by dsimp only at h; omega)⟩⟩

theorem exists_column {f : Matrix U V _} {g : Matrix V W _} {u : Matrix V Z _} (h : (toric R r).Splits c a b e f g) (m : (toric R r).Maps b t u) (z : f * u = 0)
    (l : e + (r + 1) * c < t) (l' : b < t) : ∃ w : Matrix W Z _, (toric R r).Maps e t w ∧ g * w = u := by
  let s : Scale (Toric R r)ᵐᵒᵖ (Fin (r + 1)) := ⟨fun a => ((toric R r).deg a).comap (opAddEquiv (α := Toric R r)).symm.toAddMonoidHom, (toric R r).one_mem,
    fun {a b _ _} p q => add_comm b a ▸ (toric R r).mul_mem q p, (op <| (toric R r).axis ·), (toric R r).axis_mem, fun j f => ((toric R r).central j f.unop).op⟩
  let S : Right s (Toric R r) := ⟨(line R r 0).left.comp (RingEquiv.opOp _).symm.toRingHom, (line R r 0).deg, (line R r 0).left_mem⟩
  let T {U V : Idx} (m : Matrix U V (Toric R r)) : Matrix V U (Toric R r)ᵐᵒᵖ := .of fun j i => op (m i j)
  have mul {U V W : Idx} (m : Matrix U V _) (n : Matrix V W _) : T n * T m = T (m * n) := by ext1; simp [T, Matrix.mul_apply]
  have : s.Splits c (t - e) (t - b) (t - a) (T g) (T f) := ⟨fun i j => (h.2.cast : (toric R r).Maps (t - e) (t - b) _) j i,
    fun i j => (h.1.cast : (toric R r).Maps (t - b) (t - a) _) j i, by rw [mul, h.3]; rfl, fun j => by
      obtain ⟨u, v, p, q, w⟩ := h.out j
      refine ⟨T v, T u, fun i j => (q.cast : (toric R r).Maps (t - a) (t - b + c) _) j i, fun i j => (p.cast : (toric R r).Maps (t - b) (t - e + c) _) j i, ?_⟩
      rw [mul, mul, add_comm]
      exact (congrArg T w).trans (by ext1 i k; by_cases e : i = k <;> simp [T, Scale.pow, s, e, Ne.symm, -Heart.toric_axis])⟩
  choose w p q using fun j => Right.exact_splits (S := S) (b := 1) this ((reg_line (b := 0)).congr (e := 0) (funext (line R r 0).left_axis) (by simp [S]))
    (by simp; omega) (by omega) (u · j) (fun i => show _ ∈ (toric R r).deg _ from (sub_zero (t - b)).symm ▸ m i j) (funext fun i => (S.mat_apply ..).trans (congrFun₂ z i j))
  exact ⟨.of fun i j => w j i, fun i j => sub_zero (t - e) ▸ p j i, Matrix.ext fun i j => (S.mat_apply (T g) ..).symm.trans (congrFun (q j) i)⟩

variable {tw : ℕ → ℤ}

def Extends (L : Cx (toric R r) tw) (T : Ray (toric R r) c) (p q : ℕ) (g : ℤ) : Prop :=
  ∀ u : Matrix (L.V (p + 1)) (T.V q) _, (toric R r).Maps (tw (p + 1)) g u → L.d (p + 1) * u = 0 → u * T.d q = 0 →
    ∃ w : Matrix (L.V p) (T.V q) _, (toric R r).Maps (tw p) g w ∧ w * T.d q = 0 ∧ L.d p * w = u

namespace Tate
variable (Θ : Tate R r) {L : Cx (toric R r) tw}

theorem lifts (pos : 0 ≤ Θ.t) (splits : Local c L) (high : ∀ p, tw (p + 1) + Θ.t + r + 4 ≤ t ∧ tw (p + 1) + (r + 1) * c < t) (q : ℕ) :
    ∀ p, Extends L Θ.T (q + p + 1) 0 t → Lifts L Θ.T (p + 1) q (t + q * Θ.c) := by
  have key (p q : ℕ) (h : Extends L Θ.T (p + 1) q (t + q * Θ.c)) : Lifts L Θ.T (p + 1) q (t + q * Θ.c) := fun z m u v => by
    choose y a b using fun i => (Θ.fine (reg_line (b := -(r + 4))).mono pos).exact q q.zero_le (t + q * Θ.c - tw (p + 1) - (r + 4)) (by grind) (z i)
      (fun j => (congrArg (toric R r).deg (by ring)).le (m i j)) (funext fun j => (Right.mat_apply ..).trans (congrFun₂ v i j))
    replace a : (toric R r).Maps (tw (p + 1)) (t + q * Θ.c) (.of y) := fun i j => (congrArg (toric R r).deg (by ring)).le (a i j)
    replace b : Matrix.of y * Θ.T.d q = z := Matrix.ext fun i j => (Right.mat_apply ..).symm.trans (congrFun (b i) j)
    obtain ⟨w, m, x, e⟩ := h _ ((L.maps _).mul a) (by rw [← Matrix.mul_assoc, L.d_d]; simp) (by rw [Matrix.mul_assoc, b, u])
    exact ⟨_, a.sub m, by rw [Matrix.mul_sub, e, sub_self], by rw [Matrix.sub_mul, b, x, sub_zero]⟩
  induction q with
  | zero => exact fun p h => key p 0 (by simpa using h)
  | succ q ih =>
    refine fun p h => key _ _ fun u m x y => ?_
    obtain ⟨v, n, z, rfl⟩ := ih (p + 1) (by rwa [← add_assoc, add_right_comm q]) u (m.cast (by push_cast; ring)) x y
    have : 0 ≤ (q * Θ.c : ℤ) := by positivity
    obtain ⟨w, o, rfl⟩ := exists_column (splits (p + 1)) n z (by have := high p; omega) (by have := high (p + 1); omega)
    exact ⟨w * Θ.T.d q, o.mul ((Θ.T.splits q).1.cast (by push_cast; ring)), by rw [Matrix.mul_assoc, (Θ.T.splits q).3]; simp, (Matrix.mul_assoc ..).symm⟩

def stacked (V : Idx) (w : ℕ) : Matrix (Idx.of (Fin (r + 1) × V)) V (Toric R r) := .of fun i => (toric R r).pow V i.1 w i.2

theorem maps_stacked (w : ℕ) : (toric R r).Maps (a - w) a (stacked V w) := fun i => (toric R r).maps_pow i.1 (by simp) i.2

theorem splits_low (w : ℕ) : (toric R r).Splits (w + Θ.c) (-1 - w) Θ.t (Θ.t + Θ.c) (stacked (Θ.L.V 0) w * Θ.gen) (Θ.T.d 0) :=
  ⟨(maps_stacked w).mul Θ.second.1, Θ.second.2, by rw [Matrix.mul_assoc, Θ.second.3]; simp, fun j => by
    obtain ⟨u, v, p, q, e⟩ := Θ.second.out j
    let k := Matrix.submatrix (1 : Matrix (Fin (r + 1) × Θ.L.V 0) (Fin (r + 1) × Θ.L.V 0) (Toric R r)) (j, ·) id
    have : k * stacked (R := R) (Θ.L.V 0) w = (toric R r).pow _ j w := by ext1; rw [Matrix.mul_apply]; simp [k, Matrix.one_apply, stacked]
    refine ⟨u * (toric R r).pow _ j w, v * k, p.mul ((toric R r).maps_pow j (by omega)), (q.mul (c := -1 + Θ.c) fun _ _ => Scale.maps_one _ _).cast, ?_⟩
    rw [Scale.pow_add, Scale.pow_comm, ← e, Matrix.mul_assoc v, ← Matrix.mul_assoc k, this, Scale.pow_comm]; simp only [Matrix.add_mul, Matrix.mul_assoc]⟩

abbrev lower (w : ℕ) : Step (toric R r) (w + Θ.c) := ⟨quasi_left (Θ.splits_low w)⟩

theorem lifts_of_lower {T : Ray (toric R r) c} {w q} (h : Lifts (Θ.lower w).cx T 1 q t) (pos : 0 ≤ Θ.t) (l : Θ.t + (r + 1) * (w + Θ.c) < t) : Lifts Θ.L T 0 q t :=
  fun z m u v => by
  replace m : (toric R r).Maps (-1) (t + c) z := m.cast (by dsimp only; omega)
  have : 0 ≤ ((r + 1) * w : ℤ) := by positivity
  have : 0 ≤ ((r + 1) * Θ.c : ℤ) := by positivity
  obtain ⟨x, -, e⟩ := exists_column Θ.first m u (by linarith) (by linarith)
  have zero {U : Idx} (f : Matrix U (Idx.of (Fin (r + 1) × Θ.L.V 0)) (Toric R r)) (h : f * (stacked (R := R) (r := r) (Θ.L.V 0) w * Θ.gen) = 0) :
      f * (stacked (R := R) (r := r) (Θ.L.V 0) w * z) = 0 := by rw [← e, ← Matrix.mul_assoc _ _ x, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  obtain ⟨y, n, b, k⟩ := h (stacked (Θ.L.V 0) w * z) ((maps_stacked w).mul m)
    (zero _ ((Θ.lower w).cx.d_d 0))
    ((Matrix.mul_assoc ..).trans ((congrArg _ v).trans (Matrix.mul_zero _)))
  obtain ⟨y, a, rfl⟩ := exists_column (b := -1 - w) (e := Θ.t) ((Θ.lower w).local_complex 0) n b l (by linarith)
  change Matrix (Θ.T.V 0) (T.V q) (Toric R r) at y
  replace k : stacked (R := R) (r := r) (Θ.L.V 0) w * (Θ.gen * y * T.d q - z) = 0 := by simp only [Matrix.mul_sub, ← Matrix.mul_assoc]; exact sub_eq_zero.2 k
  refine ⟨Θ.gen * y, (Θ.first.2.mul a).cast (by dsimp only; omega), by rw [← Matrix.mul_assoc, Θ.first.3]; simp, sub_eq_zero.1 (Matrix.ext fun i j => ?_)⟩
  refine (reg_line (b := -1)).eq_zero (c := w) (g := t + c) ((((Θ.first.2.mul a).mul (T.splits q).1.cast).sub m) i j) (fun n => ?_) (by linarith)
  rw [Right.axis_pow]
  exact (((toric R r).central n _).pow_left w).eq.symm.trans ((Matrix.diagonal_mul (fun _ => _) _ i j).symm.trans (congrFun₂ k (n, i) j))

end Tate
end Arakelov.Theta.Core
