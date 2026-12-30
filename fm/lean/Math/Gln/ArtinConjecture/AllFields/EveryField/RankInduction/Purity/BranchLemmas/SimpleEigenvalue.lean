import Mathlib
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open Matrix Polynomial
variable {A R κ : Type} {Ω : Type*} [CommRing A] [CommRing R] [Field κ] [Ring Ω] {a b c : ℕ}

variable (A Ω a b c) in
structure Model where
  d : Matrix (Fin b) (Fin a) A
  e : Matrix (Fin c) (Fin b) A
  M : Ω →+ Matrix (Fin b) (Fin b) A
  N : Ω →+ Matrix (Fin c) (Fin c) A
  left : ∀ T, ∃ L : Matrix (Fin a) (Fin a) A, M T * d = d * L
  right : ∀ T, e * M T = N T * e
  one : ∃ (x : Matrix (Fin a) (Fin b) A) (y : Matrix (Fin b) (Fin c) A), M 1 = y * e + d * x + 1
  mul : ∀ T U, ∃ (x : Matrix (Fin a) (Fin b) A) (y : Matrix (Fin b) (Fin c) A), M (T * U) = y * e + d * x + M T * M U

def Model.map (m : Model A Ω a b c) (g : A →+* R) : Model R Ω a b c where
  d := m.d.map g
  e := m.e.map g
  M := g.mapMatrix.toAddMonoidHom.comp m.M
  N := g.mapMatrix.toAddMonoidHom.comp m.N
  left T := have ⟨L, h⟩ := m.left T; ⟨L.map g, by simp [← Matrix.map_mul, h]⟩
  right T := by simp [← Matrix.map_mul, m.right]
  one := have ⟨x, y, h⟩ := m.one; ⟨x.map g, y.map g, by simp [h, Matrix.map_add _ g.map_add]⟩
  mul T U := have ⟨x, y, h⟩ := m.mul T U; ⟨x.map g, y.map g, by simp [h, Matrix.map_add _ g.map_add]⟩

variable {F : Matrix (Fin b) (Fin b) A} {x : A} {q : A[X]} {v l v' l' : Fin b → A}

variable (F x q v l) in
structure Line : Prop where
  eval : q.eval x = 1
  proj : aeval F q = vecMulVec v l
  one : l ⬝ᵥ v = 1
  eig : F *ᵥ v = x • v

theorem map_aeval (g : A →+* R) : aeval (F.map g) (q.map g) = (aeval F q).map g :=
  (map_aeval_eq_aeval_map (ψ := g.mapMatrix) (by ext r i j; simp [algebraMap_matrix_apply, apply_ite g]) q F).symm
theorem map_vec (g : A →+* R) (F : Matrix (Fin a) (Fin b) A) : F.map g *ᵥ g ∘ v = g ∘ (F *ᵥ v) := funext fun i => (g.map_mulVec F v i).symm

theorem Line.map (h : Line F x q v l) (g : A →+* R) : Line (F.map g) (g x) (q.map g) (g ∘ v) (g ∘ l) :=
  ⟨by simp [h.eval], by rw [map_aeval, h.proj]; ext; simp [vecMulVec], by rw [← g.map_dotProduct, h.one, g.map_one], by rw [map_vec, h.eig]; ext; simp⟩

theorem aeval_eig (h : F *ᵥ v = x • v) (q : A[X]) : aeval F q *ᵥ v = q.eval x • v := by
  have (n : ℕ) : F ^ n *ᵥ v = x ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
  simp [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, smul_mulVec, this, Finset.sum_smul, mul_smul]

theorem exists_line (ρ : A →+* κ) (un : ∀ y, IsUnit y ↔ ρ y ≠ 0) (rt : F.charpoly.IsRoot x) (si : IsUnit (F.charpoly.derivative.eval x)) : ∃ q v l, Line F x q v l := by
  obtain ⟨q, q1, k⟩ : ∃ q : A[X], q.eval x = 1 ∧ F * aeval F q = x • aeval F q := by
    obtain ⟨⟨q, e⟩, u, hu⟩ := And.intro (dvd_iff_isRoot.2 rt) si.exists_left_inv
    have := F.aeval_self_charpoly
    rw [e, map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
    exact ⟨u • q, by simpa [e] using hu, by rw [map_smul, mul_smul_comm, this, smul_comm]⟩
  obtain ⟨w, w0, hw, sp⟩ : ∃ w : Fin b → κ, w ≠ 0 ∧ F.map ρ *ᵥ w = ρ x • w ∧ ∀ v, F *ᵥ v = x • v → ∃ t : κ, ∀ i, ρ (v i) = t * w i := by
    have e : (toLin' (F.map ρ)).charpoly = F.charpoly.map ρ := by rw [charpoly_toLin', charpoly_map]
    obtain ⟨w, m, w0⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly (toLin' (F.map ρ)) (ρ x)).2 (e ▸ rt.map)).exists_hasEigenvector
    have le := (LinearMap.finrank_eigenspace_le (toLin' (F.map ρ)) (ρ x)).trans (not_lt.1 fun h => (un _).1 si <| by
      simpa [e] using ((one_lt_rootMultiplicity_iff_isRoot (LinearMap.charpoly_monic _).ne_zero).1 h).2)
    have := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 m) (le.trans (finrank_span_singleton w0).ge)
    refine ⟨w, w0, Module.End.mem_eigenspace_iff.1 m, fun v h => ?_⟩
    exact (Submodule.mem_span_singleton.1 (this.ge (x := ρ ∘ v) (Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply, map_vec, h]; ext; simp)))).imp fun t h => congrFun h.symm
  obtain ⟨i, j, ne⟩ : ∃ i j, ρ (aeval F q i j) ≠ 0 := by
    by_contra! h
    have := aeval_eig hw (q.map ρ)
    rw [map_aeval, show (aeval F q).map ρ = 0 from Matrix.ext h] at this
    exact w0 (by simpa [q1] using this.symm)
  have fix {v} (h : F *ᵥ v = x • v) : aeval F q *ᵥ v = v := by rw [aeval_eig h, q1, one_smul]
  obtain ⟨u, hu⟩ := ((un _).2 ne).exists_left_inv
  generalize hE : aeval F q = E at *
  have col (j) : F *ᵥ (E · j) = x • (E · j) := funext fun i => congrFun₂ k i j
  refine ⟨q, (E · j), u • E i, q1, ?_, by rw [smul_dotProduct, ← hu]; exact congrArg _ (congrFun (fix (col j)) i), col j⟩
  rw [hE, ← sub_eq_zero]
  generalize hG : E - vecMulVec (E · j) (u • E i) = G
  have G1 (n) : F *ᵥ (G · n) = x • (G · n) := by
    rw [show (G · n) = (E · n) - (u * E i n) • (E · j) by ext; simp [← hG, vecMulVec, mul_comm], mulVec_sub, mulVec_smul, col, col]; module
  have G2 (n) : G i n = 0 := by simp only [← hG, vecMulVec, Matrix.sub_apply, of_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -E i n * hu
  have G3 : E * G = G := Matrix.ext fun k n => congrFun (fix (G1 n)) k
  have G4 : ρ.mapMatrix G = 0 := Matrix.ext fun k n => by
    obtain ⟨⟨t, h⟩, s, h'⟩ := And.intro (sp _ (G1 n)) (sp _ (col j))
    have : t = 0 := by simpa [G2, right_ne_zero_of_mul (h' i ▸ ne)] using h i
    simp [h, this]
  have : IsUnit (1 - G) := by rw [isUnit_iff_isUnit_det, un, ρ.map_det, map_sub, G4]; simp
  rw [← this.mul_right_eq_zero, sub_mul, one_mul, sub_eq_zero]
  nth_rw 2 [← hG]
  rw [sub_mul, G3, vecMulVec_mul, smul_vecMul, show E i ᵥ* G = 0 from funext fun n => (congrFun₂ G3 i n).trans (G2 n)]
  simp

namespace Model
variable (m : Model A Ω a b c) {f : Ω} {val : Ω → A}

def Coef (val : Ω → A) : Prop := ∃ l v, l ᵥ* m.d = 0 ∧ m.e *ᵥ v = 0 ∧ ∀ T, val T = l ⬝ᵥ m.M T *ᵥ v

variable {m}
theorem cyc (h : m.e *ᵥ v = 0) (T) : m.e *ᵥ m.M T *ᵥ v = 0 := by rw [mulVec_mulVec, m.right, ← mulVec_mulVec, h, mulVec_zero]
theorem vecMul_operator_vecMul_differential (h : l ᵥ* m.d = 0) (T) : l ᵥ* m.M T ᵥ* m.d = 0 := by rw [vecMul_vecMul, (m.left T).choose_spec, ← vecMul_vecMul, h, zero_vecMul]

section
variable (hl : l ᵥ* m.d = 0) (hv : m.e *ᵥ v = 0)
include hl hv
theorem pair_eq {F G : Matrix (Fin b) (Fin b) A} (h : ∃ (x : Matrix (Fin a) (Fin b) A) (y : Matrix (Fin b) (Fin c) A), F = y * m.e + m.d * x + G) :
    l ⬝ᵥ F *ᵥ v = l ⬝ᵥ G *ᵥ v := by
  obtain ⟨x, y, rfl⟩ := h
  simp only [add_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add, dotProduct_add, dotProduct_mulVec l m.d, hl, zero_dotProduct]

theorem pair_one : l ⬝ᵥ m.M 1 *ᵥ v = l ⬝ᵥ v := by rw [pair_eq hl hv m.one, one_mulVec]
theorem pair_mul (T U) : l ⬝ᵥ m.M (T * U) *ᵥ v = l ⬝ᵥ m.M T *ᵥ m.M U *ᵥ v := by rw [pair_eq hl hv (m.mul T U), mulVec_mulVec]

theorem pair_pow (f) (n : ℕ) : l ⬝ᵥ m.M (f ^ n) *ᵥ v = l ⬝ᵥ m.M f ^ n *ᵥ v := by
  induction n generalizing v with
  | zero => simpa using pair_one hl hv
  | succ n ih => rw [pow_succ, pair_mul hl hv, ih (cyc hv f), mulVec_mulVec, pow_succ]

theorem pair_sum (f) (q : A[X]) : ∑ i ∈ .range (q.natDegree + 1), q.coeff i * l ⬝ᵥ m.M (f ^ i) *ᵥ v = l ⬝ᵥ aeval (m.M f) q *ᵥ v := by
  simp [aeval_eq_sum_range, sum_mulVec, smul_mulVec, dotProduct_sum, pair_pow hl hv]
end

theorem Coef.root (h : m.Coef val) (g : A →+* R) {μ} (e : ∀ i : ℕ, g (val (f ^ i)) = μ ^ i) : (m.M f).charpoly.eval₂ g μ = 0 := by
  obtain ⟨l, v, hl, hv, h⟩ := h
  have := congrArg g (pair_sum hl hv f (m.M f).charpoly)
  simpa only [← h, aeval_self_charpoly, map_sum, map_mul, e, zero_mulVec, dotProduct_zero, map_zero, eval₂_eq_sum_range] using this

variable (m f) in
def Comm (H : Ω) : Prop := ∀ val, m.Coef val → ∀ i : ℕ, val (f ^ i * H) = val (H * f ^ i)

variable (L : Line (m.M f) x q v l)
include L

theorem line_cyc (u : IsUnit ((m.N f).charpoly.eval x)) : m.e *ᵥ v = 0 := by
  rw [eval_charpoly, ← isUnit_iff_isUnit_det] at u
  refine mulVec_injective_of_isUnit u ?_
  rw [sub_mulVec, mulVec_mulVec _ (m.N f), ← m.right, ← mulVec_mulVec, L.eig, mulVec_smul, mulVec_zero, sub_eq_zero]
  exact funext (mulVec_diagonal _ _)

theorem line_sum (hl : l' ᵥ* m.d = 0) (hv : m.e *ᵥ v' = 0) : ∑ i ∈ .range (q.natDegree + 1), q.coeff i * l' ⬝ᵥ m.M (f ^ i) *ᵥ v' = l' ⬝ᵥ v * l ⬝ᵥ v' := by
  rw [pair_sum hl hv, L.proj, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul]

theorem line_left (hl : l' ᵥ* m.d = 0) (hv : m.e *ᵥ v' = 0) (H) :
    ∑ i ∈ .range (q.natDegree + 1), q.coeff i * l' ⬝ᵥ m.M (f ^ i * H) *ᵥ v' = l' ⬝ᵥ v * l ⬝ᵥ m.M H *ᵥ v' := by
  simp only [pair_mul hl hv, line_sum L hl (cyc hv H)]

theorem line_right (hl : l' ᵥ* m.d = 0) (hv : m.e *ᵥ v' = 0) (H) :
    ∑ i ∈ .range (q.natDegree + 1), q.coeff i * l' ⬝ᵥ m.M (H * f ^ i) *ᵥ v' = l' ⬝ᵥ m.M H *ᵥ v * l ⬝ᵥ v' := by
  simp only [pair_mul hl hv, dotProduct_mulVec l', line_sum L (vecMul_operator_vecMul_differential hl H) hv]

theorem line_comm (hl : l' ᵥ* m.d = 0) (hv : m.e *ᵥ v' = 0) {H} (c : m.Comm f H) : l' ⬝ᵥ v * l ⬝ᵥ m.M H *ᵥ v' = l' ⬝ᵥ m.M H *ᵥ v * l ⬝ᵥ v' := by
  simp only [← line_left L hl hv, ← line_right L hl hv, c _ ⟨l', v', hl, hv, fun _ => rfl⟩]

variable (hv : m.e *ᵥ v = 0)
include hv

theorem line_eigen (hl : l ᵥ* m.d = 0) {H} (c : m.Comm f H) (T) :
    l ⬝ᵥ m.M (T * H) *ᵥ v = l ⬝ᵥ m.M H *ᵥ v * l ⬝ᵥ m.M T *ᵥ v ∧ l ⬝ᵥ m.M (H * T) *ᵥ v = l ⬝ᵥ m.M H *ᵥ v * l ⬝ᵥ m.M T *ᵥ v := by
  have h := line_comm L (vecMul_operator_vecMul_differential hl T) hv c
  have k := line_comm L hl (cyc hv T) c
  simp only [L.one, one_mul, mul_one, ← dotProduct_mulVec] at h k
  simp only [pair_mul hl hv, ← h, k, mul_comm, and_self]

theorem line_of_coef (h : m.Coef val) (ρ : A →+* κ) (un : ∀ y, ρ y ≠ 0 → IsUnit y) (e : ∀ i : ℕ, ρ (val (f ^ i)) = ρ x ^ i) :
    l ᵥ* m.d = 0 ∧ ∀ H t, m.Comm f H → (∀ T, val (T * H) = t * val T) → l ⬝ᵥ m.M H *ᵥ v = t := by
  obtain ⟨l', v', hl', hv', h⟩ := h
  have s := line_sum L hl' hv'
  have u : IsUnit (l' ⬝ᵥ v * l ⬝ᵥ v') := un _ <| ne_zero_of_eq_one <| by
    simpa only [← s, ← h, eval_eq_sum_range, map_sum, map_mul, map_pow, e, map_one] using congrArg ρ L.eval
  have hl : l ᵥ* m.d = 0 := by
    have (n : ℕ) : l' ᵥ* m.M f ^ n ᵥ* m.d = 0 := by
      induction n with
      | zero => simpa using hl'
      | succ n ih => rw [pow_succ, ← vecMul_vecMul, vecMul_operator_vecMul_differential ih]
    rw [← (isUnit_of_mul_isUnit_left u).smul_eq_zero, ← smul_vecMul, ← vecMul_vecMulVec, ← L.proj]
    simp only [aeval_eq_sum_range, vecMul_sum, sum_vecMul, vecMul_smul, smul_vecMul, this, smul_zero, Finset.sum_const_zero]
  refine ⟨hl, fun H t c k => u.mul_right_cancel ?_⟩
  have r := line_left L hl' hv' H
  simp only [h] at k
  simp only [k, mul_left_comm _ t, ← Finset.mul_sum, s] at r
  linear_combination -r - l' ⬝ᵥ v * (line_comm L hl hv' c - l ⬝ᵥ m.M H *ᵥ v' * L.one)

theorem line_char (h : m.Coef val) {P : Subring Ω} (hf : f ∈ P) (e : ∀ i : ℕ, val (f ^ i) = x ^ i) (mul : ∀ T ∈ P, ∀ U ∈ P, val (T * U) = val T * val U)
    {T} (hT : T ∈ P) : l ⬝ᵥ m.M T *ᵥ v = val T := by
  obtain ⟨l', v', hl', hv', h⟩ := h
  have s := line_sum L hl' hv'
  simp only [← h, e, ← eval_eq_sum_range, L.eval] at s
  have k {T} (hT : T ∈ P) : l' ⬝ᵥ m.M T *ᵥ v * l ⬝ᵥ v' = val T := by
    simp only [← line_right L hl' hv', ← h, mul T hT _ (pow_mem hf _), e, mul_left_comm _ (val T), ← Finset.mul_sum, ← eval_eq_sum_range, L.eval, mul_one]
  have r := congrArg (· * l ⬝ᵥ v') (line_left L hl' hv T)
  simp only [Finset.sum_mul, mul_assoc, k (mul_mem (pow_mem hf _) hT), mul _ (pow_mem hf _) T hT, e] at r
  simp only [← mul_assoc, ← Finset.sum_mul, ← eval_eq_sum_range, L.eval] at r
  linear_combination l ⬝ᵥ m.M T *ᵥ v * s - r
end Model

variable {V : Type} [AddCommGroup V] [Module κ V]

def IsPoly (F : V → κ) : Prop := ∀ x y, ∃ P : κ[X], ∀ t, F (x + t • y) = P.eval t

theorem IsPoly.mul {F G : V → κ} (h : IsPoly F) (k : IsPoly G) : IsPoly fun x => F x * G x := fun x y =>
  have ⟨⟨P, h⟩, Q, k⟩ := And.intro (h x y) (k x y); ⟨P * Q, by simp [h, k]⟩

theorem IsPoly.zero [CharZero κ] {F : V → κ} (h : IsPoly F) (φ : Ω →+ V) (P : AddSubgroup Ω) (z : ∀ T ∈ P, F (φ T) = 0) (s : Finset Ω) (c : Ω → κ) (m : ∀ T ∈ s, T ∈ P) :
    F (∑ T ∈ s, c T • φ T) = 0 := by
  suffices ∀ U ∈ P, F (∑ T ∈ s, c T • φ T + φ U) = 0 by simpa using this 0 P.zero_mem
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons T s _ ih =>
    intro U hU
    rw [Finset.forall_mem_cons] at m
    obtain ⟨Q, e⟩ := h (∑ T ∈ s, c T • φ T + φ U) (φ T)
    rw [Finset.sum_cons, add_rotate, e, Q.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem Nat.cast_injective fun n => ?_), eval_zero]
    rw [Set.mem_setOf_eq, IsRoot, ← e, Nat.cast_smul_eq_nsmul, ← map_nsmul, add_assoc, ← map_add, ih m.2 _ (add_mem hU (nsmul_mem m.1 n))]

theorem isPoly_char (M : V →ₗ[κ] Matrix (Fin b) (Fin b) κ) (μ : V →ₗ[κ] κ) (k : ℕ) : IsPoly fun x => (derivative^[k] (M x).charpoly).eval (μ x) := fun x y => by
  refine ⟨(derivative^[k] (of fun i j => C (M x i j) + X * C (M y i j)).charpoly).eval (C (μ x) + X * C (μ y)), fun t => ?_⟩
  rw [← coe_evalRingHom t, ← eval_map_apply, ← iterate_derivative_map, ← charpoly_map]
  exact congrArg₂ (fun x M => (derivative^[k] (charpoly M)).eval x) (by simp [mul_comm t]) (by ext; simp [mul_comm t])

theorem exists_simple [CharZero κ] (M : Ω →+ Matrix (Fin b) (Fin b) κ) (N : Ω →+ Matrix (Fin c) (Fin c) κ) (θ : Ω →+ κ) (P : AddSubgroup Ω)
    (rt : ∀ T ∈ P, (M T).charpoly.eval (θ T) = 0) (s : Finset Ω) (e : Ω → κ) (m : ∀ T ∈ s, T ∈ P) {v l} (hM : ∑ T ∈ s, e T • M T = vecMulVec v l)
    (hN : ∑ T ∈ s, e T • N T = 0) (ne : ∑ T ∈ s, e T * θ T ≠ 0) : ∃ T ∈ P, θ T * ((M T).charpoly.derivative.eval (θ T) * (N T).charpoly.eval (θ T)) ≠ 0 := by
  let V := κ × Matrix (Fin b) (Fin b) κ × Matrix (Fin c) (Fin c) κ
  let μ : V →ₗ[κ] κ := LinearMap.fst κ _ _
  have p0 : IsPoly fun x : V => x.1 := fun x y => ⟨C x.1 + C y.1 * X, fun t => by simp [V, mul_comm t]⟩
  have p1 (k) : IsPoly fun x : V => (derivative^[k] x.2.1.charpoly).eval x.1 := 
    isPoly_char (V := V) (κ := κ) (b := b) ⟨⟨(·.2.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩ μ k
  have p2 : IsPoly fun x : V => x.2.2.charpoly.eval x.1 := isPoly_char (V := V) (κ := κ) (b := c) ⟨⟨(·.2.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩ μ 0
  by_contra! z
  have h := (p1 0).zero (θ.prod (M.prod N)) P rt s e m
  have k := (p0.mul ((p1 1).mul p2)).zero (θ.prod (M.prod N)) P z s e m
  simp only [V, AddMonoidHom.prod_apply, Prod.smul_mk, Prod.fst_sum, Prod.snd_sum, hM, hN, smul_eq_mul, Function.iterate_zero, Function.iterate_one, id] at h k
  generalize ∑ T ∈ s, e T * θ T = t at h k ne
  cases b with
  | zero => simp at h
  | succ b =>
    rw [show (vecMulVec v l).charpoly = X ^ b * (X - C (v ⬝ᵥ l)) by simp [charpoly_vecMulVec, smul_eq_C_mul]; ring] at h k
    have : t - v ⬝ᵥ l = 0 := by simpa [ne] using h
    simp [ne, this] at k
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
