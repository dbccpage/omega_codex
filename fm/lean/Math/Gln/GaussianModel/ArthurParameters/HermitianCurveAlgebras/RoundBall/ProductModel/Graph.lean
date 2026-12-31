import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.GeneratedLineBundle

namespace ArthurParameters.Spectator.Round

open Function Filter Plane Line Matrix

class IsFrob (K : Type) [CommRing K] (q : ℕ) : Prop where
  add_pow (x z : K) : (x + z) ^ q = x ^ q + z ^ q
  two_le : 2 ≤ q

variable {k K : Type} [Field k] [CommRing K] [Algebra k K] {q b : ℕ} {P : Plane k K q} {L M N N' : P.Line} {A B X : Fin 3 → K}

variable (q) in
def bar (A : Fin 3 → K) : Fin 3 → K := ![-A 0 ^ q, A 2 ^ q, A 1 ^ q]

theorem binet (A B C D : Fin 3 → K) (a b) : (A ⨯₃ B) a * (C ⨯₃ D) b = (if a = b then A ⬝ᵥ C * B ⬝ᵥ D - A ⬝ᵥ D * B ⬝ᵥ C else 0) +
    C a * B b * A ⬝ᵥ D + D a * A b * B ⬝ᵥ C - C a * A b * B ⬝ᵥ D - D a * B b * A ⬝ᵥ C := by
  fin_cases a <;> fin_cases b <;> simp [cross_apply, vec3_dotProduct] <;> ring

theorem map_cross (F : K →+* K) : F ∘ (A ⨯₃ B) = (F ∘ A) ⨯₃ (F ∘ B) := by ext; simp [cross_eq]

namespace Plane

theorem dot_Γ (a : ∀ i, A i ∈ L.Γ) (b : ∀ i, B i ∈ M.Γ) : A ⬝ᵥ B ∈ (L + M).Γ := sum_mem fun i _ => mul_Γ (a i) (b i)

theorem cross_Γ (a : ∀ i, A i ∈ L.Γ) (b : ∀ i, B i ∈ M.Γ) (i) : (A ⨯₃ B) i ∈ (L + M).Γ := cross_eq A B i ▸ sub_mem (mul_Γ (a _) (b _)) (mul_Γ (a _) (b _))

theorem Spans.toGen (h : Gens L A) : L.Gen := fun i => let ⟨_, m, e⟩ := h.one i; e ▸ sum_mem fun a _ => Submodule.mul_mem_mul (h.mem a) (m a)

theorem Spans.bar (h : Gens L A) : Gens ((q : ℤ) • L) (bar q A) := by
  refine .of_points (by simp [Round.bar, Fin.forall_fin_succ, pow_Γ (h.mem _), -natCast_zsmul]) fun _ p => ?_
  simpa [Round.bar, Fin.exists_fin_succ, or_comm] using (h.pow q).point p

theorem Part.dot_cross [Infinite k] (s : P.Part) {z : K} (one : 1 ∈ N.Γ) (a : Gens L A) (b : Gens M B) (e : A ⨯₃ B = z • X)
    (h : ∀ i, z * X i ∈ (L + M - N).Γ) : s.dot N L = s.dot N M := s.dot_restrict one a b fun i j => by
  replace h (i) : (A ⨯₃ B) i ∈ (L + M - N).Γ := e ▸ h i
  obtain rfl | ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ : i = j ∨ (∃ l, i = l + 1 ∧ j = l + 2) ∨ ∃ l, j = l + 1 ∧ i = l + 2 := by revert i j; decide
  exacts [by simp, cross_eq A B l ▸ h l, by simpa [cross_eq] using neg_mem (h l)]

end Plane

variable [hq : IsFrob K q]

variable (q) in
def frob : K →+* K := .mk' (powMonoidHom q) hq.add_pow

theorem frob_apply (x : K) : frob q x = x ^ q := rfl

theorem bar_dot : bar q A ⬝ᵥ bar q B = (A ⬝ᵥ B) ^ q := by rw [vec3_dotProduct A]; simp [bar, ← frob_apply]; ring

theorem bar_cross : bar q (A ⨯₃ B) = bar q A ⨯₃ bar q B := by simp [bar, cross_apply, ← frob_apply, neg_add_eq_sub]

theorem bar_bar : bar q (bar q A) = A ^ q ^ 2 := by ext i; fin_cases i <;> simp [bar, sq, pow_mul, ← frob_apply]

variable (q) in
def secant (A X : Fin 3 → K) (i : Fin 3 × Fin 3) : K :=
  (A ^ q ^ 2) i.1 * bar q X i.2 + (bar q A ⬝ᵥ X) ^ (q - 1) * (bar q A i.2 * X i.1 - if i.1 = i.2 then bar q A ⬝ᵥ X else 0)

theorem bar_dot_pow : bar q X ⬝ᵥ A ^ q ^ 2 = (bar q A ⬝ᵥ X) ^ (q - 1) * bar q A ⬝ᵥ X := by
  rw [← bar_bar, bar_dot, dotProduct_comm, pow_sub_one_mul (by have := hq.two_le; omega)]

theorem secant_eq (onA : bar q A ⬝ᵥ A = 0) (onX : bar q X ⬝ᵥ X = 0) (i j) : bar q (A ⨯₃ X) i * ((A ^ q ^ 2) ⨯₃ X) j = bar q A ⬝ᵥ X * secant q A X (i, j) := by
  have e : bar q A ⬝ᵥ A ^ q ^ 2 = 0 := by rw [bar_dot_pow, onA, mul_zero]
  rw [bar_cross, binet, e, bar_dot_pow, onX, secant]
  dsimp only
  split <;> ring

theorem secant_smul (θ : K) (i) : secant q A (θ • X) i = θ ^ q * secant q A X i := by
  have : bar q (θ • X) = θ ^ q • bar q X := by simp [bar, mul_pow]
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := Nat.exists_eq_add_of_le' (by have := hq.two_le; omega)
  simp only [secant, this, dotProduct_smul, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
  split <;> ring

theorem gens_secant (a : Gens L A) (x : Gens M X) : Gens ((q ^ 2 : ℤ) • L + (q : ℤ) • M) (secant q A X) := by
  have hT := dot_Γ a.bar.mem x.mem
  have trace := bar_dot_pow (q := q) (A := A) (X := X)
  unfold secant
  generalize hT' : bar q A ⬝ᵥ X = T at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq.two_le
  have hr (i j : Fin 3) := mul_Γ (pow_Γ hT d) (sub_mem (mul_Γ (a.bar.mem j) (x.mem i) rfl) ((ite_mem (p := i = j)).2 ⟨fun _ => hT, fun _ => zero_mem _⟩)) rfl
  have c := a.pow ((d + 2) ^ 2)
  simp only [show T ^ (d + 2 - 1) = T * T ^ d from pow_succ' .., mul_assoc]
  refine .of_points (fun i => add_mem (mul_Γ (c.mem _) (x.bar.mem _)) (mul_Γ hT (hr ..))) fun _ p => ?_
  by_contra! z
  have zero := not_not.1 fun n => p.pow_ne hT n (d + 2) <| by
    convert neg_mem (add_mem (add_mem (z (0, 0)) (z (1, 1))) (z (2, 2))) using 1
    · congr 1; module
    · rw [vec3_dotProduct] at trace hT'
      simp only [ite_true]
      linear_combination trace.trans (pow_succ T (d + 1)).symm + T ^ (d + 1) * hT'
  obtain ⟨i, hi⟩ := c.point p
  obtain ⟨j, hj⟩ := x.bar.point p
  exact p.mul_ne (c.mem i) (x.bar.mem j) hi hj (by simpa using sub_mem (z (i, j)) (p.zero_mul zero (hr i j)))

theorem exists_graph (a : Gens L A) (x : Gens M X) (onA : bar q A ⬝ᵥ A = 0) (onX : bar q X ⬝ᵥ X = 0) (u : IsUnit (bar q A ⬝ᵥ X)) :
    ∃ N : P.Line, Gens N ((A ^ q ^ 2) ⨯₃ X) := (gens_secant a x).factor u.unit (secant_eq onA onX)

omit hq in
theorem pow_sub_pow {i} {x z : K} (a : x ∈ L i) (b : z ∈ L i) (h : x - z ∈ (L - N) i) : ∀ n : ℕ, x ^ n - z ^ n ∈ ((n : ℤ) • L - N) i
  | 0 => by simp
  | n + 1 => by
    rw [show x ^ (n + 1) - z ^ (n + 1) = (x ^ n - z ^ n) * x + z ^ n * (x - z) by ring]
    exact add_mem (Line.mul_mem (pow_sub_pow a b h n) a) (Line.mul_mem (pow_on b n) h)

theorem secant_sub {i} (a : ∀ j, A j ∈ L.Γ) (x : ∀ j, X j ∈ M i) (b : ∀ j, B j ∈ M i) (h : ∀ j, B j - X j ∈ (M - N) i) (j) :
    secant q A B j - secant q A X j ∈ ((q ^ 2 : ℤ) • L + (q : ℤ) • M - N) i := by
  have a' : ∀ j, bar q A j ∈ ((q : ℤ) • L) i := by simp [bar, Fin.forall_fin_succ, pow_on (mem_Γ.1 (a _) i), -natCast_zsmul]
  have h' : ∀ j, bar q B j - bar q X j ∈ ((q : ℤ) • M - N) i := by simp [bar, Fin.forall_fin_succ, ← neg_sub', pow_sub_pow (b _) (x _) (h _), -natCast_zsmul, -neg_sub, -sub_neg_eq_add]
  have T {M : P.Line} {X : Fin 3 → K} (x : ∀ j, X j ∈ M i) : bar q A ⬝ᵥ X ∈ ((q : ℤ) • L + M) i := sum_mem fun j _ => mul_mem (a' j) (x j)
  have r {M : P.Line} {X : Fin 3 → K} (x : ∀ j, X j ∈ M i) : bar q A j.2 * X j.1 - (if j.1 = j.2 then bar q A ⬝ᵥ X else 0) ∈ ((q : ℤ) • L + M) i :=
    sub_mem (Line.mul_mem (a' j.2) (x j.1) rfl) (ite_mem.2 ⟨fun _ => T x, fun _ => zero_mem _⟩)
  have c : ((q - 1 : ℕ) : ℤ) = q - 1 := by have := hq.two_le; omega
  generalize e : (q ^ 2 : ℤ) • L + (q : ℤ) • M - N = R
  have m₁ := Line.mul_mem (N := R) (pow_on (mem_Γ.1 (a j.1) i) (q ^ 2)) (h' j.2) (by rw [← e]; module)
  have d := T (X := B - X) h
  rw [dotProduct_sub, ← add_sub_assoc] at d
  have m₂ := Line.mul_mem (N := R) (pow_sub_pow (T b) (T x) d (q - 1)) (r b) (by rw [c, ← e]; module)
  have m₃ := Line.mul_mem (N := R) (pow_on (T x) (q - 1)) (r (X := B - X) h) (by rw [c, ← e]; module)
  refine Set.mem_of_eq_of_mem ?_ ((R i).add_mem m₁ ((R i).add_mem m₂ m₃))
  simp only [secant, dotProduct_sub, Pi.sub_apply, Pi.pow_apply]
  split <;> ring

theorem tangent (a : Gens L A) (x : Gens M X) (onA : bar q A ⬝ᵥ A = 0) (onX : bar q X ⬝ᵥ X = 0) (u : IsUnit (bar q A ⬝ᵥ X)) (n : Gens N (A ⨯₃ X))
    (n' : Gens N' ((A ^ q ^ 2) ⨯₃ X)) : letI T := (q : ℤ) • N + N' - ((q ^ 2 : ℤ) • L + (q : ℤ) • M); u.unit.1 ∈ T.Γ ∧ u.unit⁻¹.1 ∈ (-T).Γ := by
  have g := gens_secant a x
  have e := secant_eq onA onX
  refine ⟨g.mem_of fun i => by rw [u.unit_spec, ← e]; exact mul_Γ (n.bar.mem _) (n'.mem _), n.bar.mem_of fun i => n'.mem_of fun j => ?_⟩
  rw [mul_assoc, e, ← mul_assoc, u.val_inv_mul]
  exact mul_Γ one_Γ (g.mem _)

omit hq in
theorem Plane.Spans.flip (h : Gens N (A ⨯₃ X)) : Gens N (X ⨯₃ A) :=
  cross_anticomm A X ▸ .of_points (fun i => neg_mem (h.mem i)) fun _ p => (h.point p).imp fun _ => mt neg_mem_iff.1

variable (P) in
structure Generic (Φ : P.Frobenii q b) (X : Fin 3 → K) : Prop where
  gens : Gens P.h₂ X
  eq : bar q X ⬝ᵥ X = 0
  F₁ : Φ.F₁ ∘ X = X
  F₂ : Φ.F₂ ∘ X = X ^ q ^ 2

structure Graph (Φ : P.Frobenii q b) (X A : Fin 3 → K) where
  (L N : P.Line)
  gens : Gens L A
  cross : Gens N (A ⨯₃ X)
  eq : bar q A ⬝ᵥ A = 0
  unit : IsUnit (bar q A ⬝ᵥ X)
  unit' : IsUnit (bar q X ⬝ᵥ A)
  F₁ : Φ.F₁ ∘ A = A ^ q ^ 2
  F₂ : Φ.F₂ ∘ A = A
  mem : ∃ j : ℤ, ∀ i, A i ∈ P.S j 0

namespace Graph

variable {Φ : P.Frobenii q b} (G : Graph Φ X A) (G' : Graph Φ X B) (h : Generic P Φ X)

noncomputable def graph : P.Line := G.L + P.h₂ - G.N

noncomputable def v : P.Line := (q + 1 : ℤ) • G.graph - P.h₂ - G.L

include h

omit hq in
theorem one : 1 ∈ G.graph.Γ := G.cross.sub (cross_Γ G.gens.mem h.gens.mem)

theorem eigen : G.v ∈ Φ.eigen := by
  obtain ⟨N, n⟩ := exists_graph G.gens h.gens G.eq h.eq G.unit
  obtain ⟨M, m⟩ := exists_graph h.gens G.gens h.eq G.eq G.unit'
  have H {F L N M} (a : Sim F G.L L) (b : Sim F G.N N) (c : Sim F P.h₂ M) : Sim F G.v ((q : ℤ) • (L + M) - (q + 1 : ℤ) • N) := by
    rw [v, graph]; exact (((a.add c).smul q).add (b.smul (q + 1)).neg).cast
  constructor
  · have := (H (G.gens.sim Φ.split₁.1 (G.F₁ ▸ G.gens.pow _)) (G.cross.sim (M := N) Φ.split₁.1 (by rwa [map_cross, G.F₁, h.F₁]))
      (h.gens.sim Φ.split₁.1 (h.F₁.symm ▸ h.gens))).neg.trivial ⟨_, tangent G.gens h.gens G.eq h.eq G.unit G.cross n⟩ (q + 1)
    exact this.neg.cast (neg_neg _) (by rw [v, graph]; module)
  · have := (H (G.gens.sim (M := G.L) Φ.split₂.1 (by simpa only [G.F₂] using G.gens)) (G.cross.sim (M := M) Φ.split₂.1 (by rw [map_cross, G.F₂, h.F₂]; exact m.flip))
      (h.gens.sim Φ.split₂.1 (h.F₂ ▸ h.gens.pow _))).neg.trivial ⟨_, tangent h.gens G.gens h.eq G.eq G.unit' G.cross.flip m⟩ (q + 1)
    exact this.neg.cast (neg_neg _) (by rw [v, graph]; module)

variable [Infinite k] (s : P.Part)

omit hq h in
theorem gen : G.L.Gen := G.gens.toGen

omit hq h in
theorem dot_L (g : M.Gen) (z : s.dot M P.h₁ = 0) : s.dot M G.L = 0 := by
  obtain ⟨j, m⟩ := G.mem
  exact le_antisymm (by simpa [z] using s.dot_le g (G.gens.sub (M := j • P.h₁) fun i => S_le_Γ (m i))) (s.dot_gen g G.gen)

theorem dot_graph : (q + 1) * s.dot G.graph P.h₂ = s.dot P.h₂ G.L ∧ (q + 1) * s.dot G.graph G'.L = s.dot P.h₂ G'.L ∧
    s.dot G'.v G.v = (q + 1) * s.dot G'.graph G.v := by
  have z := (s.dot_comm ..).trans (G'.dot_L s gen₁ s.dot₁)
  have a := Frobenii.dot_right (G.eigen h) s
  have b := Frobenii.dot_left (G.eigen h) s G'.gen z
  refine ⟨?_, ?_, by rw [v.eq_def G']; simp [a, b]⟩ <;> simp [v, G.dot_L s G'.gen z, sub_eq_zero] at a b
  exacts [by rwa [s.dot_comm], by rwa [s.dot_comm, s.dot_comm P.h₂]]

theorem dot_v : s.dot G.v G'.v = (q + 1) ^ 2 * s.dot G.graph G'.graph - s.dot P.h₂ G.L - s.dot P.h₂ G'.L := by
  obtain ⟨a, b, -⟩ := G.dot_graph G' h s
  rw [(G'.dot_graph G h s).2.2, ← a, ← b]
  simp [v]; ring

theorem dot_zero (e : ∀ i, s.ε * A i ^ q ^ 2 = s.ε * A i) : s.dot G.v = 0 := by
  obtain ⟨N, n⟩ := exists_graph G.gens h.gens G.eq h.eq G.unit
  have a := (G.gens.pow _).dot_congr s G.gens e
  have b := n.dot_congr s G.cross fun i => by simp only [cross_eq, Pi.pow_apply, mul_sub, ← mul_assoc, e]
  have c := Line.Trivial.dot s ⟨_, tangent G.gens h.gens G.eq h.eq G.unit G.cross n⟩
  ext M
  replace a : s.dot G.L M = 0 := (mul_left_eq_self₀.1 (show (q ^ 2 : ℝ) * _ = _ by simpa using congr($a M))).resolve_left (by norm_cast; nlinarith [hq.two_le])
  replace c := congr($c M)
  simp [v, graph, a, b] at c ⊢
  linarith

theorem dot_self : -s.dot G.v G.v = q * (q - 1) * s.dot P.h₂ G.L := by
  obtain ⟨N, n⟩ := exists_graph G.gens h.gens G.eq h.eq G.unit
  have T := mul_Γ (mul_Γ (tangent G.gens h.gens G.eq h.eq G.unit G.cross n).1 (n.sub (cross_Γ (G.gens.pow _).mem h.gens.mem)) rfl) (pow_Γ (G.one h) (q - 2)) rfl
  rw [one_pow, mul_one, mul_one, Nat.cast_sub hq.two_le] at T
  have := s.dot_cross (z := bar q A ⬝ᵥ X) (X := A) (G.one h) G.gens.bar G.cross (by simp [cross_cross_eq_smul_sub_smul', G.eq, dotProduct_comm A])
    fun i => mul_Γ T (G.gens.mem i) (by rw [graph]; module)
  obtain ⟨a, b, -⟩ := G.dot_graph G h s
  have e : s.dot G.graph G.graph = s.dot G.graph (G.L + P.h₂ - G.N) := rfl
  rw [G.dot_v G h, e]
  simp [← this]
  linear_combination (q ^ 2 - 1) * b - (q + 1) * a

theorem dot_le {C : Fin 3 → K} (c : Gens L C) (eq : bar q C ⬝ᵥ C = 0) (u : IsUnit (bar q C ⬝ᵥ A)) (u' : IsUnit (bar q C ⬝ᵥ X)) (e : B = C ^ q ^ 2) :
    -s.dot G.v G'.v ≤ s.dot P.h₂ G.L + s.dot P.h₂ G'.L := by
  obtain ⟨N, n⟩ := e ▸ exists_graph c G.gens eq G.eq u
  have prop {X} (hX : bar q X ⬝ᵥ X = 0) (u : IsUnit (bar q C ⬝ᵥ X)) (a i j) : secant q C X (a, i) * (B ⨯₃ X) j = secant q C X (a, j) * (B ⨯₃ X) i :=
    u.mul_left_cancel (by rw [← mul_assoc, ← mul_assoc, ← secant_eq eq hX, ← secant_eq eq hX, e, mul_right_comm])
  have E := s.dot_restrict (G.one h) n G'.cross fun i j => (gens_secant c G.gens).mem_of fun (a, l) => mem_Γ.2 fun U => by
    obtain ⟨τ, m, one⟩ := h.gens.one U
    have H := secant_sub (i := U) (N := G.graph) (X := (A ⬝ᵥ τ) • X) c.mem
      (fun j => mul_mem (L := G.L - P.h₂) (sum_mem fun a _ => mul_mem (mem_Γ.1 (G.gens.mem a) U) (m a)) (mem_Γ.1 (h.gens.mem j) U))
      (fun j => mem_Γ.1 (G.gens.mem j) U) fun j => by
        have : τ ⨯₃ (A ⨯₃ X) = A - (A ⬝ᵥ τ) • X := by rw [cross_cross_eq_smul_sub_smul', dotProduct_comm, one, one_smul]
        rw [← Pi.sub_apply A, ← this, cross_eq]
        exact sub_mem (mul_mem (m _) (mem_Γ.1 (G.cross.mem _) U) (by rw [graph]; module)) (mul_mem (m _) (mem_Γ.1 (G.cross.mem _) U) (by rw [graph]; module))
    have H (i j) := mul_mem (H (a, i)) (mem_Γ.1 (G'.cross.mem j) U) rfl
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (sub_mem (H i j) (H j i)) (mem_Γ.1 (n.mem l) U))
    simp only [secant_smul]
    linear_combination (B ⨯₃ X) j * prop G.eq u a l i - (B ⨯₃ X) i * prop G.eq u a l j + (A ⬝ᵥ τ) ^ q * (B ⨯₃ A) l * prop h.eq u' a i j
  have gen : N.Gen := n.toGen
  have le {M} (g) := s.dot_le (N := M) g (n.sub (cross_Γ G'.gens.mem G.gens.mem))
  have z : s.dot N P.h₁ = 0 := le_antisymm (by simpa [s.dot_comm N, G.dot_L s gen₁, G'.dot_L s gen₁] using le gen₁) (s.dot_gen gen gen₁)
  have left := Frobenii.dot_left (G.eigen h) s gen z
  obtain ⟨a, b, -⟩ := G.dot_graph G' h s
  replace le := le gen₂
  rw [G.dot_v G' h, graph.eq_def G']
  simp [v, G.dot_L s gen z] at left le ⊢
  rw [s.dot_comm N, s.dot_comm N, E] at left
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

end Graph

end ArthurParameters.Spectator.Round
