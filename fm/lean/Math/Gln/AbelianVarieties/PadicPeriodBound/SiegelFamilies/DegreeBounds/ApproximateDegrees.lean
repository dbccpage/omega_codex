import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.Generators

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T

section
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] {x y : R} {r r' : ℝ}
theorem ultrametric_norm_add_le₁₁ (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem ultrametric_norm_sub_le₁₀ (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by rw [sub_eq_add_neg]; exact ultrametric_norm_add_le₁₁ hx (by rwa [norm_neg])
theorem ntr {z : R} (hx : ‖x - y‖ ≤ r) (hy : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by simpa using ultrametric_norm_add_le₁₁ hx hy
omit [IsUltrametricDist R] in
theorem nmul (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r') : ‖x * y‖ ≤ r * r' :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
omit [IsUltrametricDist R] in
theorem nml (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by simpa using nmul hx hy
omit [IsUltrametricDist R] in
theorem norm_mul_le_of_right_le_one (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r := by simpa using nmul hx hy
def bl (R : Type) [NormedCommRing R] [IsUltrametricDist R] (r : ℝ) (h : 0 ≤ r) : AddSubgroup R :=
  AddSubgroup.ofSub {x | ‖x‖ ≤ r} ⟨0, by simpa⟩ fun _ hx _ hy => ultrametric_norm_add_le₁₁ hx (by rwa [norm_neg])
theorem ultrametric_norm_sum_le₉ {ι : Type} (s : Finset ι) (f : ι → R) (h0 : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  (bl R r h0).sum_mem h
def ub (h : ‖(1 : R)‖ = 1) : Subring R :=
  { bl R 1 zero_le_one with one_mem' := h.le, mul_mem' := fun a b => nml a b }
theorem norm_mul_sub_mul_le_of_norm_le_one {x' y' : R} (a : ‖x - x'‖ ≤ r) (b : ‖y - y'‖ ≤ r) (c : ‖x'‖ ≤ 1) (d : ‖y‖ ≤ 1) : ‖x * y - x' * y'‖ ≤ r := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
  exact ultrametric_norm_add_le₁₁ (norm_mul_le_of_right_le_one a d) (nml c b)
omit [IsUltrametricDist R] in
theorem npow (h1 : ‖(1 : R)‖ = 1) (h : ‖x‖ ≤ r) (k : ℕ) : ‖x ^ k‖ ≤ r ^ k := by
  induction k with
  | zero => simp [h1]
  | succ k a => rw [pow_succ, pow_succ]; exact nmul a h
def eqs {S : Type} [CommRing S] (f f' : S →+* R) (h0 : 0 ≤ r) (h1 : ‖(1 : R)‖ = 1) : Subring S where
  carrier := {x | ‖f x‖ ≤ 1 ∧ ‖f' x‖ ≤ 1 ∧ ‖f x - f' x‖ ≤ r}
  zero_mem' := by simpa
  one_mem' := by simpa [h1]
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, map_add, add_sub_add_comm]
    exact ⟨ultrametric_norm_add_le₁₁ a.1 b.1, ultrametric_norm_add_le₁₁ a.2.1 b.2.1, ultrametric_norm_add_le₁₁ a.2.2 b.2.2⟩
  neg_mem' a := by simpa [neg_add_eq_sub, norm_sub_rev] using a
  mul_mem' a b := by
    simp only [Set.mem_setOf_eq, map_mul]
    exact ⟨nml a.1 b.1, nml a.2.1 b.2.1, norm_mul_sub_mul_le_of_norm_le_one a.2.2 b.2.2 a.2.1 b.1⟩
end

structure Lev (R : Type) [NormedCommRing R] where
  Γ : Set R
  U : Set R
  ε : ℝ
  h1 : ‖(1 : R)‖ = 1
  hΓ : ∀ x ∈ Γ, ‖x‖ ≤ 1
  hU : ∀ x ∈ U, ‖x‖ ≤ 1
  e0 : 0 ≤ ε
  e1 : ε ≤ 1

namespace Lev
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] {W : Lev R} {x y : R} {D E : ℕ}
def S (W : Lev R) (D : ℕ) : AddSubgroup R :=
  AddSubgroup.ofSub {x | ∃ p ∈ GeneratorDegreeSubgroup W.Γ W.U D, ‖x - p‖ ≤ W.ε} ⟨0, 0, zero_mem _, by simpa using W.e0⟩ (by
    rintro x ⟨p, a, b⟩ y ⟨p', a', b'⟩
    exact ⟨p - p', sub_mem a a', by convert ultrametric_norm_sub_le₁₀ b b' using 2; ring⟩)
theorem of (h : x ∈ GeneratorDegreeSubgroup W.Γ W.U D) : x ∈ W.S D := ⟨x, h, by simpa using W.e0⟩
theorem near (h : x ∈ W.S D) (h' : ‖y - x‖ ≤ W.ε) : y ∈ W.S D := h.imp fun _ a => ⟨a.1, ntr h' a.2⟩
theorem small (h : ‖x‖ ≤ W.ε) : x ∈ W.S D := near (zero_mem _) (by simpa)
theorem nf (h : x ∈ GeneratorDegreeSubgroup W.Γ W.U D) : ‖x‖ ≤ 1 := GeneratorDegreeSubgroup.mem (ub W.h1) h W.hΓ W.hU
theorem nrm (h : x ∈ W.S D) : ‖x‖ ≤ 1 := by
  obtain ⟨p, a, b⟩ := h
  simpa using ultrametric_norm_add_le₁₁ (b.trans W.e1) (nf a)
theorem mono {W' : Lev R} (h : x ∈ W.S D) (h1 : W.Γ ⊆ W'.Γ) (h2 : W.U ⊆ W'.U) (h3 : W.ε ≤ W'.ε) (h4 : D ≤ E) : x ∈ W'.S E :=
  h.imp fun _ a => ⟨GeneratorDegreeSubgroup.mono a.1 h1 h2 h4, a.2.trans h3⟩
theorem up (h : x ∈ W.S D) (h4 : D ≤ E) : x ∈ W.S E := mono h le_rfl le_rfl le_rfl h4
theorem mul (h : x ∈ W.S D) (h' : y ∈ W.S E) : x * y ∈ W.S (D + E) := by
  have := nrm h'
  obtain ⟨p, a, b⟩ := h
  obtain ⟨p', a', b'⟩ := h'
  exact ⟨_, GeneratorDegreeSubgroup.mul a a', norm_mul_sub_mul_le_of_norm_le_one b b' (nf a) this⟩
theorem int (k : ℤ) : (k : R) ∈ W.S D := of (GeneratorDegreeSubgroup.int k)
theorem one : (1 : R) ∈ W.S D := of GeneratorDegreeSubgroup.one
theorem ml (h : x ∈ W.S 0) (h' : y ∈ W.S E) : x * y ∈ W.S E := by simpa using mul h h'
theorem pow (h : x ∈ W.S D) (k : ℕ) : x ^ k ∈ W.S (k * D) := by
  induction k with
  | zero => simpa using one
  | succ k a => rw [pow_succ, Nat.succ_mul]; exact mul a h
theorem map {A : Type} [CommRing A] {Γ U : Set A} (f : A →+* R) (h1 : ∀ x ∈ Γ, f x ∈ W.S E) (h2 : ∀ x ∈ U, f x ∈ W.S 0)
    {x : A} (h : x ∈ GeneratorDegreeSubgroup Γ U D) : f x ∈ W.S (D * E) := by
  change HasGeneratorDegreeLE _ _ _ _ at h
  induction h with
  | one => rw [map_one]; exact one
  | sub _ _ a b => rw [map_sub]; exact sub_mem a b
  | mu u _ a => rw [map_mul]; exact ml (h2 _ u) a
  | mg u _ a => rw [map_mul, Nat.succ_mul, add_comm]; exact mul (h1 _ u) a
theorem inv {x' y' : R} {δ : ℝ} {m : ℕ} (hx : x ∈ W.S D) (hx' : x' ∈ W.S E) (h : ‖x * x' - 1‖ ≤ δ) (hm : δ ^ m ≤ W.ε)
    (hy : ‖y'‖ ≤ 1) (e : y' * x = 1) : y' ∈ W.S ((m + 1) * (D + E)) := by
  have h1 : ∑ i ∈ Finset.range m, (1 - x * x') ^ i ∈ W.S (m * (D + E)) := sum_mem fun i hi =>
    up (pow (sub_mem one (mul hx hx')) i) (Nat.mul_le_mul_right _ (Finset.mem_range.1 hi).le)
  refine near (up (mul h1 hx') (by rw [Nat.succ_mul]; omega)) ?_
  have h2 := mul_neg_geom_sum (1 - x * x') m
  rw [show y' - (∑ i ∈ Finset.range m, (1 - x * x') ^ i) * x' = y' * (1 - x * x') ^ m by
    linear_combination (-y') * h2 + (x' * ∑ i ∈ Finset.range m, (1 - x * x') ^ i) * e]
  exact nml hy ((npow W.h1 (by rwa [norm_sub_rev]) m).trans hm)
theorem der (δ : Derivation ℤ R R) (hb : ∀ x, ‖δ x‖ ≤ ‖x‖) (h1 : ∀ x ∈ W.Γ, δ x = 0) (h2 : ∀ x ∈ W.U, δ x ∈ W.S E)
    (h : x ∈ W.S D) : δ x ∈ W.S (D + E) := by
  obtain ⟨p, a, b⟩ := h
  refine near (x := δ p) ?_ (by rw [← map_sub]; exact (hb _).trans b)
  clear b
  change HasGeneratorDegreeLE _ _ _ _ at a
  induction a with
  | one => simp
  | sub _ _ a b => rw [map_sub]; exact sub_mem a b
  | mu u h a => rw [δ.leibniz]; exact add_mem (ml (of (GeneratorDegreeSubgroup.ofU u)) a) (mul (of h) (h2 _ u))
  | mg u h a =>
    rw [δ.leibniz, h1 _ u, smul_zero, add_zero]
    exact up (mul (of (GeneratorDegreeSubgroup.ofG u)) a) (by omega)
theorem exists_mem_subring_norm_sub_le (V : Subring R) (h1 : W.Γ ⊆ V) (h2 : W.U ⊆ V) (h : x ∈ W.S D) : ∃ p ∈ V, ‖x - p‖ ≤ W.ε :=
  h.imp fun _ a => ⟨GeneratorDegreeSubgroup.mem V a.1 h1 h2, a.2⟩
end Lev

section
variable {q : ℕ} [Fact q.Prime] {E : Type} [NormedCommRing E] [NormedAlgebra ℚ_[q] E]
abbrev qi (q : ℕ) : ℝ := (q : ℝ)⁻¹
theorem q1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
theorem qi0 : 0 < qi q := inv_pos.2 (one_pos.trans q1)
theorem qi1 : qi q < 1 := inv_lt_one_of_one_lt₀ q1
theorem qp0 (m : ℕ) : 0 ≤ qi q ^ m := pow_nonneg qi0.le m
theorem qp1 (m : ℕ) : qi q ^ m ≤ 1 := pow_le_one₀ qi0.le qi1.le
theorem inv_prime_pow_antitone {m k : ℕ} (h : m ≤ k) : qi q ^ k ≤ qi q ^ m := pow_le_pow_of_le_one qi0.le qi1.le h
theorem norm_prime_pow_mul₃ (m : ℕ) (x : E) : ‖(q : E) ^ m * x‖ = qi q ^ m * ‖x‖ := by
  rw [← map_natCast (algebraMap ℚ_[q] E), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
theorem norm_prime_pow_mul_le (m : ℕ) {x : E} (h : ‖x‖ ≤ 1) : ‖(q : E) ^ m * x‖ ≤ qi q ^ m := by
  rw [norm_prime_pow_mul₃]; exact mul_le_of_le_one_right (qp0 m) h
theorem exists_eq_prime_pow_mul_of_norm_le₃ (m : ℕ) {x : E} (h : ‖x‖ ≤ qi q ^ m) : ∃ y, ‖y‖ ≤ 1 ∧ x = q ^ m * y := by
  have e : (q : E) ^ m * (((q : ℚ_[q]) ^ m)⁻¹ • x) = x := by
    rw [← map_natCast (algebraMap ℚ_[q] E), ← map_pow, ← Algebra.smul_def, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero)), one_smul]
  refine ⟨_, ?_, e.symm⟩
  rw [← e, norm_prime_pow_mul₃] at h
  exact (mul_le_iff_le_one_right (pow_pos qi0 m)).1 h
omit [NormedAlgebra ℚ_[q] E] in
theorem zero_of {x : E} (h : ∀ m, ‖x‖ ≤ qi q ^ m) : x = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) (qi1 (q := q))
  exact absurd (h m) (not_le.2 hm)
theorem exists_int_norm_algebraMap_sub_le (h1 : ‖(1 : E)‖ = 1) {c : ℚ_[q]} (h : ‖c‖ ≤ 1) (m : ℕ) : ∃ k : ℤ, ‖algebraMap ℚ_[q] E c - k‖ ≤ qi q ^ m := by
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 (PadicInt.denseRange_intCast (p := q)) ⟨c, h⟩ _ (pow_pos (qi0 (q := q)) m)
  refine ⟨k, ?_⟩
  rw [← map_intCast (algebraMap ℚ_[q] E), ← map_sub, norm_algebraMap, h1, mul_one]
  rw [← dist_eq_norm, ← PadicInt.coe_intCast]
  exact hk.le
end

end MumfordTateTateForms.LG.LevelRing.T
