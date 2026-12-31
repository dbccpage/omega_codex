import Mathlib
open Matrix
open scoped Kronecker
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
variable {G O ι κ : Type} [CommRing O]

def ext (b : ι → O) (M : Matrix ι ι O) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) O := fromBlocks 1 0 (.of fun a _ => b a) M

theorem ext_mul [Fintype ι] (b b' : ι → O) (M M') : ext b M * ext b' M' = ext (b + M *ᵥ b') (M * M') := by
  ext (a | a) (c | c) <;> simp [ext, mul_apply, mulVec, dotProduct]

variable [CommGroup G] [MulSemiringAction G O]
theorem smul_ext (u : G) (b : ι → O) (M) : u • ext b M = ext (u • b) (u • M) := by ext (a | a) (c | c) <;> simp [ext]
theorem smul_kron (u : G) (M : Matrix ι ι O) (N : Matrix κ κ O) : u • (M ⊗ₖ N) = (u • M) ⊗ₖ (u • N) := by ext; simp
theorem act_mulVec [Fintype ι] (u : G) (M : Matrix ι ι O) (x : ι → O) : u • (M *ᵥ x) = (u • M) *ᵥ (u • x) := by
  ext; simp [mulVec, dotProduct, Finset.smul_sum]

variable [DecidableEq ι] [DecidableEq κ]
def Tri (deg : ι → ℕ) (d : ι → O) (M : Matrix ι ι O) : Prop := ∀ a b, deg a ≤ deg b → M a b = diagonal d a b

variable {deg : ι → ℕ}
namespace Tri
variable {d x : ι → O} {M : Matrix ι ι O} (h : Tri deg d M)
include h
theorem zero {a b} (l : deg a < deg b) : M a b = 0 := (h a b l.le).trans (diagonal_apply_ne _ fun e => l.ne (e ▸ rfl))
theorem smul (c : O) : Tri deg (c * d ·) (c • M) := fun a b l => by simp [h a b l, diagonal_apply]
theorem extend (b : ι → O) : Tri (Sum.elim 0 (deg · + 1)) (Sum.elim 1 d) (ext b M) := by
  rintro (a | a) (c | c) l
  · simp [IteratedIntegrals.ext]
  · simp [IteratedIntegrals.ext]
  · simp at l
  · simpa [IteratedIntegrals.ext, diagonal_apply] using h a c (by simpa using l)
theorem kron {deg' : κ → ℕ} {d' N} (k : Tri deg' d' N) : Tri (fun a : ι × κ => deg a.1 + deg' a.2) (fun a => d a.1 * d' a.2) (M ⊗ₖ N) := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩ l
  dsimp only at l
  rw [← diagonal_kronecker_diagonal, kronecker_apply, kronecker_apply]
  rcases lt_trichotomy (deg a) (deg b) with t | t | t
  · rw [← h a b t.le, h.zero t, zero_mul, zero_mul]
  · rw [h a b t.le, k a' b' (by omega)]
  · rw [← k a' b' (by omega), k.zero (by omega), mul_zero, mul_zero]
variable [Fintype ι]
theorem lead {a} (z : ∀ b, deg b < deg a → x b = 0) : (M *ᵥ x) a = d a * x a := by
  rw [← mulVec_diagonal]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_or_ge (deg b) (deg a) with l | l
  exacts [by simp [z b l], by simp [h a b l]]
theorem cancel (r : ∀ a, IsLeftRegular (d a)) {n : ℕ} (z : ∀ a, deg a < n → (M *ᵥ x) a = 0) : ∀ a, deg a < n → x a = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine fun a l => r a ?_
    simpa [h.lead fun b t => ih (fun c _ => z c (by omega)) b (t.trans_le (Nat.le_of_lt_succ l))] using z a l
end Tri

variable [TopologicalSpace G] [TopologicalSpace O]
def Kills (g : O) (δ : G → O) : Prop := ∀ z : G → G → O, Continuous ↿z → (∀ u v w, δ u * u • z v w + z u (v * w) = z (u * v) w + z u v) →
  ∃ c : G → O, Continuous c ∧ ∀ u v, g * z u v = c u + δ u * u • c v - c (u * v)

def Splits (L : O) (θ : G → O) (Q : (G → O) → O → Prop) : Prop := ∀ (N : ℕ) (b : G → O), Continuous b →
  (∀ u v, L * b (u * v) = L * b u + θ u * u • (L * b v)) → ∃ (h g : O) (c : G → O), Continuous c ∧ Q b g ∧
    (∀ u, θ u * u • g - g = L ^ N * c u) ∧ ∀ u, L * b u = θ u * u • (L * h + g) - (L * h + g)

variable [IsTopologicalRing O] [ContinuousSMul G O] [Fintype ι] {ρ : G → Matrix ι ι O} (hc : Continuous ρ)
include hc

theorem exists_lift [ContinuousMul G] (hρ : ∀ u v, ρ (u * v) = ρ u * u • ρ v) {δ : ι → G → O} (t : ∀ u, Tri deg (δ · u) (ρ u))
    {g : O} (hg : ∀ u : G, u • g = g) (k : ∀ a, Kills g (δ a)) {o : ι} (ho : ∀ a, deg a = 0 ↔ a = o) {w : G → O} (cw : Continuous w)
    (hw : ∀ u v, w (u * v) = w u + δ o u * u • w v) :
    ∃ (n : ℕ) (b : G → ι → O), Continuous b ∧ (∀ u, b u o = g ^ n * w u) ∧ ∀ u v, b (u * v) = b u + ρ u *ᵥ (u • b v) := by
  let D (b : G → ι → O) (u v : G) := b u + ρ u *ᵥ (u • b v) - b (u * v)
  suffices H : ∀ n, ∃ b : G → ι → O, Continuous b ∧ (∀ u, b u o = g ^ n * w u) ∧ ∀ u v a, deg a ≤ n → D b u v a = 0 by
    obtain ⟨b, c, e, z⟩ := H (Finset.univ.sup deg)
    exact ⟨_, b, c, e, fun u v => funext fun a => (sub_eq_zero.1 (z u v a (Finset.le_sup (Finset.mem_univ a)))).symm⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun u _ => w u, by fun_prop, by simp, fun u v a l => ?_⟩
    obtain rfl := (ho a).1 (by omega)
    simp only [D, Pi.sub_apply, Pi.add_apply]
    rw [(t u).lead fun b _ => by omega, hw]; simp
  | succ n ih =>
    obtain ⟨b, cb, e, z⟩ := ih
    have dd (u v x : G) : ρ u *ᵥ (u • D b v x) + D b u (v * x) = D b (u * v) x + D b u v := by
      simp only [D, smul_sub, smul_add, act_mulVec, mulVec_sub, mulVec_add, hρ, mul_smul, mulVec_mulVec, mul_assoc]; abel
    have cD : Continuous fun q : G × G => D b q.1 q.2 :=
      (cb.fst'.add (hc.fst'.matrix_mulVec (continuous_fst.smul cb.snd'))).sub (cb.comp continuous_mul)
    have this (a) : ∃ c : G → O, Continuous c ∧ (deg a ≤ n → c = 0) ∧ (deg a ≤ n + 1 → ∀ u v, g * D b u v a = c u + δ a u * u • c v - c (u * v)) := by
      by_cases l : deg a = n + 1
      · obtain ⟨c, h, h'⟩ := k a (D b · · a) ((continuous_apply a).comp cD) fun u v x => by
          have := congrFun (dd u v x) a
          rwa [Pi.add_apply, (t u).lead fun a' _ => by rw [Pi.smul_apply, z _ _ _ (by omega), smul_zero]] at this
        exact ⟨c, h, by omega, fun _ => h'⟩
      · exact ⟨0, continuous_const, fun _ => rfl, fun _ u v => by rw [z _ _ _ (by omega)]; simp⟩
    choose c cc c0 c1 using this
    refine ⟨fun u => g • b u - (c · u), (cb.const_smul g).sub (continuous_pi cc), fun u => ?_, fun u v a l => ?_⟩
    · simp [e, c0 o (by simp [(ho o).2]), pow_succ', mul_assoc]
    · have s : u • g • b v = g • u • b v := by ext; simp [hg]
      have := c1 a l u v
      simp only [D, smul_sub, s, mulVec_sub, mulVec_smul (ρ u) g, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [(t u).lead (x := u • (c · v)) fun a' _ => by simp [c0 a' (by omega)], Pi.smul_apply]
      linear_combination this

theorem exists_period {P : Matrix ι ι O} {L : O} (r : IsLeftRegular L) (t : Tri deg (fun a => L ^ (deg a + 1)) P) {N : ℕ} (det : P.det = L ^ N)
    {θ : ι → G → O} (hθ : ∀ a u v, θ a (u * v) = θ a u * u • θ a v) (hP : ∀ u, P * ρ u = diagonal (θ · u) * u • P)
    {Q : ι → (G → O) → O → Prop} (k : ∀ a, Splits (L ^ (deg a + 1)) (θ a) (Q a))
    {b : G → ι → O} (cb : Continuous b) (hb : ∀ u v, b (u * v) = b u + ρ u *ᵥ (u • b v)) :
    ∃ h g : ι → O, (∀ a, ∃ w, Q a w (g a) ∧ (deg a = 0 → w = (b · a))) ∧ ∀ u a, (P *ᵥ b u) a = θ a u * u • (P *ᵥ h + g) a - (P *ᵥ h + g) a := by
  have eq (u : G) (x : ι → O) (a) : (P *ᵥ ρ u *ᵥ (u • x)) a = θ a u * u • (P *ᵥ x) a := by
    rw [mulVec_mulVec, hP, ← mulVec_mulVec, mulVec_diagonal, ← act_mulVec]; rfl
  suffices H : ∀ n, ∃ (h g : ι → O) (x : G → ι → O), Continuous x ∧ (n = 0 → x = b) ∧ (∀ u a, deg a < n → x u a = 0) ∧ (∀ a, n ≤ deg a → g a = 0) ∧
      (∀ a, deg a < n → ∃ w, Q a w (g a) ∧ (deg a = 0 → w = (b · a))) ∧
      ∀ u a, (P *ᵥ x u) a = (P *ᵥ b u) a - (θ a u * u • (P *ᵥ h + g) a - (P *ᵥ h + g) a) by
    obtain ⟨h, g, x, -, -, z, -, q, e⟩ := H (Finset.univ.sup deg + 1)
    have l (a) := Nat.lt_succ_of_le (Finset.le_sup (f := deg) (Finset.mem_univ a))
    exact ⟨h, g, fun a => q a (l a), fun u a => by rw [← sub_eq_zero, ← e, show x u = 0 from funext fun a => z u a (l a)]; simp⟩
  intro n
  induction n with
  | zero => exact ⟨0, 0, b, cb, by simp⟩
  | succ n ih =>
    obtain ⟨h, g, x, cx, x0, z, g0, q, e⟩ := ih
    have ld (u a) (l : deg a ≤ n) : (P *ᵥ x u) a = L ^ (deg a + 1) * x u a := t.lead fun a' _ => z u a' (by omega)
    have this (a) : ∃ (h g : O) (c : G → O), Continuous c ∧ (deg a ≠ n → h = 0 ∧ g = 0) ∧ (deg a = n → Q a (x · a) g) ∧ (∀ u, θ a u * u • g - g = L ^ N * c u) ∧
        (deg a ≤ n → ∀ u, L ^ (deg a + 1) * x u a = θ a u * u • (L ^ (deg a + 1) * h + g) - (L ^ (deg a + 1) * h + g)) := by
      by_cases l : deg a = n
      · obtain ⟨h, g, c, cc, q, d, e⟩ := k a N (x · a) ((continuous_apply a).comp cx) fun u v => by
          simp only [← ld _ a l.le, e]
          generalize (P *ᵥ h + g) a = y
          simp only [hb, mulVec_add, Pi.add_apply, eq, hθ, mul_smul, smul_sub, smul_mul']; ring
        exact ⟨h, g, fun u => L ^ (deg a * N) * c u, by fun_prop, (absurd l ·), fun _ => q, fun u => by rw [d]; ring, fun _ => e⟩
      · exact ⟨0, 0, 0, continuous_const, by simp, (absurd · l), by simp, fun _ u => by simp [z u a (by omega)]⟩
    choose h' g' c cc z' q' d e' using this
    have key (u a) : (P *ᵥ (x u - (ρ u *ᵥ (u • h') - h') - P.adjugate *ᵥ (c · u))) a =
        (P *ᵥ x u) a - (θ a u * u • (P *ᵥ h' + g') a - (P *ᵥ h' + g') a) := by
      simp only [mulVec_sub, Pi.sub_apply, eq]
      rw [mulVec_mulVec, mul_adjugate, det, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, ← d, Pi.add_apply, smul_add]; ring
    refine ⟨h + h', g + g', fun u => x u - (ρ u *ᵥ (u • h') - h') - P.adjugate *ᵥ (c · u),
      (cx.sub ((hc.matrix_mulVec (continuous_id.smul continuous_const)).sub continuous_const)).sub (continuous_const.matrix_mulVec (continuous_pi cc)),
      by simp, fun u => t.cancel (fun _ => r.pow _) fun a l => ?_, fun a l => ?_, fun a l => ?_, fun u a => ?_⟩
    · rw [key, ld u a (by omega), Pi.add_apply, t.lead fun a' _ => (z' a' (by omega)).1, e' a (by omega)]; exact sub_self _
    · simp [g0 a (by omega), z' a (by omega)]
    · by_cases m : deg a = n
      · exact ⟨(x · a), by simpa [g0 a m.ge] using q' a m, fun _ => by rw [x0 (by omega)]⟩
      · simpa [z' a m] using q a (by omega)
    · rw [key, e]; simp only [mulVec_add, Pi.add_apply, smul_add]; ring
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
