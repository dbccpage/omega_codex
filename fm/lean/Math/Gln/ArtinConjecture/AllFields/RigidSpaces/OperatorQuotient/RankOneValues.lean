import Mathlib
namespace ArtinAllFields.OperatorCalculus.RankOneValues
open Polynomial Filter

variable {R E : Type} [CommRing R] [Ring E] [Algebra R E] {z f g : E} {r s c : R} {n : ℕ}

def V (z f : E) (r : R) : Prop := ∃ n : ℕ, z ^ n * f * z ^ n = r • (z ^ n * z ^ n)

def IsInvertibleOnPowerImage (z : E) (n : ℕ) : Prop := ∀ m : ℕ, ∃ u, u * z ^ m = z ^ n ∧ z ^ m * u = z ^ n

theorem split_of_pow_mul_aeval_eq_zero {Q : R[X]} (u : IsUnit (Q.coeff 0)) (h : z ^ n * aeval z Q = 0) : IsInvertibleOnPowerImage z n := by
  intro m
  have : IsCoprime X Q := by
    rw [← X_mul_divX_add Q]
    exact ((isCoprime_one_right (x := X)).of_isCoprime_of_dvd_right (u.map C).dvd).mul_add_left_right _
  obtain ⟨a, b, e⟩ := this.pow_left (m := m)
  have : aeval z (X ^ n * a * X ^ m) = z ^ n := by
    rw [show X ^ n * a * X ^ m = X ^ n - X ^ n * Q * b by linear_combination X ^ n * e]; simp [h]
  refine ⟨aeval z (X ^ n * a), by simpa using this, ?_⟩
  rw [mul_comm] at this; simpa using this

theorem sandwich {a b u : E} (h : a * f * a = r • (a * a)) (h1 : u * a = b) (h2 : a * u = b) : b * f * b = r • (b * b) := by
  have : u * a * f * (a * u) = r • (u * a * (a * u)) := by simpa [mul_assoc] using congr(u * $h * u)
  rwa [h1, h2] at this

namespace V

theorem ev (h : V z f r) : ∀ᶠ n : ℕ in atTop, z ^ n * f * z ^ n = r • (z ^ n * z ^ n) :=
  eventually_atTop.2 (h.imp fun _ h _ le => sandwich h (pow_sub_mul_pow z le) (pow_mul_pow_sub z le))

theorem pow_mul_mul_pow_eq_smul (h : V z f r) (k : IsInvertibleOnPowerImage z n) : z ^ n * f * z ^ n = r • (z ^ n * z ^ n) :=
  let ⟨m, h⟩ := h; let ⟨_, a, b⟩ := k m; sandwich h a b

theorem eigen (h : V z f r) (k : IsInvertibleOnPowerImage z n) (c : Commute f z) : f * z ^ n = r • z ^ n := by
  obtain ⟨m, h⟩ := h
  obtain ⟨u, -, e⟩ := k (m + m)
  rw [← (c.pow_right m).eq, mul_assoc, ← pow_add] at h
  rw [← e, ← mul_assoc, h, smul_mul_assoc]

theorem one : V z 1 (1 : R) := ⟨0, by simp⟩

theorem add (h : V z f r) (k : V z g s) : V z (f + g) (r + s) :=
  (h.ev.and k.ev).exists.imp fun _ h => by rw [mul_add, add_mul, h.1, h.2, add_smul]

theorem smul (h : V z f r) (c : R) : V z (c • f) (c * r) := h.imp fun _ h => by simp [h, mul_smul]

theorem sub (h : V z f r) (k : V z f s) : V z 0 (r - s) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem mul (h : V z f r) (k : V z g s) (c : Commute f z ∨ Commute g z) : V z (f * g) (r * s) := by
  refine (h.ev.and k.ev).exists.imp fun n ⟨h, k⟩ => ?_
  rcases c with c | c <;> replace c := c.pow_right n
  · simp only [mul_assoc] at *
    rw [← c.left_comm, k, mul_smul_comm, c.left_comm, h, smul_smul, mul_comm]
  · rw [← mul_assoc, c.right_comm, h, smul_mul_assoc, ← c.right_comm, k, smul_smul]

theorem pow_iff (hn : n ≠ 0) : V (z ^ n) f r ↔ V z f r := by
  refine ⟨fun ⟨m, h⟩ => ⟨n * m, by rwa [pow_mul]⟩, fun h => (eventually_atTop.1 h.ev).imp fun m h => ?_⟩
  rw [← pow_mul]; exact h _ (Nat.le_mul_of_pos_left _ (by omega))

theorem smul_iff (u : IsUnit c) : V (c • z) f r ↔ V z f r := exists_congr fun n => by
  simp only [_root_.smul_pow, smul_mul_assoc, mul_smul_comm, smul_comm r, (u.pow n).smul_left_cancel]

end V

theorem IsInvertibleOnPowerImage.exists_idem (k : IsInvertibleOnPowerImage z n) : ∃ e : E, e * e = e ∧ z ^ n * e = z ^ n ∧ e * z ^ n = z ^ n ∧ ∀ f (r : R), V z f r ↔ e * f * e = r • e := by
  obtain ⟨u, a, b⟩ := k (n + n)
  rw [pow_add] at a b
  have c : z ^ n * u = u * z ^ n := by
    conv_lhs => rw [← a, mul_assoc, b]
  rw [mul_assoc, c] at b
  rw [← mul_assoc] at a
  have i : u * z ^ n * (u * z ^ n) = u * z ^ n := by rw [mul_assoc, b]
  exact ⟨_, i, b, a, fun f r => ⟨fun h => by rw [sandwich (h.pow_mul_mul_pow_eq_smul k) rfl c, i], fun h => ⟨n, sandwich (by rwa [i]) b a⟩⟩⟩

theorem V.through (k : IsInvertibleOnPowerImage z n) (h : V z f r) (hc : V z z c) (h' : V z g s) : V z (f * z ^ n * g) (r * c ^ n * s) := by
  have p (m : ℕ) : V z (z ^ m) (c ^ m) := by
    induction m with
    | zero => simpa using V.one
    | succ m ih => simpa [pow_succ] using ih.mul hc (.inr rfl)
  specialize p n
  obtain ⟨e, -, a, b, k⟩ := k.exists_idem (R := R)
  rw [k] at h h' p ⊢
  rw [b, a] at p
  simp only [p, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h, h']
  module

variable {Z H : Type} [AddCommGroup Z] [Module R Z] [AddCommGroup H] [Module R H]

theorem V.conj_iff {a : H →ₗ[R] Z} {b : Z →ₗ[R] H} (e : ∀ v, a (b v) = v) {z : Module.End R Z} {f : Module.End R H} :
    V (b ∘ₗ z ∘ₗ a) f r ↔ V z (a ∘ₗ f ∘ₗ b) r := by
  have p (n : ℕ) (v) : ((b ∘ₗ z ∘ₗ a) ^ (n + 1)) v = b ((z ^ (n + 1)) (a v)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' z]; simp [ih, e]
  have q {E : Type} [Ring E] [Algebra R E] (z f : E) : V z f r ↔ ∃ n, z ^ (n + 1) * f * z ^ (n + 1) = r • (z ^ (n + 1) * z ^ (n + 1)) :=
    ⟨fun h => (eventually_atTop.1 h.ev).imp fun n h => h _ n.le_succ, fun ⟨_, h⟩ => ⟨_, h⟩⟩
  simp only [q, LinearMap.ext_iff, Module.End.mul_apply, LinearMap.smul_apply, p, e, LinearMap.comp_apply]
  exact exists_congr fun n => ⟨fun h v => by simpa [e] using congr(a $(h (b v))), fun h v => by simp [h]⟩

theorem V.rank_one (q : Z →ₗ[R] H) (sq : Function.Surjective q) (φ : Z →ₗ[R] R) (y y' : Z) (I : Ideal R) (z f : Module.End R H)
    (h1 : ∀ v, z (q v) = φ v • q y) (h2 : ∀ v, q v = 0 → φ v ∈ I) (h3 : ∀ r ∈ I, r • q y = 0)
    {Q : R[X]} (u : IsUnit (Q.coeff 0)) (hQ : z ^ n * aeval z Q = 0) (hf : f (q y) = q y') :
    V z f r ↔ Q.coeff 0 * r + Q.divX.eval (φ y) * φ y' ∈ Ideal.span {Q.eval (φ y)} ⊔ I := by
  have ae (P : R[X]) : aeval z P (q y) = P.eval (φ y) • q y := Module.End.aeval_apply_of_mem_apply_eq_smul (h1 y)
  have p (m : ℕ) : (z ^ m) (q y) = φ y ^ m • q y := by simpa using ae (X ^ m)
  have key (m : ℕ) : z ^ (m + 1) * f * z ^ (m + 1) = r • (z ^ (m + 1) * z ^ (m + 1)) ↔
      ∀ v, (φ v * φ y ^ m * φ y ^ m * (φ y' - r * φ y)) • q y = 0 := by
    rw [LinearMap.ext_iff, sq.forall]
    refine forall_congr' fun v => ?_
    simp only [pow_succ, Module.End.mul_apply, LinearMap.smul_apply, h1, map_smul, p, hf]
    constructor <;> intro h <;> linear_combination (norm := module) h
  set J := Ideal.span {Q.eval (φ y)} ⊔ I
  have e : φ y * Q.divX.eval (φ y) + Q.coeff 0 ∈ J := Ideal.mem_sup_left (Ideal.subset_span (by
    simpa only [eval_add, eval_mul, eval_X, eval_C, Set.mem_singleton_iff] using congr(eval (φ y) $(X_mul_divX_add Q))))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, add_eq_zero_iff_eq_neg'] at e
  replace u := u.map (Ideal.Quotient.mk J)
  rw [e, IsUnit.neg_iff, IsUnit.mul_iff] at u
  trans Ideal.Quotient.mk J (φ y' - r * φ y) = 0
  swap
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← u.2.mul_right_eq_zero]
    simp only [map_add, map_sub, map_mul, e]
    constructor <;> intro h <;> linear_combination h
  constructor <;> intro h
  · obtain ⟨m, h⟩ := eventually_atTop.1 h.ev
    have := (key m).1 (h _ m.le_succ) y
    rw [← map_smul] at this
    have := (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.mem_sup_right (h2 _ this))
    simpa only [map_smul, smul_eq_mul, map_mul, map_pow, mul_assoc, u.1.mul_right_eq_zero, u.1.mul_left_eq_zero,
      (u.1.pow m).mul_right_eq_zero] using this
  · obtain ⟨a, b, hb, e⟩ := Ideal.mem_span_singleton_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    refine ⟨_, (key n).2 fun v => ?_⟩
    have : Q.eval (φ y) • φ y ^ n • q y = 0 := by simpa [ae, p] using congr($hQ (q y))
    rw [← e]
    linear_combination (norm := module) (φ v * φ y ^ n * a) • this + (φ v * φ y ^ n * φ y ^ n) • h3 b hb

end ArtinAllFields.OperatorCalculus.RankOneValues
