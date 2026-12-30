import Mathlib
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
open Function
variable {T R M : Type} [CommRing T] [CommRing R] [AddCommGroup M] [Module T M] {J : Ideal T} {w : T} {m : ℕ} {x : T →+* R}

variable (T M) in
def Short (ℓ : ℕ) : Prop := ∀ (𝔮 : Ideal T) (F : ℕ → Submodule T M), 𝔮.IsPrime → Antitone F →
  (∀ i, ∀ a ∈ F i, ∀ P : Ideal T, P.IsPrime → (∀ r : T, r • a = 0 → r ∈ P) → P ≤ 𝔮 → 𝔮 ≤ P) → ∃ i < ℓ, ∀ a ∈ F i, ∃ s ∉ 𝔮, s • a ∈ F (i + 1)

variable (T M) in
theorem exists_short [IsNoetherianRing T] [fin : Module.Finite T M] : ∃ ℓ, Short T M ℓ := by
  induction fin using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime T with
  | subsingleton N => exact ⟨1, fun 𝔮 F q _ _ => ⟨0, one_pos, fun a _ => ⟨1, 𝔮.one_notMem, by rw [Subsingleton.elim ((1 : T) • a) 0]; exact zero_mem _⟩⟩⟩
  | quotient N P f =>
    obtain ⟨g, su, z⟩ : ∃ g : T →ₗ[T] N, Surjective g ∧ ∀ r, g r = 0 ↔ r ∈ P.1 := ⟨f.symm ∘ₗ P.1.mkQ, f.symm.surjective.comp P.1.mkQ_surjective,
      fun r => f.symm.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)⟩
    refine ⟨2, fun 𝔮 F q _ h => ?_⟩
    by_cases k : ∃ s ∉ 𝔮, g s ∈ F 1
    · obtain ⟨s, n, k⟩ := k
      refine ⟨0, two_pos, su.forall.2 fun r _ => ⟨s, n, ?_⟩⟩
      rw [← map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul]; exact (F 1).smul_mem r k
    · refine ⟨1, one_lt_two, su.forall.2 fun r hr => ?_⟩
      by_contra n
      have l (s) (e : s * r ∈ P.1) : s ∈ 𝔮 := by_contra fun o => n ⟨s, o, by rw [← map_smul, smul_eq_mul, (z _).2 e]; exact zero_mem _⟩
      have nr : r ∉ P.1 := fun e => 𝔮.one_notMem (l 1 (by simpa))
      exact k ⟨r, fun e => nr (h 1 _ hr P.1 P.2 (fun s e => (P.2.mem_or_mem ((z _).1 ((g.map_smul s r).trans e))).resolve_right nr)
        (fun s e => l s (P.1.mul_mem_right _ e)) e), hr⟩
  | exact N₁ N₂ N₃ f g hf hg ex h₁ h₃ =>
    obtain ⟨⟨a, h₁⟩, b, h₃⟩ := And.intro h₁ h₃
    refine ⟨b * a, fun 𝔮 F q an h => ?_⟩
    obtain ⟨i, li, hi⟩ := h₃ 𝔮 (fun i => (F (i * a)).map g) q (fun _ _ l => Submodule.map_mono (an (Nat.mul_le_mul_right a l))) (by
      rintro i _ ⟨y, my, rfl⟩ P pr k
      exact h _ y my P pr fun r e => k r (by rw [← map_smul, e, map_zero]))
    obtain ⟨k, lk, hk⟩ := h₁ 𝔮 (fun k => (F (i * a + k)).comap f) q (fun _ _ l => Submodule.comap_mono (an (by omega)))
      fun _ y my P pr k => h _ (f y) my P pr fun r e => k r (hf (by simpa using e))
    refine ⟨i * a + k, by nlinarith, fun y my => ?_⟩
    obtain ⟨s, ns, y', my', e⟩ := hi (g y) ⟨y, an (by omega) my, rfl⟩
    replace my' : y' ∈ F (i * a + k + 1) := an (by rw [add_mul]; omega) my'
    obtain ⟨z, ez⟩ := (ex (s • y - y')).1 (by simp [e])
    obtain ⟨t, nt, mt⟩ := hk z (by rw [Submodule.mem_comap, ez]; exact sub_mem ((F _).smul_mem s my) (an (by omega) my'))
    rw [Submodule.mem_comap, map_smul, ez, smul_sub, smul_smul] at mt
    exact ⟨t * s, q.mul_notMem nt ns, (Submodule.sub_mem_iff_left _ ((F _).smul_mem t my')).1 mt⟩

variable (J) in
def Normal : Prop := ∀ a, ∀ c ∉ J, (∀ 𝔮 : Ideal T, 𝔮.IsPrime → (∀ P : Ideal T, P.IsPrime → J < P → P ≤ 𝔮 → 𝔮 ≤ P) →
  ∃ d ∉ J, ∀ t : ℕ, ∃ s ∉ 𝔮, ∃ r, s * d * a ^ t - c ^ t * r ∈ J) → ∃ r, a - c * r ∈ J

theorem normal_of_ufd [J.IsPrime] [UniqueFactorizationMonoid (T ⧸ J)] : Normal J := by
  have su := Ideal.Quotient.mk_surjective (I := J)
  have z (r) := Ideal.Quotient.eq_zero_iff_mem (I := J) (a := r)
  generalize Ideal.Quotient.mk J = φ at *
  intro a c nc h
  rw [← z] at nc
  obtain ⟨c', a', g, rp, ec, ea⟩ := UniqueFactorizationMonoid.exists_reduced_factors (φ c) nc (φ a)
  rw [← ec] at nc
  suffices IsUnit c' by
    obtain ⟨r, e⟩ : φ c ∣ φ a := by rw [← ec, ← ea]; exact mul_dvd_mul_left g this.dvd
    obtain ⟨r, rfl⟩ := su r
    exact ⟨r, (z _).1 (by simp [e])⟩
  by_contra nu
  obtain ⟨π, ir, dv⟩ := WfDvdMonoid.exists_irreducible_factor nu (right_ne_zero_of_mul nc)
  have := (Ideal.span_singleton_prime ir.ne_zero).2 ir.prime
  have mem (r) : r ∈ (Ideal.span {π}).comap φ ↔ π ∣ φ r := Ideal.mem_span_singleton
  obtain ⟨d, nd, h⟩ := h ((Ideal.span {π}).comap φ) inferInstance fun P pr lt le => by
    have kl : RingHom.ker φ ≤ P := fun r e => lt.le ((z r).1 e)
    obtain ⟨y, my, py⟩ := (Ideal.map_isPrime_of_surjective su kl).exists_mem_prime_of_ne_bot
      fun e => lt.not_ge fun r k => (z r).1 ((Ideal.map_eq_bot_iff_le_ker φ).1 e k)
    have := ir.dvd_symm py.irreducible (Ideal.mem_span_singleton.1 (Ideal.map_le_iff_le_comap.2 le my))
    intro r k
    have : r ∈ (P.map φ).comap φ := Ideal.mem_of_dvd (P.map φ) (this.trans ((mem r).1 k)) my
    rwa [Ideal.comap_map_of_surjective' φ su, sup_of_le_left kl] at this
  obtain ⟨t, nt⟩ := FiniteMultiplicity.of_prime_left ir.prime (mt (z d).1 nd)
  obtain ⟨s, ns, r, e⟩ := h (t + 1)
  rw [← z] at e
  simp only [map_sub, map_mul, map_pow, ← ec, ← ea] at e
  refine nt (ir.prime.pow_dvd_of_dvd_mul_left _ (a := φ s * a' ^ (t + 1)) (ir.prime.not_dvd_mul (mt (mem s).2 ns)
    fun k => ir.not_isUnit (rp dv (ir.prime.dvd_of_dvd_pow k))) ((pow_dvd_pow_of_dvd dv _).trans ⟨φ r, ?_⟩))
  exact mul_left_cancel₀ (pow_ne_zero (t + 1) (left_ne_zero_of_mul nc)) (by linear_combination e)

variable (J x) in
structure At : Prop where
  unit {r : T} : IsUnit (x r) ↔ r ∉ J
  surj (y : R) : ∃ r, ∃ u ∉ J, x u * y = x r

variable (J w m x) in
structure Jets : Prop extends At J x where
  mem {r : T} : x w ∣ x r ↔ r ∈ J
  zero : x w ^ m = 0
  cancel : ∀ k < m, ∀ y, x w ^ (k + 1) ∣ x w * y → x w ^ k ∣ y

theorem Jets.lead (h : Jets J w m x) {y} : ∀ k < m, x w ^ (k + 1) ∣ x w ^ k * y → x w ∣ y
  | 0, _, e => by simpa using e
  | k + 1, l, e => h.lead k (by omega) (h.cancel _ l _ (by rwa [← mul_assoc, ← pow_succ']))

variable [pr : J.IsPrime]

theorem At.denom (h : At J x) (χ : M →ₛₗ[x] R) (z : R) {N : Submodule T M} (fg : N.FG) : (∀ a ∈ N, z ∣ χ a) → ∃ d ∉ J, ∀ a ∈ N, ∃ r, x d * χ a = z * x r := by
  induction N, fg using Submodule.fg_induction with
  | singleton a =>
    intro k
    obtain ⟨y, e⟩ := k a (Submodule.mem_span_singleton_self a)
    obtain ⟨r, d, n, k⟩ := h.surj y
    refine ⟨d, n, fun b mb => ?_⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 mb
    exact ⟨t * r, by rw [map_smulₛₗ, map_mul, e, ← k, smul_eq_mul]; ring⟩
  | sup N N' _ _ i i' =>
    intro k
    obtain ⟨⟨d, n, i⟩, d', n', i'⟩ := And.intro (i fun a e => k a (Submodule.mem_sup_left e)) (i' fun a e => k a (Submodule.mem_sup_right e))
    refine ⟨d * d', pr.mul_notMem n n', fun b mb => ?_⟩
    obtain ⟨a, e, a', e', rfl⟩ := Submodule.mem_sup.1 mb
    obtain ⟨⟨r, i⟩, r', i'⟩ := And.intro (i a e) (i' a' e')
    exact ⟨d' * r + d * r', by simp only [map_add, map_mul]; linear_combination x d' * i + x d * i'⟩

variable [IsNoetherian T M] {Q : Type} [AddCommGroup Q] [Module T Q] {ℓ n : ℕ} (h : Jets J w m x) (no : Normal J) (sh : Short T Q ℓ) (χ : M →ₛₗ[x] R) (π : M →ₗ[T] Q)
  (one : ∃ a, χ a = 1) (mul : ∀ a b, ∃ c, χ c = χ a * χ b) (ker : ∀ a, π a = 0 → ∃ b, χ a = x w * χ b)
  (small : ∀ a, x w ∣ χ a → ∀ P : Ideal T, P.IsPrime → (∀ r : T, r • π a = 0 → r ∈ P) → J < P)
include h no sh one mul ker small

theorem Jets.step (lt : ℓ * n < m) {a₀ y} (e₀ : χ a₀ = x w ^ n * y) : ∃ t, x w ∣ y - x t := by
  obtain ⟨b, c, nc, ey⟩ := h.surj y
  refine (no b c nc fun 𝔮 q ht => ?_).imp fun r k => (h.unit.2 nc).dvd_mul_left.1 (by simpa [mul_sub, ey] using h.mem.2 k)
  let F (k : ℕ) : Submodule T M := Submodule.comap χ (Ideal.span {x w ^ k})
  have mF {k a} : a ∈ F k ↔ x w ^ k ∣ χ a := Ideal.mem_span_singleton
  obtain ⟨i, li, st⟩ := sh 𝔮 (fun i => (F (i * n + 1)).map π) q (fun i k l => Submodule.map_mono fun a e => mF.2 ((pow_dvd_pow _ (by gcongr)).trans (mF.1 e))) (by
    rintro i _ ⟨a, e, rfl⟩ P p k
    exact ht P p (small a ((dvd_pow_self _ (by simp)).trans (mF.1 e)) P p k))
  replace li : i * n + n < m := by nlinarith
  simp only [add_mul, one_mul] at st
  generalize i * n = i at li st
  let L (k : ℕ) (z : R) : Prop := ∃ s ∉ 𝔮, ∃ a u, χ a = x w ^ k * (x s * z + x w * u)
  have down (z) : ∀ k ≤ n, L (i + k) z → L i z := fun k => by
    induction k with
    | zero => exact fun _ => id
    | succ k ih =>
      rintro l ⟨s, ns, a, u, e⟩
      obtain ⟨t, nt, a', ma, ea⟩ := st (π a) ⟨a, mF.2 ((pow_dvd_pow _ (by omega)).trans ⟨_, e⟩), rfl⟩
      obtain ⟨v, ev⟩ : x w ^ (i + k + 2) ∣ χ a' := (pow_dvd_pow _ (by omega)).trans (mF.1 ma)
      obtain ⟨a'', e''⟩ := ker (t • a - a') (by simp [ea])
      rw [map_sub, map_smulₛₗ, smul_eq_mul, e, ev] at e''
      obtain ⟨o, eo⟩ := h.cancel (i + k + 1) (by omega) (χ a'' - x w ^ (i + k) * (x t * x s * z)) ⟨x t * u - v, by linear_combination -e''⟩
      exact ih (by omega) ⟨t * s, q.mul_notMem nt ns, a'', o, by rw [map_mul]; linear_combination eo⟩
  have all (t : ℕ) : L i (y ^ t) := by
    induction t with
    | zero => obtain ⟨a, e⟩ := one; exact ⟨1, 𝔮.one_notMem, w ^ i • a, 0, by simp [e]⟩
    | succ t ih =>
      obtain ⟨s, ns, a, u, e⟩ := ih
      obtain ⟨a', e'⟩ := mul a a₀
      exact down _ n le_rfl ⟨s, ns, a', u * y, by rw [e', e, e₀]; ring⟩
  obtain ⟨d, nd, hd⟩ := h.denom χ (x w ^ i) (IsNoetherian.noetherian (F i)) fun _ => mF.1
  refine ⟨d, nd, fun t => ?_⟩
  obtain ⟨s, ns, a, u, e⟩ := all t
  obtain ⟨r, er⟩ := hd a (mF.2 ⟨_, e⟩)
  refine ⟨s, ns, r, h.mem.1 (h.lead i (by omega) ⟨-(x c ^ t * x d * u), ?_⟩)⟩
  simp only [map_sub, map_mul, map_pow, ← ey]
  rw [e] at er
  linear_combination x c ^ t * er

theorem Jets.scalar {k : ℕ} {a} (dv : x w ^ k ∣ χ a) (d : ℕ) (lt : ℓ * (k + d) < m) : ∃ t, x w ^ (k + d) ∣ χ a - x w ^ k * x t := by
  induction d with
  | zero => exact ⟨0, by simpa⟩
  | succ d ih =>
    have l : ℓ * (k + d) < m := lt_of_le_of_lt (by gcongr; omega) lt
    obtain ⟨⟨t, y, e⟩, o, eo⟩ := And.intro (ih l) one
    obtain ⟨s, u, eu⟩ := h.step no sh χ π one mul ker small l (a₀ := a - (w ^ k * t) • o) (y := y) (by simpa [eo] using e)
    exact ⟨t + w ^ d * s, u, by simp only [map_add, map_mul, map_pow]; linear_combination e + x w ^ (k + d) * eu⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
