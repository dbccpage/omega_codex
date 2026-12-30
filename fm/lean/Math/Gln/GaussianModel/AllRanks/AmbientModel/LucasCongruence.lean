import Gln.GaussianModel.AllRanks.AmbientModel.MonomialModel

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {α κ : Type} [Finite κ] {R : (τ → Qbar) → Prop} {Q Q' : Width τ} {L : Lin} {w r r' θ l : ℝ} {S : Finset α}
  {s s' : α → Qbar} {ψ : α → ℝ} {m m' f : τ → Qbar[X]} {c c' ε : Qbar} {p q : ℕ}

theorem Width.len_add_le (Q : Width τ) (h : 0 ≤ r) (h' : 0 ≤ r') (i) : Q.len r i + Q.len r' i ≤ Q.len (r + r') i :=
  Nat.le_floor (by rw [Nat.cast_add, add_mul]; exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)))

section
variable [PolyClosed R]

theorem Powers.npow (h : Powers R c) (n : ℕ) : Powers R (c ^ n) := by simpa only [← C_pow, C_mem_powerRing] using pow_mem h.mem n

variable (R p) in
def Fermat (c : Qbar) : Prop := Powers R c ∧ ∃ a, Powers R a ∧ c ^ p = c + p * a

theorem Fermat.int (h : p.Prime) (n : ℤ) : Fermat R p n := by
  have := Fact.mk h
  obtain ⟨a, e⟩ : (p : ℤ) ∣ n ^ p - n := by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨.int n, a, .int a, mod_cast eq_add_of_sub_eq' e⟩

theorem Fermat.mul : Fermat R p c → Fermat R p c' → Fermat R p (c * c')
  | ⟨h, a, k, e⟩, ⟨h', a', k', e'⟩ => ⟨h.mul h', _, ((h.mul k').add (k.mul h')).add ((Powers.nat p).mul (k.mul k')), by rw [mul_pow, e, e']; ring⟩

theorem Fermat.inv (h : Fermat R p c) (u : Powers R c⁻¹) : Fermat R p c⁻¹ := by
  rcases eq_or_ne c 0 with rfl | n
  · simpa using h
  obtain ⟨-, a, k, e⟩ := h
  refine ⟨u, _, ((k.mul u).mul (u.npow p)).neg, ?_⟩
  rw [inv_pow]; field_simp; linear_combination -e

theorem Fermat.rat (h : p.Prime) {y : ℚ} (u : Powers R (y.den : Qbar)⁻¹) : Fermat R p y := by
  rw [Rat.cast_def]; exact (Fermat.int h _).mul (Fermat.inv (mod_cast Fermat.int (R := R) h y.den) u)

theorem Fermat.iterate (h : Fermat R p c) (n : ℕ) : ∃ a, Powers R a ∧ c ^ p ^ n = c + p * a := by
  obtain ⟨h, a, k, e⟩ := h
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b, k', e'⟩ := ih
    have (j : ℕ) : ∃ d, Powers R d ∧ (c + p * b) ^ j = c ^ j + p * d := by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨d, o, e⟩ := ih
        exact ⟨_, ((h.npow j).mul k').add (o.mul (h.add ((Powers.nat p).mul k'))), by rw [pow_succ, e]; ring⟩
    obtain ⟨d, o, g⟩ := this p
    exact ⟨a + d, k.add o, by rw [pow_succ, pow_mul, e', g, e]; ring⟩

namespace Acts
variable (𝒜 : Acts Q R L)

def Divides (m m' : τ → Qbar[X]) : Prop := ∃ d f, 𝒜.Kills d ∧ IsPoly R f ∧ ∀ᶠ i in τ.𝒰, m i ∣ m' i - C (d i) * f i

theorem divides_pow {a b g : Qbar[X]} {n k j : τ → ℕ} (ha : a ∈ powerRing R) (hb : b ∈ powerRing R) (hg : g ∈ powerRing R) (e : b ^ q = a + C ε * g)
    (sn : Short n) (sk : Short k) (sj : Short j) (l : ∀ᶠ i in τ.𝒰, q * (n i + k i) ≤ j i) (z : 𝒜.Kills fun i => ε ^ k i) :
    𝒜.Divides (fun i => a ^ n i) fun i => b ^ j i := by
  obtain ⟨u, v, -, o, h⟩ := exists_add_pow (b := C ε * g) ha (by simpa [e] using sub_mem (pow_mem hb q) ha) sn sk
  refine ⟨_, _, z, (o.mul (.pow hg sk)).mul (.pow (n := fun i => j i - q * (n i + k i)) hb (sj.mono (.of_forall fun _ => Nat.sub_le ..))), ?_⟩
  filter_upwards [l] with i l
  rw [← pow_mul_pow_sub b l, pow_mul, e, ← h i, C_pow]
  exact ⟨u i * b ^ (j i - q * (n i + k i)), by ring⟩

variable [Q.Linear] [Ranked L]

theorem multiples_prod_le {m m' : α → τ → Qbar[X]} {r r' : α → ℝ} (q : ∀ t ∈ S, IsMonic R Q (m t) (r t)) (q' : ∀ t ∈ S, IsMonic R Q (m' t) (r' t))
    (h : ∀ t ∈ S, 𝒜.Divides (m t) (m' t)) : (𝒜.multiples κ w fun i => ∏ t ∈ S, m' t i) ≤ 𝒜.multiples κ w fun i => ∏ t ∈ S, m t i := by
  suffices ∀ g d, IsMonic R Q g d → (𝒜.multiples κ w fun i => g i * ∏ t ∈ S, m' t i) ≤ 𝒜.multiples κ w fun i => g i * ∏ t ∈ S, m t i by
    simpa using this _ _ .one
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S _ ih =>
    intro g d o
    simp only [forall_mem_cons, prod_cons, ← mul_assoc] at q q' h ⊢
    refine (ih q.2 q'.2 h.2 _ _ (o.mul q'.1)).trans fun x k => ?_
    obtain ⟨d, f, z, p, e⟩ := h.1
    rw [mem_multiples_iff] at k ⊢
    refine ⟨k.1, ?_⟩
    rw [← 𝒜.rem_rem_of_kills z ((o.mul q.1).mul (.prod q.2)) ((o.mul q'.1).mul (.prod q.2)) ((o.poly.mul p).mul (IsMonic.prod q.2).poly), k.2, map_zero]
    exact e.mono fun i ⟨u, e⟩ => ⟨u, by linear_combination (g i * ∏ t ∈ S, m t i) * e⟩

theorem dist_multiples_model_le {m : α → τ → Qbar[X]} (p : ∀ t ∈ S, Powers R (s t)) (z : 0 ≤ θ) (q : ∀ t ∈ S, IsMonic R Q (m t) (max (ψ t) 0))
    (h : ∀ t ∈ S, 𝒜.Divides (m t) (Q.root (s t) (max (ψ t) 0 + θ))) :
    dist (𝒜.multiples Unit w fun i => ∏ t ∈ S, m t i) (𝒜.model w S s ψ) ≤ 2 * θ * #S := by
  have l : 𝒜.model w S s (fun t => max (ψ t) 0 + θ) ≤ _ := 𝒜.multiples_prod_le q (fun t m => .root (p t m) (by positivity)) h
  rw [dist_comm, dist_eq_two_mul_excess, 𝒜.rk_model_eq p, 𝒜.rk_multiples_eq (.prod q), ← 𝒜.model_max]
  grw [← l, 𝒜.exc_model_le_add_sum p]
  simp [z]; linarith

theorem motion (p : ∀ t ∈ S, Powers R (s t)) (p' : ∀ t ∈ S, Powers R (s' t)) (z : 0 ≤ θ) (k : ∀ t ∈ S, 𝒜.Kills fun i => (s t - s' t) ^ Q.len θ i) :
    dist (𝒜.model w S s ψ) (𝒜.model w S s' ψ) ≤ 2 * θ * #S := by
  rw [← 𝒜.model_max]
  exact 𝒜.dist_multiples_model_le p' z (fun t m => .root (p t m) (le_max_right ..)) fun t m =>
    𝒜.divides_pow (q := 1) (sub_mem X_mem_powerRing (p t m).mem) (sub_mem X_mem_powerRing (p' t m).mem) (one_mem _) (by simp)
      (Q.short_len _) (Q.short_len _) (Q.short_len _) (.of_forall fun i => by simpa only [one_mul] using Q.len_add_le (le_max_right ..) z i) (k t m)

theorem Coarser.lucas [Q'.Linear] {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {n : ℕ} (c : 𝒜.Coarser ℬ (p ^ n)) (prime : p.Prime) (z : 0 ≤ θ)
    (k : ℬ.Kills fun i => p ^ Q.len θ i) (h : ∀ t ∈ S, Powers R (s' t) ∧ ∃ a, Powers R a ∧ s' t ^ p ^ n = s t + p * a) :
    dist (𝒜.model w S s ψ) (ℬ.model w S s' ψ) ≤ 2 * θ * #S := by
  have int t (m : t ∈ S) : Powers R (s t) := let ⟨o, a, b, e⟩ := h t m; by simpa [e] using (o.npow (p ^ n)).sub ((Powers.nat p).mul b)
  have q := IsMonic.model (Q := Q) int ψ
  have : 𝒜.model w S s ψ = ℬ.multiples Unit w fun i => expand _ (p ^ n) (Q.equation S s ψ i) := by
    rcases le_total 0 w with o | o
    · exact c.multiples_eq q o
    · rw [model, 𝒜.multiples_eq_bot q (o.trans q.nonneg), ℬ.multiples_eq_bot (c.isMonic q) (o.trans q.nonneg)]
  rw [this, ← Q.equation_max]
  simp only [Width.equation, map_prod]
  refine ℬ.dist_multiples_model_le (fun t m => (h t m).1) z (fun t m => c.isMonic (.root (int t m) (le_max_right ..))) fun t m => ?_
  obtain ⟨o, a, b, e⟩ := h t m
  have x := sub_mem X_mem_powerRing o.mem
  obtain ⟨g, f⟩ := exists_add_pow_prime_pow_eq prime (⟨_, x⟩ : powerRing R) ⟨_, o.mem⟩ n
  simp only [Width.root, map_pow, _root_.map_sub, expand_X, expand_C]
  refine ℬ.divides_pow (q := p ^ n) (sub_mem (pow_mem X_mem_powerRing _) (int t m).mem) x (neg_mem (add_mem b.mem (Subring.mul_mem _ (Subring.mul_mem _ x o.mem) g.2))) ?_
    (Q.short_len _) (Q.short_len _) (Q'.short_len _) (c.width.mono fun i e => ?_) k
  · replace f := congrArg Subtype.val f
    replace e := congrArg C e
    simp at e f ⊢
    linear_combination -f - e
  · grw [Q.len_add_le (le_max_right ..) z]
    refine Nat.le_floor ?_
    rw [e, Nat.cast_mul, Nat.cast_mul, mul_left_comm]
    gcongr; exact Nat.floor_le (by positivity)

end Acts
end

variable [World L] {W : AllFields τ L} {V : L.Div} {p : Nat.Primes}

theorem Powers.of_den (z : 0 ≤ V) (d : V ≤ r • W.splitting.div p) {y : ℚ} (h : ¬(p : ℕ) ∣ y.den) : Powers (W.Integral V) y := by
  refine Powers.of_abs (y := y) (Rat.castHom Qbar) z d ((Real.log_nonpos_iff (Spot.abs_nonneg ..)).1 ?_)
  rw [← Logs.logs_apply, Logs.logs_rat, padicValRat_def, padicValNat.eq_zero_of_not_dvd h]
  simpa using by positivity

theorem Fermat.of_den (z : 0 ≤ V) (d : V ≤ r • W.splitting.div p) {y : ℚ} (h : ¬(p : ℕ) ∣ y.den) : Fermat (W.Integral V) p y :=
  have := fact_infty z d
  .rat p.2 (by simpa using Powers.of_den z d (y := (y.den : ℚ)⁻¹) (by simpa))

theorem Frame.motion_prime [Q.Linear] (F : Frame W Q) (o : PosDiv V) (z : 0 ≤ θ) (d : V ≤ (θ * Q.scale * Real.log p) • W.splitting.div p)
    (h : ∀ t ∈ S, Powers (W.Integral V) (s' t) ∧ ∃ a, Powers (W.Integral V) a ∧ s t = s' t + (p : ℕ) * a) :
    distAt V (F.model w S s ψ) (F.model w S s' ψ) ≤ 2 * θ * #S := by
  have := fact_infty o.nonneg d
  have int t (m : t ∈ S) : Powers (W.Integral V) (s t) := let ⟨o, a, b, e⟩ := h t m; e ▸ o.add ((Powers.nat p).mul b)
  rw [distAt_eq o, F.red_model int, F.red_model fun t m => (h t m).1]
  refine (F.mod V).motion int (fun t m => (h t m).1) z fun t m => ?_
  obtain ⟨-, a, b, e⟩ := h t m
  simpa only [e, add_sub_cancel_left] using F.kills_prime p o z d b

theorem Frame.lucas [Q.Linear] [Q'.Linear] {F : Frame W Q} {F' : Frame W Q'} {n : ℕ} (c : F.Coarser F'.toActs (p ^ n)) (o : PosDiv V) (z : 0 ≤ θ)
    (d : V ≤ (θ * Q.scale * Real.log p) • W.splitting.div p)
    (h : ∀ t ∈ S, Powers (W.Integral V) (s' t) ∧ ∃ a, Powers (W.Integral V) a ∧ s' t ^ (p : ℕ) ^ n = s t + (p : ℕ) * a) :
    distAt V (F.model w S s ψ) (F'.model w S s' ψ) ≤ 2 * θ * #S := by
  have := fact_infty o.nonneg d
  have int t (m : t ∈ S) : Powers (W.Integral V) (s t) := let ⟨o, a, b, e⟩ := h t m; by simpa [e] using (o.npow (p ^ n)).sub ((Powers.nat p).mul b)
  rw [distAt_eq o, F.red_model int, F'.red_model fun t m => (h t m).1]
  exact (c.mod V).lucas p.2 z (F'.kills o (AllFields.vanishes_prime_pow p (Q.ratio_N (Q.ratio_len z)) o.nonneg d)) h

theorem Levels.lucas (Λ : Levels W) (pos : 0 < l) (n : ℕ) (o : PosDiv V) (z : 0 ≤ θ) (d : V ≤ (θ * l * Real.log p) • W.splitting.div p)
    (h : ∀ t ∈ S, Fermat (W.Integral V) p (s t)) :
    distAt V ((Λ.frame l).model w S s ψ) ((Λ.frame ((p : ℕ) ^ n * l)).model w S s ψ) ≤ 2 * θ * #S := by
  have := fact_infty o.nonneg d
  rw [← Nat.cast_pow]
  exact Frame.lucas (Λ.coarser pos (pow_pos p.2.pos n)) o z (by rwa [Λ.scale_width pos]) fun t m => ⟨(h t m).1, (h t m).iterate n⟩

end RankTwoForms.Planes
