import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Jumps.CommonPoles

namespace FiniteCoverTheory.Isolation
open Real Set Filter
variable {α A : Type*} {v : Nat.Primes → Finset α}

namespace Jumps
variable [CommMonoidWithZero A] [UniqueFactorizationMonoid A] {O : Set Nat.Primes} {den new : α → A} {deg : A → ℝ} {D : A} {N : ℕ}

theorem exists_den_below [Nontrivial A] (h : ∀ p ∈ O, ∀ g ∈ v p, den g ≠ 0) (X : ℝ) : ∃ D ≠ 0, ∀ p ∈ O, log p ≤ X → ∀ g ∈ v p, den g ∣ D := by
  have f : {p ∈ O | log p ≤ X}.Finite := finite X fun _ m => m.2
  exact ⟨∏ p ∈ f.toFinset, ∏ g ∈ v p, den g, Finset.prod_ne_zero_iff.2 fun p m => Finset.prod_ne_zero_iff.2 (h p (f.mem_toFinset.1 m).1),
    fun p o l g m => (Finset.dvd_prod_of_mem den m).trans (Finset.dvd_prod_of_mem (fun p => ∏ g ∈ v p, den g) (f.mem_toFinset.2 ⟨o, l⟩))⟩

def IsNew (D d P : A) : Prop := ∃ e c, IsRelPrime e P ∧ c * e = D ∧ c * P = d

theorem ncard_not_isRelPrime_new_le [Nontrivial A] (h : SecondJumpProperty v O den deg) (d : IsDegree deg) (le : ∀ p ∈ O, ∀ g ∈ v p, den g ≠ 0 ∧ deg (den g) ≤ log p ^ N) :
    ∃ D ≠ 0, ∃ new : α → A, (∀ g, IsNew D (den g) (new g)) ∧
      ∀ X, ∀ P ≠ 0, {p ∈ O | log p ≤ X ∧ ∃ g ∈ v p, ¬IsRelPrime (new g) P}.ncard ≤ 2 * deg P * exp (X / 4) := by
  obtain ⟨X₀, h⟩ := not_common h d le
  obtain ⟨D, D0, hD⟩ := exists_den_below (fun p o g m => (le p o g m).1) X₀
  have (g : α) : ∃ P, IsNew D (den g) P := exists_comm.1 (UniqueFactorizationMonoid.exists_reduced_factors D D0 (den g))
  choose new hn using this
  refine ⟨D, D0, new, hn, fun X P P0 => ?_⟩
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (P0 rfl).elim
  | h₂ a u => simp [u.isRelPrime_right, d.unit a u]
  | h₃ a P n hP ih =>
    obtain ⟨m, D', nd, rfl⟩ := WfDvdMonoid.max_power_factor D0 hP.irreducible
    have := h P m hP (fun p o l g hg e => nd ((mul_dvd_mul_iff_left (left_ne_zero_of_mul D0)).1 (pow_succ P m ▸ e.trans (hD p o l g hg)))) X
    refine le_trans (ncard_le_add (finite X fun _ m => m.2) (finite X fun _ m => m.2.1) ?_) ((add_le_add this (ih n)).trans ?_)
    · rintro p ⟨o, l, g, hg, r⟩
      refine (em (P ∣ new g)).imp (fun b => ⟨⟨o, g, hg, ?_⟩, l⟩)
        fun b => ⟨o, l, g, hg, fun c => r ((hP.irreducible.isRelPrime_iff_not_dvd.2 b).symm.mul_right c)⟩
      obtain ⟨e, c, r, e1, e2⟩ := hn g
      rw [← e2, pow_succ]
      exact mul_dvd_mul (hP.pow_dvd_of_dvd_mul_right m (fun x => hP.irreducible.not_isUnit (r x b)) ⟨_, e1⟩) b
    · rw [d.mul _ _ hP.ne_zero n]; nlinarith [d.prime P hP, exp_pos (X / 4)]

theorem exists_record {β : Type*} {S : Set β} (f : β → ℝ) (b : ∀ x ∈ S, f x ≤ 1) {x} (m : x ∈ S) (p : 0 < f x) :
    ∃ y ∈ S, 0 < f y ∧ ∀ z ∈ S, f z ≤ 2 * f y := by
  have le (z) (m : z ∈ S) : f z ≤ sSup (f '' S) := le_csSup ⟨1, forall_mem_image.2 b⟩ ⟨z, m, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := f '' S) ⟨_, x, m, rfl⟩ (half_lt_self (p.trans_le (le x m)))
  exact ⟨y, hy, by linarith [le x m], fun z m => by linarith [le z m]⟩

theorem IsDegree.half_le (d : IsDegree deg) {a : A} (n : a ≠ 0) (u : ¬IsUnit a) : 1 / 2 ≤ deg a := by
  obtain ⟨p, i, e⟩ := WfDvdMonoid.exists_irreducible_factor u n
  exact (d.prime p i.prime).trans (d.mono n e)

end Jumps
open Jumps

theorem SecondJumpProperty.exists_den [CommMonoidWithZero A] [UniqueFactorizationMonoid A] [Nontrivial A] {O} {den : α → A} {deg : A → ℝ} (h : SecondJumpProperty v O den deg)
    (mul : ∀ a b, a ≠ 0 → b ≠ 0 → deg (a * b) = deg a + deg b) (unit : ∀ a, IsUnit a → deg a = 0) (prime : ∀ a, Prime a → 1 / 2 ≤ deg a)
    (le : ∃ C : ℕ, ∀ p ∈ O, ∀ g ∈ v p, den g ≠ 0 ∧ deg (den g) ≤ log p ^ C) : ∃ D ≠ 0, ∀ p ∈ O, ∀ g ∈ v p, den g ∣ D := by
  have d : IsDegree deg := ⟨mul, unit, prime⟩
  obtain ⟨N, le⟩ := le
  obtain ⟨D, D0, new, hn, few⟩ := ncard_not_isRelPrime_new_le h d le
  have both (g) : new g ∣ den g ∧ den g ∣ D * new g ∧ PartDvd (new g) (D * new g) (den g) := by
    obtain ⟨e, c, r, rfl, e2⟩ := hn g
    rw [← e2, mul_right_comm]
    exact ⟨dvd_mul_left .., dvd_mul_right .., e, r, dvd_rfl⟩
  have le' (p) (o : p ∈ O) (g) (m : g ∈ v p) : new g ≠ 0 ∧ deg (new g) ≤ log p ^ N :=
    have ⟨a, b⟩ := le p o g m
    ⟨ne_zero_of_dvd_ne_zero a (both g).1, (d.mono a (both g).1).trans b⟩
  obtain ⟨C, h⟩ := h
  obtain ⟨M, hM⟩ : ∃ M, M = C + C + N + 2 := ⟨_, rfl⟩
  have M0 : M ≠ 0 := by omega
  obtain ⟨X₁, big⟩ := eventually_atTop.1 <| (h M).and <| (eventually_ge_atTop 2).and <| (pow_lt_exp 2 N (c := 8) (by simp)).and <|
    (tendsto_rpow_atTop (y := (M : ℝ)⁻¹) (by positivity)).eventually_ge_atTop (max 4 (deg D + C ^ N))
  obtain ⟨D₁, D1, below⟩ := exists_den_below (fun p o g m => (le p o g m).1) X₁
  refine ⟨D₁ * D, mul_ne_zero D1 D0, fun p o g m => (le_total (log p) X₁).elim (fun l => (below p o l g m).mul_right _) fun l => ?_⟩
  suffices u : IsUnit (new g) from (u.dvd_mul_right.1 (both g).2.1).mul_left _
  by_contra u
  obtain ⟨⟨p, g⟩, ⟨o, m, l⟩, pos, record⟩ := exists_record (S := {x : Nat.Primes × α | x.1 ∈ O ∧ x.2 ∈ v x.1 ∧ X₁ ≤ log x.1})
    (fun x => deg (new x.2) / log x.1 ^ N) (fun x m => (div_le_one (pow_pos (log_prime_pos _) _)).2 (le' _ m.1 _ m.2.1).2) (x := (p, g)) ⟨o, m, l⟩
    (div_pos (one_half_pos.trans_le (d.half_le (le' p o g m).1 u)) (pow_pos (log_prime_pos _) _))
  dsimp only at o m l pos record
  obtain ⟨P0, dP⟩ := le' p o g m
  have u : ¬IsUnit (new g) := fun u => by simp [unit _ u] at pos
  have half := d.half_le P0 u
  obtain ⟨J, x2, e1, hy⟩ := big _ l
  have yM := rpow_inv_natCast_pow (log_prime_pos p).le M0
  generalize log p ^ (M : ℝ)⁻¹ = y at hy yM
  obtain ⟨y4, hy⟩ := max_le_iff.1 hy
  have yX : y ≤ log p := yM ▸ le_self_pow₀ (by linarith) M0
  have := J D (new g) (2 * y * deg (new g)) 1 D0 P0 u (yM.ge.trans (by gcongr; nlinarith)) (by nlinarith) ?_
    ⟨inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)), le_rfl⟩ ?_ {p} ?_
  · rw [Finset.sum_singleton, ← yM, show 2 * (2 * y * deg (new g)) / (1 * deg (new g)) = 4 * y by field_simp; ring] at this
    grw [y4, mul_pow, ← pow_add, pow_le_pow_iff_right₀ (by linarith)] at this
    omega
  · calc _ ≤ log p * log p * log p ^ N := by gcongr
      _ = log p ^ (N + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  · intro q o i g' m
    have a := record (q, g') ⟨o, m, l.trans i.1⟩
    have b := d.mono (mul_ne_zero D0 (le' q o g' m).1) (both g').2.1
    rw [mul _ _ D0 (le' q o g' m).1] at b
    have c : deg (new g') ≤ 2 * deg (new g) * C ^ N := by
      grw [(div_le_iff₀ (pow_pos (log_prime_pos _) _)).1 a, pow_le_pow_left₀ (log_prime_pos q).le i.2, mul_pow]
      apply le_of_eq; field_simp
    nlinarith [d.nonneg D0]
  simp only [Finset.mem_singleton, forall_eq]
  refine ⟨o, ⟨by linarith, le_rfl⟩, ⟨g, m, partDvd_of_dvd _ (both g).2.1, (both g).2.2⟩,
    le_trans (count_mono _ (fun _ m => m.2.1) ?_) ((few (log p + 1) _ P0).trans ?_)⟩
  · refine fun q ⟨o, l, g', m, n⟩ => ⟨o, l, g', m, fun r => n ⟨_, r, (both g').2.1.trans (mul_dvd_mul_right ?_ _)⟩⟩
    split <;> simp
  · grw [dP, e1.le, ← exp_add, exp_le_exp]; linarith

end FiniteCoverTheory.Isolation
