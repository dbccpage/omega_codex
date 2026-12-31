import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.RandomSamples
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.ScaleSequence

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes} (A : Arithmetic X)

theorem Index.Tame.withUnit {U one top} {f : I → ℝ} (h : I.Tame f) (le : ∀ᶠ i in I.𝒰, I.U i ≤ U i) : (I.withUnit U one top).Tame f :=
  fun c pos => ((h c pos).and le).mono fun i k => k.1.trans (Real.rpow_le_rpow (I.U_pos i).le k.2 pos.le)

theorem Index.Tame.log_le {f : I → ℝ} (h : I.Tame f) (pos : ∀ i, 0 < f i) : ∀ᶠ i in I.𝒰, Real.log (f i) ≤ 4⁻¹ * Real.log (I.U i) :=
  (h 4⁻¹ (by simp)).mono fun i k => (Real.log_le_log (pos i) ((le_abs_self _).trans k)).trans_eq (Real.log_rpow (I.U_pos i) _)

theorem Index.IsTameRepresentative.out_nat {L : I → ℕ} {a} (h : I.IsTameRepresentative (L ·) a) : ∀ᶠ i in I.𝒰, a.out i = L i := by
  rw [← h.eq]
  exact ((N.mk L h.tame).out_val.and (N.out_mk h.tame)).mono fun _ k => k.1.trans (congrArg _ k.2)

private theorem of_mem_window {L : ℝ} {p : ℕ} (h : p ∈ window L) : p.Prime ∧ L ≤ p ∧ Real.log p ≤ L + 1 := by
  obtain ⟨k, prime⟩ := Finset.mem_filter.1 h
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), ← Real.exp_add,
    ← Real.log_le_iff_le_exp (Nat.cast_pos.2 prime.pos)] at k
  exact ⟨prime, by linarith [Real.add_one_le_exp L], by linarith⟩

namespace Arithmetic
variable {k k' θ J L x : I → ℕ} {one top} {L₀ θ₀ : I.K} {L₁ : (I.withUnit (k' ·) one top).K}

theorem climb_sampled {q v u : I → ℝ} {w₀ u₀ τ₀ w₁ u₁ τ₁} (h : (A.theory I).Sampled L₀ x w₀ u₀ τ₀ θ₀) (hk : ∀ i, I.U i = k i)
    (hθ : I.IsTameRepresentative (θ ·) θ₀) (hL₀ : I.IsTameRepresentative (L ·) L₀) (big : L₀.Large) (tame : I.Tame v) (hw₀ : I.IsTameRepresentative (fun i => θ i * v i) w₀) (hu₀ : I.IsTameRepresentative u u₀)
    (hτ₀ : ∃ τ < τ₀, ∀ᶠ i in I.𝒰, θ i / q i ≤ τ.out i) (hL₁ : (I.withUnit (k' ·) one top).IsTameRepresentative (L ·) L₁)
    (hw₁ : (I.withUnit (k' ·) one top).IsTameRepresentative (fun i => (1 - 10 * J i / q i) * v i) w₁)
    (hu₁ : (I.withUnit (k' ·) one top).IsTameRepresentative (fun i => u i - 10 * J i / q i) u₁)
    (hτ₁ : (I.withUnit (k' ·) one top).IsTameRepresentative (fun i => (q i)⁻¹ ^ 50) τ₁)
    (le : ∀ᶠ i in I.𝒰, k' i = 2 ^ J i * (θ i * k i) ∧ 2 * Real.log (k' i) ≤ q i ∧ 100 * J i ≤ q i ∧ L i + 1 ≤ q i ∧ q i ^ 200 ≤ x i ∧
      q i ^ 200 ≤ v i ∧ u i ∈ Set.Icc (3 / 4) 1 ∧ Real.log (q i) ≤ L i) : (A.theory (I.withUnit (k' ·) one top)).Sampled L₁ x w₁ u₁ τ₁ := by
  obtain ⟨bad, card, h⟩ := h
  have o₀ := hL₀.out_nat
  have o₁ : ∀ᶠ i in I.𝒰, L₁.out i = L i := hL₁.out_nat
  refine ⟨bad, by filter_upwards [card, o₀, o₁] with i a b c; rwa [c, ← b], fun D' mem => ?_⟩
  replace mem : ∀ᶠ i in I.𝒰, D'.s.set i ∈ (window (L i)).powersetCard (x i) \ bad i := (mem.and o₁).mono fun i ⟨a, b⟩ => by rwa [← b]
  have sub := mem.mono fun i k => Finset.mem_powersetCard.1 (Finset.mem_sdiff.1 k).1
  let s : PrimeSet I := ⟨D'.s.set, D'.s.nonempty, D'.s.prime, fun p k => (hL₀.add I.is_one).tame.of_le <| sub.mono fun i a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]; exact (of_mem_window (a.1 (k i))).2.2⟩
  have within (p) (k : p ∈ s) : p ∈ PrimeSet.window L₀ := by
    filter_upwards [k, sub, PrimeSet.window_set big, o₀] with i a b c d
    rw [c, d]
    exact b.1 a
  have good (p) (k : p ∈ s) := PrimeSet.has_of_mem big (within p k) X.eventually_good
  specialize h ⟨s, good⟩ ((mem.and o₀).mono fun i ⟨a, b⟩ => by rwa [b])
  have pos := le.mono fun i h => show 0 < θ i ∧ 0 < k i by
    simpa [h.1] using Nat.cast_pos.1 (one_pos.trans_le (one i))
  have θ₁ : 1 ≤ θ₀ := I.is_one.le hθ (pos.mono fun _ k => mod_cast k.1)
  have wide : θ₀ * (L₀ + 1) ≤ w₀ := (hθ.mul (hL₀.add I.is_one)).le hw₀ (le.mono fun i ⟨_, _, _, a, _, b, _⟩ =>
    mul_le_mul_of_nonneg_left (a.trans ((le_self_pow₀ (le_trans (by simp) a) (by simp)).trans b)) (by simp))
  have w₂ : 0 < w₀ := by nlinarith only [wide, θ₁, big.pos]
  have is := ((A.is_H0 s good (k := fun i => θ i * k i) (W := fun i => v i * (θ i * k i : ℕ))
    (hθ.congr (pos.mono fun i h => by simp [hk, h.2.ne'])) (hw₀.congr (pos.mono fun i h => by have := h.2; rw [hk]; push_cast; field_simp)) hu₀ w₂).add
    (hθ.mul (s.is_mean (f := P.log) (r := fun _ k => Real.log k) fun q _ => q.is_log))).sub (hu₀.mul hw₀)
  rw [Pretheory.h1, Theory.degree_dvd _ _ (by positivity) fun p k => le_trans (by gcongr; linarith only [PrimeSet.log_le big (within p k)]) wide,
    Marking.dvd_width, box_zero, Rank.dim_β _ w₂.le, sub_neg_eq_add] at h
  obtain ⟨τ, lt, hτ⟩ := hτ₀
  obtain ⟨c, c₀, ladder⟩ := A.ladder
  refine hτ₁.le (A.is_H1 (fun _ => rfl) hw₁ hu₁ fun p hp => p.is_log.le hw₁ ?_) ?_
  · filter_upwards [le, sub, hp] with i ⟨_, _, a, b, _, c, _⟩ sub hp
    have q₁ : 1 ≤ q i := le_trans (by simp) b
    refine ((of_mem_window (sub.1 hp)).2.2.trans b).trans ?_
    replace c := (pow_le_pow_right₀ q₁ (show 2 ≤ 200 by simp)).trans c
    have : 10 * J i / q i ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [a, q₁])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c (sub_nonneg.2 this))
    field_simp
    rcases (J i).eq_zero_or_pos with e | e
    · simpa [e]
    · linarith only [a, Nat.one_le_cast (α := ℝ).2 e]
  filter_upwards [le, pos, sub, hτ, τ.is_out.eventually_lt is (lt.trans_le h), tame c c₀, s.eventually_forall (R := fun _ => X.Good).2 good,
    (tendsto_atTop_mono' _ (le.mono fun i k => le_trans (by simp) k.2.2.2.1) (hL₀.large_iff.1 big)).eventually ladder]
    with i ⟨e, a, b, c, d, f, g, lg⟩ ⟨θ₀, k₀⟩ ⟨sub, card⟩ hτ lt tame good ladder
  have q₁ : 1 ≤ q i := le_trans (by simp) c
  rw [e] at a ⊢
  refine ladder _ _ _ _ _ (le_trans (by gcongr 2 * Real.log ((?_ : ℕ) : ℝ); exact Nat.le_mul_of_pos_left _ (by simp)) a) b
    (fun p k => have := of_mem_window (sub k); ⟨good p k, lg.trans this.2.1, this.2.2.trans c⟩) (by rwa [card]) f
    (((le_abs_self _).trans tame).trans (by rw [hk]; gcongr; exact Nat.le_mul_of_pos_left _ θ₀)) g
    ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ q₁) (by simp)).trans ?_)
  refine le_of_mul_le_mul_left ((hτ.trans lt.le).trans_eq ?_) (Nat.cast_pos.2 θ₀)
  simp only [H1, hk, s]
  push_cast
  generalize A.H0 _ _ _ _ = H
  field_simp

set_option maxHeartbeats 1000000 in
theorem climb {Λ Λ' : I → ℝ} {ε : ℝ} {Λ₀ τ Λ₁ τ₁} (h : (A.theory I).Primary L₀ Λ₀ (I.real ε) τ θ₀) (hε : ε ∈ Set.Ioc 0 1000⁻¹) (τ₀ : 0 < τ)
    (hk : ∀ i, I.U i = k i) (hθ : I.IsTameRepresentative (θ ·) θ₀) (hL₀ : I.IsTameRepresentative (L ·) L₀) (hΛ₀ : I.IsTameRepresentative Λ Λ₀) (tΛ : I.Tame fun i => Real.exp (-Λ i))
    (hL₁ : (I.withUnit (k' ·) one top).IsTameRepresentative (L ·) L₁) (hΛ₁ : (I.withUnit (k' ·) one top).IsTameRepresentative Λ' Λ₁) (hτ₁ : (I.withUnit (k' ·) one top).IsTameRepresentative (k ·) τ₁)
    (tΛ' : (I.withUnit (k' ·) one top).Tame fun i => Real.exp (Λ i)) (pos : ∀ i, 0 < θ i)
    (le : ∀ᶠ i in I.𝒰, k' i = 2 ^ J i * (θ i * k i) ∧ Real.log (k' i) ≤ L i ∧ J i ≤ L i ∧ Λ i + Real.log (100 / ε * θ i) ≤ Λ' i) :
    (A.theory (I.withUnit (k' ·) one top)).Primary L₁ Λ₁ ((I.withUnit (k' ·) one top).real (70 * ε)) τ₁⁻¹ := by
  obtain ⟨ε₀, ε₁⟩ := hε
  have θ₁ (i) : (1 : ℝ) ≤ θ i := mod_cast pos i
  have unit : ∀ᶠ i in I.𝒰, I.U i ≤ k' i := le.mono fun i h => by
    rw [hk, h.1, ← mul_assoc]; exact mod_cast Nat.le_mul_of_pos_left _ (by simp [pos])
  have up {f} (h : I.Tame f) : (I.withUnit (k' ·) one top).Tame f := h.withUnit unit
  have big := I.large_logU.mono <| I.isTameRepresentative_logU.le hL₀ ((unit.and le).mono fun i h => (Real.log_le_log (I.U_pos i) h.1).trans h.2.2.1)
  obtain ⟨W, h⟩ := eventually_atTop.1 (h.sampled big ⟨by simpa, (real_le.2 (show ε ≤ 10⁻¹ by linarith)).trans_eq (by simp [map_ofNat])⟩ τ₀
    (one_pos.trans_le (I.is_one.le hθ (.of_forall θ₁))))
  obtain ⟨t, t₀, t₁⟩ := exists_between (mul_pos (real_pos.2 ε₀) τ₀)
  obtain ⟨q, tq, hq⟩ : ∃ q, I.Tame q ∧ ∀ i, 10 / ε * (L i + 1) ⊔ Real.exp (-Λ i) ⊔ θ i / t.out i ≤ q i :=
    ⟨_, (((I.tame_const _).mul (hL₀.add I.is_one).tame).max tΛ).max (hθ.div t.is_out t₀.ne').tame, fun _ => le_rfl⟩
  simp only [sup_le_iff, forall_and] at hq
  obtain ⟨⟨q₁, q₂⟩, q₃⟩ := hq
  have q₄ (i) : 100 * (L i + 1) ≤ q i := by grw [← q₁, ε₁]; gcongr; norm_num
  have q₅ (i) : 2 ≤ q i := by linarith only [q₄ i, (L i).cast_nonneg (α := ℝ)]
  have q₀ (i) := two_pos.trans_le (q₅ i)
  obtain ⟨Q, hQ⟩ : ∃ Q : I → ℝ, Q = fun i => (q i ^ 50) ^ 100 := ⟨_, rfl⟩
  obtain ⟨v, tv, hv⟩ : ∃ v, I.Tame v ∧ ∀ i, W.out i ⊔ q i * Q i ≤ v i :=
    ⟨_, W.is_out.tame.max (tq.mul (hQ ▸ (tq.pow _).pow _)), fun _ => le_rfl⟩
  simp only [sup_le_iff, forall_and] at hv
  have Q₁ (i) : q i ^ 200 ≤ Q i := by rw [hQ]; exact (pow_le_pow_right₀ (one_le_two.trans (q₅ i)) (by simp)).trans (pow_mul ..).le
  have Q₂ (i) : 2 ≤ Q i := (q₅ i).trans ((le_self_pow₀ (one_le_two.trans (q₅ i)) (by simp)).trans (Q₁ i))
  have v₁ (i) : 2 * Q i ≤ v i := by nlinarith only [hv.2 i, q₅ i, Q₂ i]
  have v₀ (i) : 0 < v i := by linarith only [v₁ i, Q₂ i]
  have y₁ (i) : Q i ≤ θ i * v i * Real.exp (Λ i) := by
    have := Q₂ i
    have := v₀ i
    grw [← θ₁, ← hv.2, ← q₂, Real.exp_neg]
    field_simp
    rfl
  obtain ⟨x, x₁, x₂⟩ : ∃ x : I → ℕ, (∀ i, θ i * v i * Real.exp (Λ i) ≤ x i) ∧ ∀ i, x i ≤ 2 * (θ i * v i * Real.exp (Λ i)) :=
    ⟨_, fun _ => Nat.le_ceil _, fun i => Nat.ceil_le_two_mul (by linarith only [y₁ i, Q₂ i])⟩
  have x₃ (i) := (y₁ i).trans (x₁ i)
  have x₀ (i) := two_pos.trans_le ((Q₂ i).trans (x₃ i))
  have tx : (I.withUnit (k' ·) one top).Tame (x ·) :=
    ((tame_const (I.withUnit (k' ·) one top) 2).mul ((up (hθ.tame.mul tv)).mul tΛ')).of_le (.of_forall fun i => by simpa using x₂ i)
  have x₄ : ∀ᶠ i in I.𝒰, Real.log (x i) ≤ L i / 4 := ((tx.log_le x₀).and le).mono fun i h => by linarith only [h.1, h.2.2.1]
  have hL₄ := hL₀.div (I.is_ofNat 4) (by simp)
  have hl := (hL₄.tame.of_le (x₄.mono fun i => (abs_of_nonneg (Real.log_natCast_nonneg _)).trans_le)).is
  have hw := hθ.mul tv.is
  have w₀ := one_pos.trans_le (I.is_one.le hw (.of_forall fun i => by nlinarith only [θ₁ i, v₁ i, Q₂ i]))
  specialize h _ (W.is_out.le hw (.of_forall fun i => by nlinarith only [hv.1 i, θ₁ i, v₀ i])) x _ hl
    ((K.log_pos one_lt_two).trans_le (((I.is_ofNat 2).log two_pos).le hl (.of_forall fun i => Real.log_le_log two_pos ((Q₂ i).trans (x₃ i)))))
    (((hw.log w₀).add hΛ₀).le hl (.of_forall fun i => by
      rw [Real.le_log_iff_exp_le (x₀ i), Real.exp_add, Real.exp_log (mul_pos (one_pos.trans_le (θ₁ i)) (v₀ i))]; exact x₁ i)) (hl.le hL₄ x₄)
  have loss : ∀ᶠ i in I.𝒰, 10 * J i / q i ≤ ε := le.mono fun i h => by
    rw [div_le_iff₀ (q₀ i)]
    grw [← q₁, h.2.2.1]
    field_simp
    simp
  have tJ := up <| (I.tame_const ε).of_le (loss.mono fun i => (abs_of_nonneg (by have := q₀ i; positivity)).trans_le)
  have hw₁ := ((tame_const (I.withUnit (k' ·) one top) 1).sub tJ).mul (up tv) |>.is
  have hq₁ := (up (tq.pow 50)).is
  have w₁ : ∀ᶠ i in I.𝒰, v i / 2 ≤ (1 - 10 * J i / q i) * v i := loss.mono fun i h => by nlinarith only [h, ε₁, v₀ i]
  have q₆ (i) : q i ≤ q i ^ 50 := le_self_pow₀ (one_le_two.trans (q₅ i)) (by simp)
  have q₇ := two_pos.trans_le ((is_ofNat (I.withUnit (k' ·) one top) 2).le hq₁ (.of_forall fun i => (q₅ i).trans (q₆ i)))
  have hε₁ := (is_const (I.withUnit (k' ·) one top) (6 * ε)).add tJ.is
  have ε₂ (i) : ε ≤ 6 * ε + 10 * J i / q i := by have := q₀ i; linarith only [ε₀, show 0 ≤ 10 * J i / q i by positivity]
  have ε₃ := (real_pos.2 ε₀).trans_le ((is_const (I.withUnit (k' ·) one top) ε).le hε₁ (.of_forall ε₂))
  replace h := A.climb_sampled (J := J) (q := q) h hk hθ hL₀ big tv hw (I.is_one.sub ((I.is_ofNat 6).mul (I.is_const ε)))
    ⟨t, t₁, (K.out_pos t₀).mono fun i h => (div_le_comm₀ (q₀ i) h).2 (q₃ i)⟩ hL₁ hw₁
    (((is_one (I.withUnit (k' ·) one top)).sub hε₁).congr (.of_forall fun _ => sub_add_eq_sub_sub ..)) ((hq₁.inv q₇.ne').congr (.of_forall fun _ => (inv_pow ..).symm)) (by
      filter_upwards [le, (up tq).log_le q₀] with i ⟨e, a, b, _⟩ c
      have L₀ := (L i).cast_nonneg (α := ℝ)
      exact ⟨e, by linarith only [a, q₄ i, L₀], by linarith only [Nat.cast_le (α := ℝ).2 b, q₄ i], by linarith only [q₄ i, L₀], (Q₁ i).trans (x₃ i),
        (Q₁ i).trans (by linarith only [v₁ i, Q₂ i]), ⟨by linarith only [ε₁], by linarith only [ε₀]⟩, by linarith only [a, c, L₀]⟩)
  have hQ₁ : (I.withUnit (k' ·) one top).IsTameRepresentative Q _ := (hq₁.pow 100).congr (.of_forall fun i => (congrFun hQ i).symm)
  have w₂ := hQ₁.le hw₁ (w₁.mono fun i h => by linarith only [h, v₁ i])
  have y₂ := hQ₁.le tx.is (.of_forall x₃)
  refine (h.primary tx.is ((isTameRepresentative_logU (I.withUnit (k' ·) one top)).le hL₁ (le.mono fun _ h => h.2.1))
    ((hL₁.add (is_one (I.withUnit (k' ·) one top))).le hq₁ (.of_forall fun i => le_trans (by linarith only [q₄ i, q₀ i]) (q₆ i)))
    ⟨(hq₁.inv q₇.ne').le hε₁ (.of_forall fun i => (inv_le_of_inv_le₀ ε₀ (le_trans ?_ ((q₁ i).trans (q₆ i)))).trans (ε₂ i)),
      hε₁.le ((is_ofNat (I.withUnit (k' ·) one top) 100).inv (by simp)) (loss.mono fun _ h => by linarith only [h, ε₁])⟩ le_rfl w₂ y₂).mono ?_
    (((is_ofNat (I.withUnit (k' ·) one top) 10).mul hε₁).le (is_const (I.withUnit (k' ·) one top) _) (loss.mono fun _ h => by linarith only [h])) ?_
  · field_simp
    linarith only [(L i).cast_nonneg (α := ℝ)]
  · refine (((tx.is.log ((pow_pos q₇ _).trans_le y₂)).sub (hw₁.log ((pow_pos q₇ _).trans_le w₂))).add
      (((is_ofNat (I.withUnit (k' ·) one top) 100).div hε₁ ε₃.ne').log (by positivity))).le hΛ₁ ?_
    filter_upwards [le, w₁] with i h k
    have := v₀ i
    have := q₀ i
    have := θ₁ i
    have a := Real.log_le_log (x₀ i) (x₂ i)
    have b := Real.log_le_log (by positivity) k
    have c : Real.log (100 / (6 * ε + 10 * J i / q i)) ≤ Real.log (100 / (2 * 2 * ε)) := by
      gcongr Real.log (100 / ?_); linarith only [ε₀, show 0 ≤ 10 * J i / q i by positivity]
    have d := h.2.2.2
    generalize Real.log (100 / (6 * ε + _)) = r at c ⊢
    generalize Real.log (_ * v i) = r' at b ⊢
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_exp] at a b c d
    linarith only [a, b, c, d]
  · rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) ((hq₁.mul (hq₁.pow 2)).le hτ₁ (((tq.pow 50).mul ((tq.pow 50).pow 2) 1 one_pos).mono fun i h =>
      (le_abs_self _).trans (h.trans_eq (by rw [Real.rpow_one, hk]))))

end Arithmetic
end FiniteCoverTheory.DivisibilityMarkings
