import Mathlib

noncomputable section
open MvPolynomial Finset

namespace ArtinSoluble.X.Mom

abbrev Pol := MvPolynomial ℤ ℂ

inductive Mon : ℕ → Pol → Prop
  | one : Mon 0 1
  | mul {w M} (j : ℤ) : j ≠ 0 → Mon w M → Mon (j.natAbs + w) (X j * M)

theorem Mon.finite (n : ℕ) : {M | ∃ w < n, Mon w M}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (((Set.finite_Icc (-n : ℤ) n).image2 (fun j M => (X j * M : Pol)) ih).insert 1).subset ?_
    rintro M ⟨w, lt, h⟩
    cases h with
    | one => exact .inl rfl
    | mul j j0 h => exact .inr ⟨j, ⟨by omega, by omega⟩, _, ⟨_, by omega, h⟩, rfl⟩

variable (s : ℕ)

def κ (m j : ℤ) : ℕ := (if m = j then 1 else 0) + if m = -j then s else 0

def δ (m : ℤ) : Derivation ℂ Pol Pol := mkDerivation ℂ fun j => (κ s m j : Pol)

def virasoroOrVirtualTraces (k : ℤ) : Derivation ℂ Pol Pol := mkDerivation ℂ fun j => ((j : Pol) * (X (k + j) - (s : Pol) * X (k - j)) : Pol)

@[simp] theorem δ_X (m j) : δ s m (X j) = κ s m j := mkDerivation_X ..

@[simp] theorem vir_X_eq_mul_sub (k j) : virasoroOrVirtualTraces s k (X j) = (j : Pol) * (X (k + j) - (s : Pol) * X (k - j)) := mkDerivation_X ..

theorem δ_mul (m j M) : δ s m (X j * M) = κ s m j • M + X j * δ s m M := by simp [add_comm, mul_comm]

theorem δ_comm (a b P) : δ s a (δ s b P) = δ s b (δ s a P) := by
  have : ⁅δ s a, δ s b⁆ = 0 := derivation_ext fun j => by simp [Derivation.commutator_apply]
  simpa [Derivation.commutator_apply, sub_eq_zero] using congr($this P)

def cj : Pol →+* Pol := eval₂Hom (C.comp (starRingEnd ℂ)) fun j => X (-j)

@[simp] theorem conj_X_eq_X_neg (j) : cj (X j) = X (-j) := eval₂_X ..

@[simp] theorem conj_C_eq_C_conj (c) : cj (C c) = C (starRingEnd ℂ c) := eval₂_C ..

theorem delta_neg_conj (m P) : δ s (-m) (cj P) = cj (δ s m P) := by
  have e (j) : κ s (-m) (-j) = κ s m j := by simp only [κ, neg_inj]
  induction P using MvPolynomial.induction_on <;> simp [*]

def Δ (E : Pol →ₗ[ℂ] ℂ) (k : ℤ) : Pol →ₗ[ℂ] ℂ := E ∘ₗ (LinearMap.mulLeft ℂ (X k) - (k.natAbs : ℂ) • (δ s (-k)).toLinearMap)

theorem Δ_apply (E k P) : Δ s E k P = E (X k * P) - k.natAbs * E (δ s (-k) P) := by simp [Δ]

def Stein (n : ℕ) (E : Pol →ₗ[ℂ] ℂ) : Prop := ∀ {k : ℤ} {w M}, k ≠ 0 → Mon w M → k.natAbs + w ≤ n → Δ s E k M = 0

def split (k : ℕ) : Pol := ∑ l ∈ range k, (X (l : ℤ) * X (k - l : ℤ) - C (l * κ s (-l) (k - l) : ℂ))

structure Loop (n : ℕ) (E : Pol →ₗ[ℂ] ℂ) : Prop where
  zero : ∀ P, E (X 0 * P) = (2 * n + 1 : ℕ) * E P
  conj : ∀ P, E (cj P) = starRingEnd ℂ (E P)
  loop : ∀ {k w : ℕ} {M}, k ≠ 0 → Mon w M → k + w ≤ n → E (split s k * M + virasoroOrVirtualTraces s k M) = 0

variable {s} {w n : ℕ} {M : Pol} {E : Pol →ₗ[ℂ] ℂ}

theorem Mon.conj (h : Mon w M) : Mon w (cj M) := by
  induction h with
  | one => simpa using .one
  | mul j j0 _ ih => simpa using ih.mul (-j) (by omega)

theorem Mon.vir_eq_sum (h : Mon w M) (k : ℤ) {I : Finset ℤ} (hI : ∀ m : ℤ, m.natAbs ≤ w → m ∈ I) :
    virasoroOrVirtualTraces s k M = ∑ m ∈ I, m • (X (k + m) * δ s m M) := by
  induction h with
  | one => simp
  | mul j _ _ ih =>
    simp only [δ_mul, mul_add, smul_add, sum_add_distrib, mul_left_comm _ (X j), ← mul_smul_comm _ (X j), ← mul_sum,
      ← ih fun m _ => hI m (by omega)]
    simp [κ, add_mul, mul_add, sum_add_distrib, hI j (by omega), hI (-j) (by omega), sub_eq_add_neg]; ring

theorem Mon.bound (h : Mon w M) (hs : s ≤ 1) (I : Finset ℤ) {B : ℝ} (L : ℤ → Pol →ₗ[ℂ] ℂ)
    (hL : ∀ m ∈ I, ∀ v P, Mon v P → m.natAbs + v ≤ w → ‖L m P‖ ≤ B) (B0 : 0 ≤ B) : ‖∑ m ∈ I, m * L m (δ s m M)‖ ≤ 2 * w * B := by
  induction h generalizing L with
  | one => simp
  | @mul w M j j0 h ih =>
    have one (i : ℤ) {t : ℕ} (t1 : t ≤ 1) (e : i.natAbs = j.natAbs) : ‖∑ m ∈ I, m * L m ((if m = i then t else 0) • M)‖ ≤ j.natAbs * B := by
      by_cases m : i ∈ I
      · rw [sum_eq_single_of_mem i m (by simp +contextual), if_pos rfl, map_nsmul, ← e]
        grw [norm_mul, norm_nsmul_le, hL i m w M h (by omega), t1]; simp
      · rw [sum_eq_zero fun a ha => by simp [ne_of_mem_of_not_mem ha m], norm_zero]; positivity
    simp only [δ_mul, κ, add_smul, map_add, mul_add, sum_add_distrib]
    exact (norm_add_le_of_le (norm_add_le_of_le (one j le_rfl rfl) (one (-j) hs (by simp)))
      (ih (fun m => L m ∘ₗ .mulLeft ℂ (X j)) fun m hm v P k le => hL m hm _ _ (k.mul j j0) (by omega))).trans_eq (by push_cast; ring)

theorem Loop.eq (H : Loop s n E) (h : Mon w M) {k : ℕ} (k0 : k ≠ 0) (le : k + w ≤ n) :
    (2 * n + 1 : ℕ) * Δ s E k M = -(∑ l ∈ Ico 1 k, Δ s E l (X (k - l : ℤ) * M) +
      ∑ m ∈ Icc (-n - k : ℤ) n \ Icc (-k : ℤ) 0, m * Δ s E (k + m) (δ s m M)) := by
  have a := H.loop k0 h le
  have mid (f : ℤ → Pol) : ∑ m ∈ Icc (-k : ℤ) 0, f m = ∑ l ∈ range (k + 1), f (-l) :=
    (sum_nbij' (fun l : ℕ => (-l : ℤ)) Int.natAbs (by grind) (by grind) (by simp) (by grind) (by simp)).symm
  rw [h.vir_eq_sum k (I := Icc (-n - k : ℤ) n) (by grind), ← sum_sdiff (s₁ := Icc (-k : ℤ) 0) (by grind), mid, sum_range_succ] at a
  have b : ∑ m ∈ Icc (-n - k : ℤ) n \ Icc (-k : ℤ) 0, m * ((k + m).natAbs * E (δ s (-(k + m)) (δ s m M))) = 0 := by
    refine sum_involution (fun m _ => -(k + m)) (fun m hm => ?_) (fun m hm _ => by clear a; grind) (by clear a; grind) (by simp)
    rw [show k + -(k + m) = -m by ring, neg_neg, δ_comm s m, ← mul_assoc, ← mul_assoc, ← add_mul]
    refine mul_eq_zero_of_left ?_ _
    simp only [mem_sdiff, mem_Icc] at hm
    rw [← Int.cast_natCast (Int.natAbs _), ← Int.cast_natCast (-m).natAbs]
    rcases show ((k + m).natAbs = k + m ∧ (-m).natAbs = m) ∨ (k + m).natAbs = -(k + m) ∧ (-m).natAbs = -m by omega with e | e <;>
      (rw [e.1, e.2]; push_cast; ring)
  have c : ∑ l ∈ range k, Δ s E l (X (k - l : ℤ) * M) = E (split s k * M) + ∑ l ∈ range k, (-l : ℤ) * E (X (k + -l : ℤ) * δ s (-l) M) := by
    rw [split, sum_mul, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [Δ_apply, δ_mul, map_add, map_nsmul, sub_mul, C_mul', mul_assoc]
    simp [sub_eq_add_neg]; ring
  rw [sum_range_eq_add_Ico _ (by omega), Δ_apply] at c
  simp only [map_add, map_sum, map_zsmul] at a
  simp only [zsmul_eq_mul, add_neg_cancel, Nat.cast_zero, H.zero, sub_zero, Int.natAbs_zero, Int.cast_neg, Int.cast_natCast] at a c
  simp only [Δ_apply s E k, fun m => Δ_apply s E (k + m), mul_sub, sum_sub_distrib, Int.natAbs_natCast]
  linear_combination a + c - b

theorem Loop.stein (H : Loop s n E) (hs : s ≤ 1) : Stein s n E := by
  intro k₀ w₀ M₀ a₀ b₀ c₀
  obtain ⟨B, max, k, w, M, k0, h, le, e⟩ : ∃ B, (∀ {k : ℤ} {w M}, k ≠ 0 → Mon w M → k.natAbs + w ≤ n → ‖Δ s E k M‖ ≤ B) ∧
      ∃ (k w : ℕ) (M : Pol), k ≠ 0 ∧ Mon w M ∧ k + w ≤ n ∧ ‖Δ s E k M‖ = B := by
    obtain ⟨⟨k, M⟩, ⟨w, a, b, c⟩, max⟩ := Set.exists_max_image {x : ℤ × Pol | ∃ w, x.1 ≠ 0 ∧ Mon w x.2 ∧ x.1.natAbs + w ≤ n}
      (fun x => ‖Δ s E x.1 x.2‖) (((Set.finite_Icc (-n : ℤ) n).prod (Mon.finite (n + 1))).subset
        fun x ⟨w, _, h, _⟩ => ⟨⟨by omega, by omega⟩, w, by omega, h⟩) ⟨(k₀, M₀), w₀, a₀, b₀, c₀⟩
    refine ⟨_, fun {k w M} a b c => max (k, M) ⟨w, a, b, c⟩, ?_⟩
    dsimp only at a b c ⊢
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact ⟨k, w, M, by omega, b, c, rfl⟩
    · exact ⟨k, w, _, by omega, b.conj, by omega, by rw [← Complex.norm_conj, Δ_apply, map_sub]; simp [Δ_apply, delta_neg_conj, H.conj,
        show X (k : ℤ) * cj M = cj (X (-k : ℤ) * M) by simp, -map_mul, map_mul (starRingEnd ℂ)]⟩
  have B0 : 0 ≤ B := e ▸ norm_nonneg _
  have := (congrArg norm (H.eq h k0 le)).trans_le ((norm_neg _).trans_le (norm_add_le_of_le
    (norm_sum_le_of_le _ (n := fun _ => B) fun l hl => by rw [mem_Ico] at hl; exact max (by omega) (h.mul _ (by omega)) (by omega))
    (h.bound hs _ (fun m => Δ s E (k + m)) (fun m hm v P a b => by
      simp only [mem_sdiff, mem_Icc] at hm; exact max (by omega) a (by omega)) B0)))
  rw [norm_mul, e, Complex.norm_natCast, sum_const, nsmul_eq_mul, ← add_mul, Nat.card_Ico] at this
  exact norm_le_zero_iff.1 ((max a₀ b₀ c₀).trans (not_lt.1 fun pos => (le_of_mul_le_mul_right this pos).not_gt (by norm_cast; omega)))

open Filter Topology Asymptotics NormedSpace Nat

def IsBigOPowSucc (n : ℕ) (f : ℂ → ℂ) : Prop := f =O[𝓝 0] fun z => z ^ (n + 1)

variable {f g : ℂ → ℂ} {𝔸 : Type} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem IsBigOPowSucc.mul (h : IsBigOPowSucc n f) (c : Continuous g) : IsBigOPowSucc n fun z => g z * f z := (((c.tendsto 0).isBigO_one ℂ).mul h).congr_right fun _ => one_mul _

theorem IsBigOPowSucc.pow (h : n < w) : IsBigOPowSucc n (· ^ w) := (IsBigOPowSucc.mul (isBigO_refl _ _) (continuous_pow (w - (n + 1)))).congr_left fun z => pow_sub_mul_pow z h

theorem IsBigOPowSucc.sum {ι : Type} {F : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ F, IsBigOPowSucc n (f i)) : IsBigOPowSucc n fun z => ∑ i ∈ F, f i z :=
  (IsBigO.sum h).congr_left (by simp)

theorem IsBigOPowSucc.exp (L : 𝔸 →L[ℂ] ℂ) {S : ℂ → 𝔸} (d : Differentiable ℂ S) (z : S 0 = 0) (h : n < w) :
    IsBigOPowSucc n fun z => L (exp (S z)) - ∑ r ∈ range w, L (S z ^ r) / r ! := by
  have o : S =O[𝓝 0] fun z => z := by simpa [z] using (d 0).isBigO_sub
  refine ((L.isBigO_comp _ _).trans ((((exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := 𝔸)).isBigO_sub_partialSum_pow w).comp_tendsto
    (d.continuous.tendsto' 0 0 z)).trans ((o.norm_left.pow w).trans (IsBigOPowSucc.pow h)))).congr_left fun z => ?_
  simp only [Function.comp_apply, FormalMultilinearSeries.partialSum, expSeries_apply_eq]; simp [div_eq_inv_mul]

theorem IsBigOPowSucc.deriv (h : IsBigOPowSucc n f) (a : AnalyticAt ℂ f 0) : ∀ j < n + 1, iteratedDeriv j f 0 = 0 := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero a]
  by_contra! lt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 lt.ne_top
  obtain ⟨g, c, g0, e⟩ := a.analyticOrderAt_eq_natCast.1 hm.symm
  refine g0 (tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0) (c.continuousAt.mono_left nhdsWithin_le_nhds)
    ((h.trans_isLittleO (isLittleO_pow_pow (Nat.cast_lt.1 (hm.trans_lt lt)))).tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [nhdsWithin_le_nhds e, self_mem_nhdsWithin] with z (e : f z = _) (n : z ≠ 0)
  simp [e, n]

theorem Stein.gauss {L : 𝔸 →L[ℂ] ℂ} {q : ℤ → 𝔸} (H : Stein s n (L.1 ∘ₗ (aeval q).toLinearMap)) (L1 : L 1 = 1) {ι : Type} (F : Finset ι)
    {k : ι → ℤ} (k0 : ∀ i, k i ≠ 0) (a : ι → ℂ → ℂ) {c : ι → ℂ} (ha : ∀ i z, a i z = c i * z ^ (k i).natAbs) {Q : ℂ → ℂ}
    (hQ : ∀ z, Q z = ∑ i ∈ F, a i z * (k i).natAbs * ∑ j ∈ F, a j z * κ s (-k i) (k j)) {j : ℕ} (j0 : 0 < j) (le : j ≤ n) :
    iteratedDeriv j (fun z => Complex.exp (-(Q z / 2)) * L (exp (∑ i ∈ F, a i z • q (k i)))) 0 = 0 := by
  generalize hE : L.1 ∘ₗ (aeval q).toLinearMap = E at H
  obtain ⟨S, hS⟩ : ∃ S : ℂ → Pol, ∀ z, S z = ∑ i ∈ F, a i z • X (k i) := ⟨_, fun _ => rfl⟩
  have dQ : Differentiable ℂ Q := by simp only [funext hQ, ha]; fun_prop
  have dS : Differentiable ℂ fun z => ∑ i ∈ F, a i z • q (k i) := by simp only [ha]; fun_prop
  have key (i) (r : ℕ) {w M} (h : Mon w M) : IsBigOPowSucc n fun z => z ^ ((k i).natAbs + w) * Δ s E (k i) (S z ^ r * M) := by
    induction r generalizing w M with
    | zero =>
      obtain le | lt := le_or_gt ((k i).natAbs + w) n
      · simpa [IsBigOPowSucc, H (k0 i) h le] using isBigO_zero _ _
      · simpa [mul_comm] using (IsBigOPowSucc.pow lt).mul (continuous_const (y := Δ s E (k i) M))
    | succ r ih =>
      refine (IsBigOPowSucc.sum (F := F) fun j _ => (ih (h.mul _ (k0 j))).const_mul_left (c j)).congr_left fun z => ?_
      rw [_root_.pow_succ, mul_assoc]; generalize S z ^ r = T
      simp only [hS, sum_mul, mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul]
      exact sum_congr rfl fun j _ => by simp only [ha, smul_eq_mul]; ring
  have step (r : ℕ) : IsBigOPowSucc n fun z => E (S z ^ (r + 1)) - Q z * (r * E (S z ^ (r - 1))) := by
    refine (IsBigOPowSucc.sum (F := F) fun i _ => (key i r .one).const_mul_left (c i)).congr_left fun z => ?_
    have d (m) : δ s m (S z) = C (∑ j ∈ F, a j z * κ s m (k j)) := by simp [hS, smul_eq_C_mul]
    simp only [mul_one, Δ_apply, Derivation.leibniz_pow, d, smul_eq_mul, mul_comm (S z ^ _) (C _), C_mul', map_nsmul, map_smul, _root_.pow_succ']
    generalize S z ^ r = T, E (S z ^ (r - 1)) = t
    rw [hQ, hS, sum_mul, sum_mul, map_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp [ha i]; ring
  have odd (r : ℕ) : IsBigOPowSucc n fun z => E (S z ^ (2 * r + 1)) := by
    induction r with
    | zero => simpa using step 0
    | succ r ih => exact ((step (2 * r + 2)).add (IsBigOPowSucc.mul (ih.const_mul_left ((2 * r + 2 : ℕ) : ℂ)) dQ.continuous)).congr_left fun z => by simp [mul_add]
  have even (r : ℕ) : IsBigOPowSucc n fun z => E (S z ^ (2 * r)) / (2 * r)! - (Q z / 2) ^ r / r ! := by
    induction r with
    | zero => simpa [IsBigOPowSucc, ← hE, L1] using isBigO_zero _ _
    | succ r ih =>
      refine (((step (2 * r + 1)).const_mul_left ((2 * r + 2)! : ℂ)⁻¹).add (ih.mul (dQ.continuous.div_const (2 * (r + 1))))).congr_left fun z => ?_
      have a : (2 * r + 1 : ℂ) ≠ 0 := by norm_cast
      have b := Nat.cast_add_one_ne_zero (R := ℂ) r
      simp only [Nat.mul_succ, Nat.factorial_succ, Nat.add_sub_cancel, _root_.pow_succ (Q z / 2)]; push_cast
      rw [show (2 * r + 1 + 1 : ℂ) = 2 * (r + 1) by ring]; field_simp; ring
  have all (m : ℕ) : IsBigOPowSucc n fun z => ∑ r ∈ range (2 * m), E (S z ^ r) / (r)! - ∑ r ∈ range m, (Q z / 2) ^ r / r ! := by
    induction m with
    | zero => simpa [IsBigOPowSucc] using isBigO_zero _ _
    | succ m ih =>
      refine ((ih.add (even m)).add ((odd m).const_mul_left ((2 * m + 1)! : ℂ)⁻¹)).congr_left fun z => ?_
      simp only [Nat.mul_succ, sum_range_succ]; ring
  have de : Differentiable ℂ fun z => Complex.exp (-(Q z / 2)) := by fun_prop
  have := IsBigOPowSucc.mul (((IsBigOPowSucc.exp L dS (by simp [ha, k0]) (show n < 2 * (n + 1) by omega)).add (all (n + 1))).sub
    (IsBigOPowSucc.exp (.id ℂ ℂ) (dQ.div_const 2) (by simp [hQ, ha, k0]) n.lt_add_one)) de.continuous
  rw [← iteratedDeriv_const_add j0 (-1)]
  refine IsBigOPowSucc.deriv (this.congr_left fun z => ?_) (analyticAt_const.fun_add ((de.analyticAt 0).fun_mul
    ((L.analyticAt _).comp ((exp_analytic _).comp (dS.analyticAt 0))))) j (by omega)
  simp [← hE, hS, ← Complex.exp_eq_exp_ℂ, mul_sub, ← Complex.exp_add, neg_add_eq_sub]

end ArtinSoluble.X.Mom
