import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.QuadraticRecurrence
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.TorsionValueSize

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem hasDerivAt_ray_sum_partialDeriv {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F) (v : Fin g → ℂ) (s : ℂ) :
    HasDerivAt (fun s : ℂ => F (s • v)) (∑ k, v k * pd k F (s • v)) s := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v s := by
    simpa using (hasDerivAt_id s).smul_const v
  have h2 := (hF (s • v)).hasFDerivAt.comp_hasDerivAt s h1
  have h3 : fderiv ℂ F (s • v) v = ∑ k, v k * pd k F (s • v) := by
    have : v = ∑ k, v k • (Pi.single k 1 : Fin g → ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    generalize s • v = p
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, pd, smul_eq_mul]
  rw [← h3]; exact h2

theorem analyticOnNhd_thetaSystem (T : ThetaSystem₂ X g ι) (i x) : AnalyticOnNhd ℂ (T.Y i x) Set.univ := fun b _ =>
  (T.an i (x, b) trivial).comp (f := fun b => (x, b)) (analyticAt_const.prod analyticAt_id)

theorem analyticOnNhd_partialDeriv {F : (Fin g → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) (k) :
    AnalyticOnNhd ℂ (pd k F) Set.univ := fun b _ =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1 : Fin g → ℂ)).analyticAt _).comp
    (hF.fderiv b trivial)

theorem differentiable_of_analyticOnNhd_univ {F : (Fin g → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) : Differentiable ℂ F :=
  fun b => (hF b trivial).differentiableAt

theorem analyticAt_ray_zero {F : (Fin g → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ) (v : Fin g → ℂ) :
    AnalyticAt ℂ (fun s : ℂ => F (s • v)) 0 :=
  Differentiable.analyticAt (fun s => (hasDerivAt_ray_sum_partialDeriv (differentiable_of_analyticOnNhd_univ hF) v s).differentiableAt) 0

noncomputable def bjetC (T : ThetaSystem₂ X g ι) (v : Fin g → ℂ) :
    Option (Option ι) → Option (Option ι) → Option (Option ι) → ℂ
  | some (some i), some (some p), some (some q) => ∑ k, v k * T.W k i T.o p q
  | some none, some (some p), some (some q) => ∑ k, ∑ l, v k * v l * T.H k l p q
  | none, some none, none => 1
  | _, _, _ => 0

noncomputable def bjetW (T : ThetaSystem₂ X g ι) (v : Fin g → ℂ) (x : Fin n → ℂ) :
    Option (Option ι) → ℂ → ℂ
  | some (some i) => fun s => T.Y i x (s • v) / T.Y T.o x (s • v)
  | some none => fun s => (∑ l, v l * pd l (T.Y T.o x) (s • v)) / T.Y T.o x (s • v)
  | none => fun s => (T.Y T.o x 0)⁻¹ * T.Y T.o x (s • v)

theorem quadraticRecurrence_thetaSystem_iteratedDeriv (T : ThetaSystem₂ X g ι) (v : Fin g → ℂ) (x : Fin n → ℂ) (h0 : T.Y T.o x 0 ≠ 0) :
    IsRec (bjetC T v) fun i j => iteratedDeriv j (bjetW T v x i) 0 := by
  have hl := fun i => analyticAt_ray_zero (analyticOnNhd_thetaSystem T i x) v
  have h0' : T.Y T.o x ((0 : ℂ) • v) ≠ 0 := by simpa using h0
  have hd := fun i s => hasDerivAt_ray_sum_partialDeriv (differentiable_of_analyticOnNhd_univ (analyticOnNhd_thetaSystem T i x)) v s
  have hdd := fun l s => hasDerivAt_ray_sum_partialDeriv (differentiable_of_analyticOnNhd_univ (analyticOnNhd_partialDeriv (analyticOnNhd_thetaSystem T T.o x) l)) v s
  apply quadraticRecurrence_iteratedDeriv_of_ode
  · rintro (_ | _ | i)
    · exact analyticAt_const.mul (hl _)
    · refine AnalyticAt.div (Finset.analyticAt_fun_sum _ fun l _ => ?_) (hl _) h0'
      exact analyticAt_const.mul (analyticAt_ray_zero (analyticOnNhd_partialDeriv (analyticOnNhd_thetaSystem T T.o x) l) v)
    · exact (hl i).div (hl _) h0'
  · have ev : ∀ᶠ s in nhds (0 : ℂ), T.Y T.o x (s • v) ≠ 0 :=
      (hl T.o).continuousAt.eventually_ne h0'
    intro i
    filter_upwards [ev] with s hs
    rcases i with _ | _ | i
    · rw [show deriv (bjetW T v x none) s = _ from ((hd T.o s).const_mul _).deriv]
      simp only [Fintype.sum_option, bjetC, bjetW, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add, one_mul]
      field_simp
    · rw [show deriv (bjetW T v x (some none)) s = _ from
        ((HasDerivAt.fun_sum fun l _ => (hdd l s).const_mul (v l)).div (hd T.o s) hs).deriv]
      simp only [Fintype.sum_option, bjetC, bjetW, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add]
      have : ∑ p, ∑ q, (∑ k, ∑ l, v k * v l * T.H k l p q) * (T.Y p x (s • v) / T.Y T.o x (s • v) *
          (T.Y q x (s • v) / T.Y T.o x (s • v))) = (∑ k, ∑ l, v k * v l * ∑ p, ∑ q,
            (T.H k l p q : ℂ) * (T.Y p x (s • v) * T.Y q x (s • v))) / T.Y T.o x (s • v) ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
        simp only [← Fintype.sum_prod_type']
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => ?_
        field_simp
      rw [this]
      congr 1
      simp only [← T.hs, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · rw [show deriv (bjetW T v x (some (some i))) s = _ from ((hd i s).div (hd T.o s) hs).deriv]
      simp only [Fintype.sum_option, bjetC, bjetW, zero_mul, Finset.sum_const_zero, add_zero,
        zero_add]
      have : ∑ p, ∑ q, (∑ k, v k * T.W k i T.o p q) * (T.Y p x (s • v) / T.Y T.o x (s • v) *
          (T.Y q x (s • v) / T.Y T.o x (s • v))) = (∑ k, v k * ∑ p, ∑ q,
            (T.W k i T.o p q : ℂ) * (T.Y p x (s • v) * T.Y q x (s • v))) /
              T.Y T.o x (s • v) ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => ?_
        field_simp
      rw [this]
      congr 1
      simp only [← T.wr, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun k _ => by ring

theorem taylorPolynomial_eq_mul_sum_iteratedDeriv (T : ThetaSystem₂ X g ι) (v : Fin g → ℂ) (x : Fin n → ℂ) (h0 : T.Y T.o x 0 ≠ 0) (D : ℕ) :
    tay (T.Y T.o) v D x = T.Y T.o x 0 *
      ∑ j ∈ Finset.range (D + 1), iteratedDeriv j (bjetW T v x none) 0 / (j.factorial : ℂ) := by
  rw [tay, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bjetW]
  rw [iteratedDeriv_const_mul _ (analyticAt_ray_zero (analyticOnNhd_thetaSystem T T.o x) v).contDiffAt]
  field_simp

theorem ThetaSystem₂.tay_equiv (T : ThetaSystem₂ X g ι) (γ : ℂ ≃ₐ[K] ℂ) {N : ℕ} (hN : N ≠ 0)
    {U : Matrix (Fin n) (Fin n) ℤ} (h : ∀ m i, γ (T.Y i (rq N m) 0) = T.Y i (rq N (U *ᵥ m)) 0)
    {v : Fin g → ℂ} (hv : ∀ k, v k ∈ K) (D : ℕ) (m) (h0 : T.Y T.o (rq N m) 0 ≠ 0) :
    γ (tay (T.Y T.o) v D (rq N m)) = tay (T.Y T.o) v D (rq N (U *ᵥ m)) := by
  have h1 : T.Y T.o (rq N (U *ᵥ m)) 0 ≠ 0 := by rw [← h]; simpa using h0
  have hK : ∀ z : K, γ (z : ℂ) = z := fun z => γ.commutes z
  have hv' : ∀ k, γ (v k) = v k := fun k => hK ⟨v k, hv k⟩
  have key := (quadraticRecurrence_thetaSystem_iteratedDeriv T v _ h0).map (quadraticRecurrence_thetaSystem_iteratedDeriv T v _ h1) (γ : ℂ →+* ℂ) (by
    rintro (_ | _ | i) (_ | _ | p) (_ | _ | q) <;> simp [bjetC, hK, hv']) (by
    rintro (_ | _ | i) <;> simp [bjetW, h, hv', T.law_deriv γ hN h])
  rw [taylorPolynomial_eq_mul_sum_iteratedDeriv T v _ h0, taylorPolynomial_eq_mul_sum_iteratedDeriv T v _ h1, map_mul, map_sum, h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_div₀, map_natCast]
  congr 1
  exact key none j

theorem small_taylorSum_of_quadraticRecurrence {κ : Type} [Fintype κ] {c : κ → κ → κ → ℂ} {T : κ → ℕ → ℂ} (h : IsRec c T)
    {a b : ℂ} {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (ha : IsSmallAlgebraicInteger A a) (hb : IsSmallAlgebraicInteger B b)
    (hc : ∀ i p q, IsSmallAlgebraicInteger A (a * c i p q)) (h0 : ∀ i, IsSmallAlgebraicInteger B (b * T i 0)) (i) (D : ℕ) :
    IsSmallAlgebraicInteger (((D + 1) * ((Fintype.card κ : ℝ) ^ 2 * A) * B) ^ (D + 1))
      (D.factorial * a ^ D * b ^ (D + 1)) ∧
    IsSmallAlgebraicInteger (((D + 1) * ((Fintype.card κ : ℝ) ^ 2 * A) * B) ^ (D + 1))
      (D.factorial * a ^ D * b ^ (D + 1) *
        ∑ j ∈ Finset.range (D + 1), T i j / (j.factorial : ℂ)) := by
  have hk : (1 : ℝ) ≤ Fintype.card κ := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hsm := h.sm hA hB hc h0 i
  have hAA : A ≤ (Fintype.card κ : ℝ) ^ 2 * A := le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ hk)
  generalize (Fintype.card κ : ℝ) ^ 2 * A = A' at *
  have ha' := ha.mono hAA
  have hA' : 1 ≤ A' := hA.trans hAA
  have hf : (D.factorial : ℝ) ≤ (D + 1) ^ D := by
    have := (Nat.factorial_le_pow D).trans (Nat.pow_le_pow_left (Nat.le_succ D) D)
    exact_mod_cast this
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have main : (D + 1) * (D.factorial * A' ^ D * B ^ (D + 1)) ≤ ((D + 1) * A' * B) ^ (D + 1) := by
    rw [mul_pow, mul_pow, pow_succ' ((D : ℝ) + 1), mul_assoc, mul_assoc, mul_assoc]
    gcongr
    omega
  constructor
  · refine (((isSmallAlgebraicInteger_natCast _).mul (ha'.pow D)).mul (hb.pow (D + 1))).mono (le_trans ?_ main)
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · rw [Finset.mul_sum]
    refine (IsSmallAlgebraicInteger.sum _ (H := fun _ => D.factorial * A' ^ D * B ^ (D + 1)) fun j hj => ?_).mono
      (by simpa using main)
    have hj' : j ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial hj'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj'
    have hj0 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have := (((isSmallAlgebraicInteger_natCast t).mul (ha'.pow e)).mul (hb.pow e)).mul (hsm j)
    convert this using 1
    · rw [ht]; push_cast; ring
    · rw [ht]; push_cast; field_simp; ring

theorem ThetaSystem₂.tay_size [NumberField K] (T : ThetaSystem₂ X g ι) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N μ D : ℕ) (R : ℝ) (v : Fin g → ℂ) (m : Fin n → ℤ), N ≠ 0 → μ ≠ 0 → (μ : ℝ) ≤ R →
      (∀ k, IsSmallAlgebraicInteger R (μ * v k)) → T.Y T.o (rq N m) 0 ≠ 0 → ∃ z : ℕ, z ≠ 0 ∧
        IsSmallAlgebraicInteger ((C * R * N * (D + 1)) ^ (5 * (D + 1))) (z * T.Y T.o (rq N m) 0 ^ (D + 1)) ∧
        IsSmallAlgebraicInteger ((C * R * N * (D + 1)) ^ (5 * (D + 1)))
          (z * T.Y T.o (rq N m) 0 ^ D * tay (T.Y T.o) v D (rq N m)) := by
  have alg : ∀ z : K, IsAlgebraic ℚ (z : ℂ) := fun z =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).algHom K.val
  obtain ⟨d, H₀, hd, hH₀, hdc⟩ := exists_common_denominator_small_family
    (J := (Fin g × ι × ι × ι) ⊕ (Fin g × Fin g × ι × ι))
    (x := Sum.elim (fun j => (T.W j.1 j.2.1 T.o j.2.2.1 j.2.2.2 : ℂ))
      fun j => (T.H j.1 j.2.1 j.2.2.1 j.2.2.2 : ℂ)) (by rintro (j | j) <;> exact alg _)
  obtain ⟨δ, H, hδ, hH, hs⟩ := T.size
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = g * H₀ + g * g * H₀ + d := ⟨_, rfl⟩
  have p1 : 0 ≤ g * H₀ := by positivity
  have p2 : 0 ≤ g * g * H₀ := by positivity
  have hA1 : 1 ≤ A₀ := by linarith
  have hk : (1 : ℝ) ≤ Fintype.card (Option (Option ι)) := by exact_mod_cast Fintype.card_pos
  have hB1 : 1 ≤ (g + 1) * H := one_le_mul_of_one_le_of_one_le (by linarith) hH
  have hC : 1 ≤ (Fintype.card (Option (Option ι)) : ℝ) ^ 2 * A₀ * ((g + 1) * H) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) hA1) hB1
  refine ⟨_, hC, fun N μ D R v m hN hμ hR hv h0 => ?_⟩
  have hR1 : 1 ≤ R := le_trans (by exact_mod_cast Nat.pos_of_ne_zero hμ) hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have sμ : IsSmallAlgebraicInteger R μ := (isSmallAlgebraicInteger_natCast μ).mono hR
  have ha : IsSmallAlgebraicInteger (A₀ * R ^ 2) (d * μ ^ 2) :=
    ((isSmallAlgebraicInteger_natCast d).mul (sμ.pow 2)).mono (by gcongr; linarith)
  have hbi : ∀ i, IsSmallAlgebraicInteger ((g + 1) * H * (R * N ^ 2)) (δ * μ * N ^ 2 * T.Y i (rq N m) 0) := fun i => by
    have := ((hs N hN m i).1.mul (sμ.mul ((isSmallAlgebraicInteger_natCast N).pow 2))).mono
      (H' := (g + 1) * H * (R * N ^ 2)) (by gcongr; nlinarith)
    convert this using 1; ring
  have hA : 1 ≤ A₀ * R ^ 2 := one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hR1)
  have z0 : IsSmallAlgebraicInteger (A₀ * R ^ 2) 0 := by
    simpa using (isSmallAlgebraicInteger_natCast 0).mono (H' := A₀ * R ^ 2) (by push_cast; linarith)
  have key := small_taylorSum_of_quadraticRecurrence (quadraticRecurrence_thetaSystem_iteratedDeriv T v _ h0) hA
    (one_le_mul_of_one_le_of_one_le hB1 (one_le_mul_of_one_le_of_one_le hR1 (one_le_pow₀ hN1)))
    ha (hbi T.o) ?_ ?_ none D
  · have bd : ((D + 1) * ((Fintype.card (Option (Option ι)) : ℝ) ^ 2 * (A₀ * R ^ 2)) *
        ((g + 1) * H * (R * N ^ 2))) ^ (D + 1) ≤
        ((Fintype.card (Option (Option ι)) : ℝ) ^ 2 * A₀ * ((g + 1) * H) * R * N * (D + 1)) ^
          (5 * (D + 1)) := by
      have e : (D + 1) * ((Fintype.card (Option (Option ι)) : ℝ) ^ 2 * (A₀ * R ^ 2)) *
          ((g + 1) * H * (R * N ^ 2)) =
          ((Fintype.card (Option (Option ι)) : ℝ) ^ 2 * A₀ * ((g + 1) * H)) ^ 1 * R ^ 3 * N ^ 2 *
            (D + 1) ^ 1 := by ring
      rw [e, pow_mul]
      generalize (Fintype.card (Option (Option ι)) : ℝ) ^ 2 * A₀ * ((g + 1) * H) = C at *
      have hD : (1 : ℝ) ≤ D + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [mul_pow, mul_pow, mul_pow]
      gcongr <;> omega
    refine ⟨D.factorial * (d * μ ^ 2) ^ D * (δ * μ * N ^ 2) ^ (D + 1), ?_, ?_, ?_⟩
    · have := D.factorial_ne_zero
      positivity
    · convert key.1.mono bd using 1
      push_cast; ring
    · convert key.2.mono bd using 1
      rw [taylorPolynomial_eq_mul_sum_iteratedDeriv T v _ h0]; push_cast; ring
  · rintro (_ | _ | i) (_ | _ | p) (_ | _ | q) <;> simp only [bjetC, mul_zero, mul_one, z0, ha]
    · have := (IsSmallAlgebraicInteger.sum Finset.univ fun k _ => IsSmallAlgebraicInteger.sum Finset.univ fun l _ =>
        ((hv k).mul (hv l)).mul (hdc (.inr (k, l, p, q)))).mono (H' := A₀ * R ^ 2) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc _ = g * g * H₀ * R ^ 2 := by ring
            _ ≤ _ := by gcongr; linarith)
      convert this using 1
      simp only [Finset.mul_sum, Sum.elim_inr]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · have := (IsSmallAlgebraicInteger.sum Finset.univ fun k _ =>
        ((hv k).mul sμ).mul (hdc (.inl (k, i, p, q)))).mono (H' := A₀ * R ^ 2) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc _ = g * H₀ * R ^ 2 := by ring
            _ ≤ _ := by gcongr; linarith)
      convert this using 1
      simp only [Finset.mul_sum, Sum.elim_inl]
      exact Finset.sum_congr rfl fun k _ => by ring
  · rintro (_ | _ | i) <;> simp only [bjetW, iteratedDeriv_zero, zero_smul]
    · convert hbi T.o using 1; field_simp
    · have := (IsSmallAlgebraicInteger.sum Finset.univ fun k _ =>
        (hv k).mul ((hs N hN m T.o).2 k)).mono (H' := (g + 1) * H * (R * N ^ 2)) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc _ = g * H * (R * N ^ 2) := by ring
            _ ≤ _ := by gcongr; linarith)
      convert this using 1
      rw [mul_assoc, mul_div_cancel₀ _ h0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · convert hbi i using 1; field_simp

end MumfordTateTateForms
