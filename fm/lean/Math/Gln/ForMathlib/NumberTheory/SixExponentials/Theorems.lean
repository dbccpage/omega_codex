import Gln.ForMathlib.NumberTheory.SixExponentials.Arithmetic
import Gln.ForMathlib.NumberTheory.SixExponentials.Schwarz

open NumberField Finset

namespace Science.SixExponentials

private lemma exists_step {P : ℕ → Prop} {N : ℕ} (hN : P N) (h : ∃ M, N ≤ M ∧ ¬ P M) :
    ∃ M, N ≤ M ∧ P M ∧ ¬ P (M + 1) := by
  by_contra hc
  push Not at hc
  obtain ⟨M, hM, hP⟩ := h
  exact hP (Nat.le_induction hN (fun n hn ih => hc n hn ih) M hM)

private lemma norm_sum_nat_mul_le {κ : Type*} [Fintype κ] (y : κ → ℂ) {n : κ → ℕ} {M : ℕ}
    (hn : ∀ j, n j ≤ M) : ‖∑ j, (n j : ℂ) * y j‖ ≤ M * (1 + ∑ j, ‖y j‖) := by
  calc ‖∑ j, (n j : ℂ) * y j‖ ≤ ∑ j, (M : ℝ) * ‖y j‖ := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact hn j
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
        linarith

private lemma sum_nat_mul_injective {κ : Type*} [Fintype κ] {y : κ → ℂ} (hy : LinearIndependent ℚ y)
    (M : ℕ) : Function.Injective fun n : κ → Fin M => ∑ j, ((n j : ℕ) : ℂ) * y j := by
  intro m n h
  funext j
  have := Fintype.linearIndependent_iff.1 hy (fun j => ((m j : ℕ) : ℚ) - (n j : ℕ)) (by
    simp only [sub_smul, sum_sub_distrib, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact sub_eq_zero.2 h) j
  exact Fin.ext (by exact_mod_cast sub_eq_zero.1 this)

private lemma exists_two_pow_le {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nontrivial κ] {x : ι → ℂ} {y : κ → ℂ} (hx : LinearIndependent ℚ x)
    (hy : LinearIndependent ℚ y) (α : ι × κ → K)
    (hα : ∀ s, σ (α s) = Complex.exp (x s.1 * y s.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N L : ℕ, 1 ≤ N → 1 ≤ L → 2 * N ^ Fintype.card κ ≤ L ^ Fintype.card ι →
      ∃ M, N ≤ M ∧ (2 : ℝ) ^ M ^ Fintype.card κ ≤ C ^ (L * M) := by
  classical
  obtain ⟨c, hc, hsiegel⟩ := exists_siegel_const K
  obtain ⟨E, H, hE, hH, hEH, hmono⟩ := exists_monomial_bound α
  set X : ℝ := 1 + ∑ i, ‖x i‖ with hX
  set Y : ℝ := 1 + ∑ j, ‖y j‖ with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 < Y := by positivity
  set d := Fintype.card ι
  set Q : ℝ := 2 ^ d with hQ
  set A : ℝ := c * Q * H with hA
  have hA0 : 0 ≤ A := by positivity
  set D := Module.finrank ℚ K - 1
  refine ⟨H * (Q * A * Real.exp (5 * X * Y)) * (Q * A * H) ^ D, by positivity,
    fun N L hN hL hNL => ?_⟩
  let mon : (κ → ℕ) → (ι → Fin L) → K := fun n l => ∏ s : ι × κ, α s ^ ((l s.1 : ℕ) * n s.2)
  let w : (ι → Fin L) → ℂ := fun l => ∑ i, ((l i : ℕ) : ℂ) * x i
  let p : (κ → ℕ) → ℂ := fun n => ∑ j, (n j : ℂ) * y j
  have hmon : ∀ n l, σ (mon n l) = Complex.exp (w l * p n) := fun n l => by
    simp only [mon, w, p, map_prod, map_pow, hα, ← Complex.exp_nat_mul, ← Complex.exp_sum,
      sum_mul_sum, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hsize : ∀ (T : ℕ) (n : κ → ℕ) (l : ι → Fin L), (∀ j, n j ≤ T) →
      IsIntegral ℤ ((E : K) ^ (L * T) * mon n l) ∧
        house ((E : K) ^ (L * T) * mon n l) ≤ H ^ (L * T) := fun T n l hn =>
    hmono _ _ fun s => Nat.mul_le_mul (l s.1).2.le (hn s.2)
  have hcard : Fintype.card (ι → Fin L) = L ^ d := by simp [d]
  obtain ⟨ξ, hξ, hξint, hξ0, hξh⟩ := hsiegel
    (fun (n : κ → Fin N) (l : ι → Fin L) => (E : K) ^ (L * N) * mon (fun j => n j) l)
    (H ^ (L * N)) (one_le_pow₀ hH) (by simp; positivity) (by simpa using hNL)
    (fun n l => (hsize N _ l fun j => (n j).2.le).1)
    (fun n l => (hsize N _ l fun j => (n j).2.le).2)
  let F : ℂ → ℂ := fun z => ∑ l, σ (ξ l) * Complex.exp (w l * z)
  have hF : ∀ (T : ℕ) (n : κ → ℕ),
      σ (∑ l, ξ l * ((E : K) ^ T * mon n l)) = (E : ℂ) ^ T * F (p n) := fun T n => by
    simp only [F, map_sum, map_mul, map_pow, map_intCast, hmon, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have hEc : ∀ T : ℕ, (E : ℂ) ^ T ≠ 0 := fun T => pow_ne_zero _ (Int.cast_ne_zero.2 hE)
  obtain ⟨M, hNM, hM, hM1⟩ := exists_step
    (P := fun M => ∀ n : κ → ℕ, (∀ j, n j < M) → F (p n) = 0) (N := N)
    (fun n hn => by
      have := hF (L * N) n
      rw [hξ0 fun j => ⟨n j, hn j⟩, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hEc _))
    (by
      by_contra hcon
      push Not at hcon
      have := eq_zero_of_sum_exp_eq_zero hy (sum_nat_mul_injective hx L) (c := fun l => σ (ξ l))
        fun n => hcon (N + ∑ j, n j) (by omega) n fun j => by
          have := single_le_sum (fun j _ => Nat.zero_le (n j)) (mem_univ j)
          omega
      exact hξ (funext fun l => (map_eq_zero σ).1 (congrFun this l)))
  refine ⟨M, hNM, ?_⟩
  push Not at hM1
  obtain ⟨n, hn, hFn⟩ := hM1
  have hn' : ∀ j, n j ≤ M := fun j => Nat.lt_succ_iff.1 (hn j)
  have hM0 : 1 ≤ M := hN.trans hNM
  set u := L * M with hu
  have hLu : L ≤ u := Nat.le_mul_of_pos_right _ hM0
  have hq : (Fintype.card (ι → Fin L) : ℝ) ≤ Q ^ u := by
    rw [hcard, hQ, ← pow_mul, mul_comm d u, pow_mul]
    push_cast
    gcongr
    exact_mod_cast hLu.trans Nat.lt_two_pow_self.le
  have hξA : ∀ l, house (ξ l) ≤ A ^ u := fun l => by
    refine (hξh l).trans ?_
    rw [hA, mul_pow, mul_pow]
    gcongr
    · exact le_self_pow₀ hc (by omega)
    · exact Nat.mul_le_mul_left _ hNM
  set γ := ∑ l, ξ l * ((E : K) ^ u * mon n l) with hγ
  have hσγ : σ γ = (E : ℂ) ^ u * F (p n) := hF u n
  have hlow := one_le_norm_mul_pow (γ := γ) (B := (Q * A * H) ^ u)
    (IsIntegral.sum _ fun l _ => (hξint l).mul (hsize M n l hn').1)
    (fun h0 => mul_ne_zero (hEc u) hFn (by rw [← hσγ, h0, map_zero])) σ (by
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ l, house (ξ l * ((E : K) ^ u * mon n l)) ≤ ∑ _l : ι → Fin L, A ^ u * H ^ u :=
            sum_le_sum fun l _ => (house_mul_le _ _).trans
              (mul_le_mul (hξA l) (hsize M n l hn').2 (house_nonneg _) (by positivity))
        _ ≤ _ := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_pow (Q * A), mul_pow Q, mul_assoc (Q ^ u)]
            gcongr)
  have hr : (0 : ℝ) < M * Y := by positivity
  have hup := norm_le_of_forall_eq_zero (f := F) (by fun_prop)
    (univ.image fun m : κ → Fin M => ∑ j, ((m j : ℕ) : ℂ) * y j) (r := M * Y) (R := 5 * (M * Y))
    (B := (Q * A * Real.exp (5 * X * Y)) ^ u) (by linarith)
    (fun s hs => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hs
      exact ⟨norm_sum_nat_mul_le y fun j => (m j).2.le, hM _ fun j => (m j).2⟩)
    (fun z hz => by
      calc ‖F z‖ ≤ ∑ _l : ι → Fin L, A ^ u * Real.exp (5 * X * Y) ^ u := by
            refine norm_sum_le_of_le _ fun l _ => ?_
            rw [norm_mul]
            refine mul_le_mul ((norm_embedding_le_house _ _).trans (hξA l))
              ((Complex.norm_exp_le_exp_norm _).trans ?_) (norm_nonneg _) (by positivity)
            rw [← Real.exp_nat_mul, Real.exp_le_exp, norm_mul, hz]
            calc ‖w l‖ * (5 * (M * Y)) ≤ L * X * (5 * (M * Y)) := by
                  gcongr
                  exact norm_sum_nat_mul_le x fun i => (l i).2.le
              _ = _ := by rw [hu]; push_cast; ring
        _ ≤ _ := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_pow (Q * A), mul_pow Q, mul_assoc (Q ^ u)]
            gcongr)
    (norm_sum_nat_mul_le y hn')
  rw [card_image_of_injective _ (sum_nat_mul_injective hy M), card_univ, Fintype.card_fun,
    Fintype.card_fin, show 2 * (M * Y) / (5 * (M * Y) - M * Y) = (2 : ℝ)⁻¹ by
      field_simp; norm_num, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hup
  rw [hσγ, norm_mul, norm_pow, Complex.norm_intCast] at hlow
  calc (2 : ℝ) ^ M ^ Fintype.card κ
      ≤ (|(E : ℝ)| ^ u * ‖F (p n)‖ * ((Q * A * H) ^ u) ^ D) * 2 ^ M ^ Fintype.card κ :=
        le_mul_of_one_le_left (by positivity) hlow
    _ = |(E : ℝ)| ^ u * (‖F (p n)‖ * 2 ^ M ^ Fintype.card κ) * ((Q * A * H) ^ u) ^ D := by ring
    _ ≤ H ^ u * (Q * A * Real.exp (5 * X * Y)) ^ u * ((Q * A * H) ^ u) ^ D := by
        gcongr
    _ = _ := by rw [pow_right_comm, ← mul_pow, ← mul_pow]

theorem exists_transcendental_exp_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x : ι → ℂ} {y : κ → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hcard : Fintype.card ι + Fintype.card κ < Fintype.card ι * Fintype.card κ) :
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) := by
  classical
  by_contra hcon
  push Not at hcon
  simp only [Transcendental, not_not] at hcon
  set d := Fintype.card ι with hd
  obtain ⟨l, hl⟩ : ∃ l, Fintype.card κ = l + 2 := by
    rcases h : Fintype.card κ with _ | _ | l
    · simp [h] at hcard
    · simp [h] at hcard
    · exact ⟨l, rfl⟩
  rw [hl] at hcard
  have hd1 : 1 ≤ d := by
    rcases d with _ | d
    · simp at hcard
    · omega
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  let S : Set ℂ := Set.range fun s : ι × κ => Complex.exp (x s.1 * y s.2)
  have : Finite S := (Set.finite_range _).to_subtype
  let K := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨s, rfl⟩
    exact (hcon s.1 s.2).isIntegral)
  have : NumberField K := {}
  obtain ⟨C, hC, h⟩ := exists_two_pow_le (algebraMap K ℂ) hx hy
    (fun s => ⟨_, IntermediateField.subset_adjoin ℚ S ⟨s, rfl⟩⟩) (fun _ => rfl)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  set t := 2 * k + 1 with ht
  have ht0 : 0 < t := by omega
  rw [hl, ← hd] at h
  obtain ⟨M, hM, h2⟩ := h (t ^ d) (2 * t ^ (l + 2)) (Nat.pow_pos ht0)
    (Nat.mul_pos two_pos (Nat.pow_pos ht0)) (by
    rw [mul_pow, pow_right_comm]
    gcongr
    exact Nat.le_self_pow (by omega) 2)
  have hM0 : 0 < M := (Nat.pow_pos ht0).trans_le hM
  have h3 : M ^ (l + 2) ≤ k * (2 * t ^ (l + 2) * M) := by
    rw [← pow_le_pow_iff_right₀ (one_lt_two (α := ℝ)), pow_mul]
    exact h2.trans (pow_le_pow_left₀ hC hk.le _)
  have h4 : t ^ (l + 2) * t ≤ M ^ (l + 1) := by
    calc t ^ (l + 2) * t = t ^ (l + 3) := (pow_succ _ _).symm
      _ ≤ t ^ (d * (l + 1)) := Nat.pow_le_pow_right ht0 (by nlinarith)
      _ ≤ _ := by rw [pow_mul]; gcongr
  have h5 : t ^ (l + 2) * M * t ≤ t ^ (l + 2) * M * (2 * k) := by
    calc t ^ (l + 2) * M * t = t ^ (l + 2) * t * M := by ring
      _ ≤ M ^ (l + 1) * M := by gcongr
      _ = M ^ (l + 2) := (pow_succ _ _).symm
      _ ≤ _ := h3.trans_eq (by ring)
  have := Nat.le_of_mul_le_mul_left h5 (by positivity)
  omega

end Science.SixExponentials
