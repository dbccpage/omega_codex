import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

noncomputable section
namespace MumfordTateTateForms.LG

theorem sum_primitiveRoot_pow_mul_eq_ite₂ {K : Type*} [Field K] {ζ : K} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (e : ℕ) :
    ∑ k : Fin N, ζ ^ ((k : ℕ) * e) = if N ∣ e then (N : K) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ (k * e)) N]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have h1 : ∀ k : ℕ, ζ ^ (k * (N * m)) = 1 := fun k => by
      rw [show k * (N * m) = N * (k * m) by ring, pow_mul, hζ.pow_eq_one, one_pow]
    simp [h1]
  · have h1 : ζ ^ e ≠ 1 := fun h1 => h ((hζ.pow_eq_one_iff_dvd e).mp h1)
    have h2 : ∀ k : ℕ, ζ ^ (k * e) = (ζ ^ e) ^ k := fun k => by rw [← pow_mul, mul_comm]
    simp_rw [h2]
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

theorem eq_of_dvd_sub_add_of_lt {N u v : ℕ} (hu : u < N) (hv : v < N) (h : N ∣ (N - u) + v) : v = u := by
  obtain ⟨k, hk⟩ := h
  rcases k with _ | _ | k <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.mul_add, Nat.zero_add] at hk <;> omega

theorem gauss_polycircleCoefficientBound : GaussPolycircleCoefficientBound := by
  intro p n _ c w M hw h d₀
  classical
  set a : (Fin n →₀ ℕ) → ℂ_[p] := fun d => c d * ∏ i, w ^ d i with ha_def
  obtain ⟨s₀, hs₀, hs₀M⟩ := h (fun _ => w) (fun _ => le_rfl)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hs₀M
  have hnorm : ‖a d₀‖ = ‖c d₀‖ * ‖w‖ ^ d₀.degree := by
    simp only [ha_def, norm_mul, norm_prod, norm_pow, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum]
  rw [← hnorm]
  have ht : Filter.Tendsto a Filter.cofinite (nhds 0) := hs₀.summable.tendsto_cofinite_zero
  have key : ∀ ε > 0, ‖a d₀‖ ≤ max M ε := by
    intro ε hε
    have hF : {d | ¬ ‖a d‖ < ε}.Finite := by
      have := ht.eventually (Metric.ball_mem_nhds (0 : ℂ_[p]) hε)
      simpa [Filter.eventually_cofinite, mem_ball_zero_iff] using this
    set B : ℕ := hF.toFinset.sup (fun d : Fin n →₀ ℕ => Finset.univ.sup ⇑d) + Finset.univ.sup ⇑d₀ with hB
    set N : ℕ := p * B + 1 with hN
    have hNpos : 0 < N := Nat.succ_pos _
    have hBN : B < N := by
      have : B ≤ p * B := Nat.le_mul_of_pos_left B (Fact.out : p.Prime).pos
      omega
    have hd₀N : ∀ i, d₀ i < N := fun i => by
      have : d₀ i ≤ Finset.univ.sup ⇑d₀ := Finset.le_sup (f := ⇑d₀) (Finset.mem_univ i)
      omega
    have hFN : ∀ d, ¬ ‖a d‖ < ε → ∀ i, d i < N := fun d hd i => by
      have h1 : d i ≤ Finset.univ.sup ⇑d := Finset.le_sup (f := ⇑d) (Finset.mem_univ i)
      have h2 : Finset.univ.sup ⇑d ≤ hF.toFinset.sup (fun d : Fin n →₀ ℕ => Finset.univ.sup ⇑d) :=
        Finset.le_sup (f := fun d : Fin n →₀ ℕ => Finset.univ.sup ⇑d) (hF.mem_toFinset.mpr hd)
      omega
    have hNn : ‖(N : ℂ_[p])‖ = 1 := by
      have e0 : ‖(N : ℂ_[p])‖ = ‖(N : ℚ_[p])‖ := by
        first
          | rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
          | rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
              ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
      rw [e0, Padic.norm_natCast_eq_one_iff, hN, Nat.coprime_mul_left_add_right]
      exact Nat.coprime_one_right p
    haveI : NeZero (N : ℂ_[p]) := ⟨by exact_mod_cast hNpos.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] N
    have hζ1 : ‖ζ‖ = 1 := by
      have : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hNpos.ne').mp this
    set x : (Fin n → Fin N) → Fin n → ℂ_[p] := fun j i => ζ ^ (j i : ℕ) * w with hx
    have hxw : ∀ j i, ‖x j i‖ ≤ ‖w‖ := fun j i => by simp [hx, norm_mul, norm_pow, hζ1]
    choose s hs hsM using fun j => h (x j) (hxw j)
    set g : (Fin n → Fin N) → ℂ_[p] := fun j => ∏ i, ζ ^ ((j i : ℕ) * (N - d₀ i)) with hg
    have hg1 : ∀ j, ‖g j‖ = 1 := fun j => by simp [hg, norm_prod, norm_pow, hζ1]
    set χ : (Fin n →₀ ℕ) → ℂ_[p] :=
      fun d => ∏ i, if N ∣ (N - d₀ i) + d i then (N : ℂ_[p]) else 0 with hχ
    have hterm : ∀ d, ∑ j, g j * (c d * ∏ i, x j i ^ d i) = a d * χ d := by
      intro d
      have e1 : ∀ j : Fin n → Fin N, g j * (c d * ∏ i, x j i ^ d i) =
          a d * ∏ i, ζ ^ ((j i : ℕ) * (N - d₀ i + d i)) := by
        intro j
        simp only [hg, hx, ha_def, mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_add, pow_add]
        ring
      have e2 : ∑ j : Fin n → Fin N, ∏ i, ζ ^ ((j i : ℕ) * (N - d₀ i + d i)) =
          ∏ i, ∑ k : Fin N, ζ ^ ((k : ℕ) * (N - d₀ i + d i)) :=
        (Fintype.prod_sum (fun i (k : Fin N) => ζ ^ ((k : ℕ) * (N - d₀ i + d i)))).symm
      rw [Finset.sum_congr rfl (fun j _ => e1 j), ← Finset.mul_sum, e2]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => sum_primitiveRoot_pow_mul_eq_ite₂ hζ _)
    have hsum : HasSum (fun d => a d * χ d) (∑ j, g j * s j) := by
      have := hasSum_sum (f := fun j d => g j * (c d * ∏ i, x j i ^ d i))
        (s := Finset.univ) (fun j _ => (hs j).mul_left (g j))
      convert this using 1
      funext d
      exact (hterm d).symm
    have hT : ‖∑ j, g j * s j‖ ≤ M :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM0
        (fun j _ => by rw [norm_mul, hg1, one_mul]; exact hsM j)
    have hχd₀ : χ d₀ = (N : ℂ_[p]) ^ n := by
      have e3 : ∀ i, N - d₀ i + d₀ i = N := fun i => by have := hd₀N i; omega
      simp [hχ, e3]
    have hχle : ∀ d, ‖χ d‖ ≤ 1 := fun d => by
      simp only [hχ, norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
        (fun i _ => by split_ifs <;> simp [hNn])
    have hχ0 : ∀ d, d ≠ d₀ → χ d ≠ 0 → ‖a d‖ < ε := by
      intro d hd hχd
      by_contra hlt
      apply hd
      ext i
      have hdiv : N ∣ (N - d₀ i) + d i := by
        by_contra hn
        apply hχd
        simp only [hχ]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hn)
      exact eq_of_dvd_sub_add_of_lt (hd₀N i) (hFN d hlt i) hdiv
    have hr := hsum.update d₀ 0
    have hpt : ∀ d, ‖Function.update (fun d => a d * χ d) d₀ 0 d‖ ≤ ε := by
      intro d
      by_cases hd : d = d₀
      · subst hd
        simp [hε.le]
      · rw [Function.update_of_ne hd]
        by_cases hχd : χ d = 0
        · simp [hχd, hε.le]
        · rw [norm_mul]
          calc ‖a d‖ * ‖χ d‖ ≤ ‖a d‖ * 1 := by gcongr; exact hχle d
            _ ≤ ε := by rw [mul_one]; exact (hχ0 d hd hχd).le
    have hrle : ‖(0 - a d₀ * χ d₀ + ∑ j, g j * s j)‖ ≤ ε := by
      have := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le hpt
      rwa [hr.tsum_eq] at this
    have hfin : a d₀ * χ d₀ = ∑ j, g j * s j + -(0 - a d₀ * χ d₀ + ∑ j, g j * s j) := by ring
    have hmain : ‖a d₀ * χ d₀‖ ≤ max M ε := by
      rw [hfin]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le_max hT hrle)
    rwa [hχd₀, norm_mul, norm_pow, hNn, one_pow, mul_one] at hmain
  by_contra hlt
  push_neg at hlt
  have h1 := key ((M + ‖a d₀‖) / 2) (by linarith)
  have h2 : max M ((M + ‖a d₀‖) / 2) < ‖a d₀‖ := max_lt hlt (by linarith)
  linarith

end MumfordTateTateForms.LG
