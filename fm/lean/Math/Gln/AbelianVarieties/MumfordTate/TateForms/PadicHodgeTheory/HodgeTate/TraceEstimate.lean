import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem exists_eq_add_C_mul_of_map_zmod_eq {P Q : Polynomial ℤ}
    (h : P.map (Int.castRingHom (ZMod p)) = Q.map (Int.castRingHom (ZMod p))) :
    ∃ R : Polynomial ℤ, P = Q + Polynomial.C (p : ℤ) * R := by
  have hd : Polynomial.C (p : ℤ) ∣ P - Q := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hi := congrArg (fun F => Polynomial.coeff F i) h
    simp only [Polynomial.coeff_map, eq_intCast] at hi
    simp [Polynomial.coeff_sub, hi]
  obtain ⟨R, hR⟩ := hd
  exact ⟨R, by linear_combination hR⟩

theorem padicGalois_norm_map (σ : Gp p) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ := by
  have h := spectralNorm_eq_of_equiv (K := ℚ_[p]) (L := PadicAlgCl p) σ x
  simp only [PadicAlgCl.spectralNorm_eq] at h
  exact h.symm

theorem norm_natCast_prime_padicAlgCl_eq_inv : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends (p := p) (p : ℚ_[p])
  simpa [Padic.norm_p] using h

theorem norm_aeval_int_polynomial_le_one (R : Polynomial ℤ) {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) :
    ‖Polynomial.aeval y R‖ ≤ 1 := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP hQ)
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, eq_intCast, norm_mul, norm_pow]
    exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hy)

theorem galois_toLinearMap_pow_apply (γ : Gp p) (k : ℕ) (w : PadicAlgCl p) :
    ((γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) ^ k) w = (γ ^ k) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', AlgEquiv.mul_apply,
      AlgEquiv.toLinearMap_apply]

theorem norm_aeval_galois_apply_le (γ : Gp p) (R : Polynomial ℤ) (w : PadicAlgCl p) :
    ‖Polynomial.aeval (γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) R w‖ ≤ ‖w‖ := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP hQ)
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, eq_intCast,
      Module.End.intCast_apply, galois_toLinearMap_pow_apply, zsmul_eq_mul, norm_mul, padicGalois_norm_map]
    calc _ ≤ 1 * ‖w‖ := by gcongr; exact IsUltrametricDist.norm_intCast_le_one _ _
      _ = ‖w‖ := one_mul _

theorem norm_sub_one_lt_one_of_pow_prime₃ {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (h : ‖y ^ p - 1‖ < 1) : ‖y - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨R, hR⟩ := exists_eq_add_C_mul_of_map_zmod_eq (p := p) (P := (Polynomial.X - 1) ^ p)
    (Q := Polynomial.X ^ p - 1) (by
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
      rw [sub_pow_char, one_pow])
  have he := congrArg (Polynomial.aeval y) hR
  simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, map_add, map_mul, Polynomial.aeval_C,
    eq_intCast, Int.cast_natCast, map_natCast] at he
  have hP1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp1 : ‖(p : PadicAlgCl p) * Polynomial.aeval y R‖ < 1 := by
    rw [norm_mul, norm_natCast_prime_padicAlgCl_eq_inv]
    calc (p : ℝ)⁻¹ * ‖Polynomial.aeval y R‖ ≤ (p : ℝ)⁻¹ * 1 := by
          gcongr; exact norm_aeval_int_polynomial_le_one R hy
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hP1
  have h2 : ‖(y - 1) ^ p‖ < 1 := by
    rw [he]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hp1)
  rw [norm_pow] at h2
  by_contra hc
  push_neg at hc
  exact absurd h2 (not_lt.mpr (one_le_pow₀ hc))

theorem norm_sub_one_lt_one_of_pow_prime_pow₈ (j : ℕ) {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (h : ‖y ^ p ^ j - 1‖ < 1) :
    ‖y - 1‖ < 1 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply ih
    apply norm_sub_one_lt_one_of_pow_prime₃ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy)
    rw [← pow_mul, ← pow_succ]
    exact h

theorem norm_prod_sub_prod_lt_one₂ (a b : ℕ → PadicAlgCl p) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hab : ∀ i, ‖a i - b i‖ < 1) (N : ℕ) :
    ‖∏ i ∈ Finset.range N, a i - ∏ i ∈ Finset.range N, b i‖ < 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hA : ‖∏ i ∈ Finset.range N, a i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ha i)
    have e : (∏ i ∈ Finset.range N, a i) * a N - (∏ i ∈ Finset.range N, b i) * b N =
        (∏ i ∈ Finset.range N, a i) * (a N - b N) +
          (∏ i ∈ Finset.range N, a i - ∏ i ∈ Finset.range N, b i) * b N := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ 1 * ‖a N - b N‖ := by gcongr
        _ < 1 := by rw [one_mul]; exact hab N
    · rw [norm_mul]
      calc _ ≤ ‖∏ i ∈ Finset.range N, a i - ∏ i ∈ Finset.range N, b i‖ * 1 := by
            gcongr; exact hb N
        _ < 1 := by rw [mul_one]; exact ih

theorem inv_pow_mul_mul_pow_mem_of_conj_mem {γ : Gp p} (H : Subgroup (Gp p)) (nrm : ∀ s ∈ H, γ⁻¹ * s * γ ∈ H) (k : ℕ) :
    ∀ s ∈ H, (γ ^ k)⁻¹ * s * γ ^ k ∈ H := by
  induction k with
  | zero => intro s hs; simpa using hs
  | succ k ih =>
    intro s hs
    have h1 := nrm _ (ih s hs)
    rw [pow_succ]
    simpa only [_root_.mul_inv_rev, mul_assoc] using h1

theorem fixed_pow_apply_of_conj_mem {γ : Gp p} (H : Subgroup (Gp p)) (nrm : ∀ s ∈ H, γ⁻¹ * s * γ ∈ H)
    (k : ℕ) {w : PadicAlgCl p} (hw : ∀ s ∈ H, s w = w) : ∀ s ∈ H, s ((γ ^ k) w) = (γ ^ k) w := by
  intro s hs
  have h1 := hw _ (inv_pow_mul_mul_pow_mem_of_conj_mem H nrm k s hs)
  have h2 : s * γ ^ k = γ ^ k * ((γ ^ k)⁻¹ * s * γ ^ k) := by group
  rw [← AlgEquiv.mul_apply, h2, AlgEquiv.mul_apply, h1]

theorem norm_le_rpow_neg_inv_index_of_fixed (H : Subgroup (Gp p)) {N : ℕ} (hN : H.index = N) (hN0 : N ≠ 0)
    {u : PadicAlgCl p} (hu : ∀ s ∈ H, s u = u) (h1 : ‖u‖ < 1) :
    ‖u‖ ≤ (p : ℝ) ^ (-(1 / (N : ℝ))) := by
  have hp : p.Prime := Fact.out
  have hP0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hfin : Finite (Gp p ⧸ H) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Subgroup.index_eq_card, hN]; exact hN0
  letI := Fintype.ofFinite (Gp p ⧸ H)
  have hmk : ∀ a b : Gp p, (a : Gp p ⧸ H) = b → a u = b u := by
    intro a b hab
    have h' : a⁻¹ * b ∈ H := QuotientGroup.eq.mp hab
    calc a u = a ((a⁻¹ * b) u) := by rw [hu _ h']
      _ = b u := by rw [← AlgEquiv.mul_apply, _root_.mul_inv_cancel_left]
  let f : Gp p ⧸ H → PadicAlgCl p := fun q => (q.out : Gp p) u
  have hfix : ∀ σ : Gp p, σ (∏ q, f q) = ∏ q, f q := by
    intro σ
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ (fun q => ?_)
    show σ ((q.out : Gp p) u) = ((σ • q).out : Gp p) u
    rw [← AlgEquiv.mul_apply]
    apply hmk
    rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p])
    (∏ q, f q)).mpr hfix
  have hcard : Fintype.card (Gp p ⧸ H) = N := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN]
  have hnr : ‖r‖ = ‖u‖ ^ N := by
    rw [← PadicAlgCl.norm_extends (p := p) r]
    change ‖algebraMap ℚ_[p] (PadicAlgCl p) r‖ = _
    rw [hr, norm_prod]
    rw [Finset.prod_congr rfl (fun q _ => padicGalois_norm_map (q.out : Gp p) u), Finset.prod_const,
      Finset.card_univ, hcard]
  have hr1 : ‖r‖ < 1 := by rw [hnr]; exact pow_lt_one₀ (norm_nonneg _) h1 hN0
  have hr2 : ‖r‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using hr1
  have hle : ‖u‖ ^ N ≤ (p : ℝ)⁻¹ := by rw [← hnr, ← _root_.zpow_neg_one]; exact hr2
  calc ‖u‖ = (‖u‖ ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (norm_nonneg _) hN0).symm
    _ ≤ ((p : ℝ)⁻¹) ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = (p : ℝ) ^ (-(1 / (N : ℝ))) := by rw [← Real.rpow_neg_eq_inv_rpow, one_div]

theorem norm_galois_sub_le_rpow_neg_inv_index_mul {γ : Gp p} (hγ : Ine γ) (H : Subgroup (Gp p))
    (nrm : ∀ s ∈ H, γ⁻¹ * s * γ ∈ H) (j : ℕ) (hpj : γ ^ p ^ j ∈ H) {N : ℕ} (hN : H.index = N)
    (hN0 : N ≠ 0) {w : PadicAlgCl p} (hw : ∀ s ∈ H, s w = w) :
    ‖γ w - w‖ ≤ (p : ℝ) ^ (-(1 / (N : ℝ))) * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hγw : ∀ s ∈ H, s (γ w) = γ w := by simpa only [pow_one] using fixed_pow_apply_of_conj_mem H nrm 1 hw
  set κ := γ w / w with hκ
  have hκ1 : ‖κ‖ = 1 := by rw [hκ, norm_div, padicGalois_norm_map, div_self hnw]
  have hclose : ∀ i, ‖(γ ^ i) κ - κ‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hi1 : ‖(γ ^ i) κ‖ ≤ 1 := by rw [padicGalois_norm_map, hκ1]
      have e : (γ ^ (i + 1)) κ - κ = (γ ((γ ^ i) κ) - (γ ^ i) κ) + ((γ ^ i) κ - κ) := by
        rw [pow_succ', AlgEquiv.mul_apply]; ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hγ _ hi1) ih)
  have htel : ∀ k, (∏ i ∈ Finset.range k, (γ ^ i) κ) * w = (γ ^ k) w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : (γ ^ k) w ≠ 0 := by
        intro h0
        have h00 := congrArg (fun t => ‖t‖) h0
        simp only [padicGalois_norm_map, norm_zero] at h00
        exact hnw h00
      have hsucc : (γ ^ k) (γ w) = (γ ^ (k + 1)) w := by rw [pow_succ, AlgEquiv.mul_apply]
      rw [Finset.prod_range_succ, mul_right_comm, ih, hκ, map_div₀, hsucc, mul_div_assoc',
        mul_div_cancel_left₀ _ hk0]
  have hprod : ∏ i ∈ Finset.range (p ^ j), (γ ^ i) κ = 1 := by
    have h3 := htel (p ^ j)
    rw [hw _ hpj] at h3
    exact mul_right_cancel₀ hw0 (h3.trans (one_mul w).symm)
  have hpow : ‖κ ^ p ^ j - 1‖ < 1 := by
    have h4 := norm_prod_sub_prod_lt_one₂ (fun i => (γ ^ i) κ) (fun _ => κ)
      (fun i => by simp only [padicGalois_norm_map, hκ1, le_refl]) (fun _ => hκ1.le) hclose (p ^ j)
    simp only [Finset.prod_const, Finset.card_range] at h4
    rw [hprod, norm_sub_rev] at h4
    exact h4
  have hk1 : ‖κ - 1‖ < 1 := norm_sub_one_lt_one_of_pow_prime_pow₈ j hκ1.le hpow
  have hfixκ : ∀ s ∈ H, s (κ - 1) = κ - 1 := by
    intro s hs
    rw [map_sub, map_one, hκ, map_div₀, hw s hs, hγw s hs]
  have hd := norm_le_rpow_neg_inv_index_of_fixed H hN hN0 hfixκ hk1
  have e : γ w - w = w * (κ - 1) := by
    rw [hκ, mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hw0]
  rw [e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

theorem norm_galois_sub_one_pow_apply_le {γ : Gp p} (hγ : Ine γ) (H : Subgroup (Gp p))
    (nrm : ∀ s ∈ H, γ⁻¹ * s * γ ∈ H) (j : ℕ) (hpj : γ ^ p ^ j ∈ H) {N : ℕ} (hN : H.index = N)
    (hN0 : N ≠ 0) (k : ℕ) : ∀ w : PadicAlgCl p, (∀ s ∈ H, s w = w) →
      (∀ s ∈ H, s ((((γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) - 1) ^ k) w) =
        (((γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) - 1) ^ k) w) ∧
      ‖(((γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) - 1) ^ k) w‖ ≤
        ((p : ℝ) ^ (-(1 / (N : ℝ)))) ^ k * ‖w‖ := by
  induction k with
  | zero =>
    intro w hw
    simp only [pow_zero, Module.End.one_apply, one_mul]
    exact ⟨hw, le_rfl⟩
  | succ k ih =>
    intro w hw
    obtain ⟨hf, hb⟩ := ih w hw
    set v := (((γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) - 1) ^ k) w with hv
    have hDv : (((γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) - 1) ^ (k + 1)) w = γ v - v := by
      rw [pow_succ', Module.End.mul_apply, ← hv, LinearMap.sub_apply, Module.End.one_apply,
        AlgEquiv.toLinearMap_apply]
    rw [hDv]
    have hγv : ∀ s ∈ H, s (γ v) = γ v := by simpa only [pow_one] using fixed_pow_apply_of_conj_mem H nrm 1 hf
    refine ⟨fun s hs => by rw [map_sub, hγv s hs, hf s hs], ?_⟩
    calc ‖γ v - v‖ ≤ (p : ℝ) ^ (-(1 / (N : ℝ))) * ‖v‖ := norm_galois_sub_le_rpow_neg_inv_index_mul hγ H nrm j hpj hN hN0 hf
      _ ≤ (p : ℝ) ^ (-(1 / (N : ℝ))) * (((p : ℝ) ^ (-(1 / (N : ℝ)))) ^ k * ‖w‖) := by gcongr
      _ = ((p : ℝ) ^ (-(1 / (N : ℝ)))) ^ (k + 1) * ‖w‖ := by ring

theorem sum_X_pow_mul_prime_pow_eq_X_sub_one_pow (m : ℕ) :
    ∑ k ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ (k * p ^ m) =
      (Polynomial.X - 1) ^ (p ^ m * (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hgeo : ∑ k ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ k =
      (Polynomial.X - 1) ^ (p - 1) := by
    have hne : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, sub_pow_char, one_pow]
  have h5 := congrArg (iterateFrobenius (Polynomial (ZMod p)) p m) hgeo
  rw [map_sum] at h5
  simp only [iterateFrobenius_def, ← pow_mul] at h5
  rw [mul_comm (p ^ m)]
  exact h5

theorem trace_gain {γ : Gp p} (hγ : Ine γ) (Γ : ℕ → Subgroup (Gp p)) {e : ℕ} (he : e ≠ 0)
    (ind : ∀ j, (Γ j).index = e * p ^ j) (nrm : ∀ j, ∀ s ∈ Γ j, γ⁻¹ * s * γ ∈ Γ j)
    (pw : ∀ j, γ ^ p ^ j ∈ Γ j)
    (gen : ∀ j, ∀ s ∈ Γ j, ∃ i : ℕ, ∃ t ∈ Γ (j + 1), s = (γ ^ p ^ j) ^ i * t)
    (m : ℕ) {y : PadicAlgCl p} (hy : ∀ s ∈ Γ m, s y = y) :
    ‖∑ i ∈ Finset.range (p ^ m), (γ ^ i) y‖ ≤ ((p : ℝ) ^ (-(1 / (2 * e : ℝ)))) ^ m * ‖y‖ := by
  have hp : p.Prime := Fact.out
  have hP1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hP2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hE0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he
  have hE1 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
  have hre : ∀ (f : ℕ → PadicAlgCl p) (a bb : ℕ), ∑ i ∈ Finset.range (a * bb), f i =
      ∑ k ∈ Finset.range bb, ∑ i ∈ Finset.range a, f (a * k + i) := by
    intro f a bb
    induction bb with
    | zero => simp
    | succ bb ihb => rw [Nat.mul_succ, Finset.sum_range_add, ihb, Finset.sum_range_succ]
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    set y' := ∑ k ∈ Finset.range p, (γ ^ (k * p ^ m)) y with hy'
    have hsum : ∑ i ∈ Finset.range (p ^ (m + 1)), (γ ^ i) y =
        ∑ i ∈ Finset.range (p ^ m), (γ ^ i) y' := by
      rw [pow_succ, hre (fun i => (γ ^ i) y), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy', map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← AlgEquiv.mul_apply, ← pow_add, show p ^ m * k + i = i + k * p ^ m by ring]
    have hfixk : ∀ k, ∀ t ∈ Γ (m + 1), t ((γ ^ k) y) = (γ ^ k) y :=
      fun k => fixed_pow_apply_of_conj_mem (Γ (m + 1)) (nrm (m + 1)) k hy
    have ht : ∀ t ∈ Γ (m + 1), t y' = y' := by
      intro t htm
      rw [hy', map_sum]
      exact Finset.sum_congr rfl fun k _ => hfixk _ t htm
    have hTy : (γ ^ p ^ m) y' = y' := by
      rw [hy', map_sum]
      have h1 := Finset.sum_range_succ (fun k => (γ ^ (k * p ^ m)) y) p
      have h2 := Finset.sum_range_succ' (fun k => (γ ^ (k * p ^ m)) y) p
      have hfp : (γ ^ (p * p ^ m)) y = y := by rw [← pow_succ']; exact hy _ (pw (m + 1))
      have hf0 : (γ ^ (0 * p ^ m)) y = y := by simp
      rw [hfp] at h1
      rw [hf0] at h2
      have h3 := add_right_cancel (h2.symm.trans h1)
      rw [← h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← AlgEquiv.mul_apply, ← pow_add, show p ^ m + k * p ^ m = (k + 1) * p ^ m by ring]
    have hTi : ∀ i, ((γ ^ p ^ m) ^ i) y' = y' := by
      intro i
      induction i with
      | zero => simp
      | succ i ihi => rw [pow_succ, AlgEquiv.mul_apply, hTy, ihi]
    have hfix' : ∀ s ∈ Γ m, s y' = y' := by
      intro s hs
      obtain ⟨i, t, ht', rfl⟩ := gen m s hs
      rw [AlgEquiv.mul_apply, ht t ht', hTi]
    have hN0 : e * p ^ (m + 1) ≠ 0 := mul_ne_zero he (pow_ne_zero _ hp.ne_zero)
    obtain ⟨R, hR⟩ := exists_eq_add_C_mul_of_map_zmod_eq (p := p)
      (P := ∑ k ∈ Finset.range p, Polynomial.X ^ (k * p ^ m))
      (Q := (Polynomial.X - 1) ^ (p ^ m * (p - 1))) (by
        simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_one]
        exact sum_X_pow_mul_prime_pow_eq_X_sub_one_pow m)
    have hy'eq : y' = ((((γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) - 1) ^
        (p ^ m * (p - 1))) y) + (p • Polynomial.aeval
          (γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) R y) := by
      have h := congrArg (fun P => Polynomial.aeval
        (γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) P y) hR
      simp only [map_sum, map_pow, Polynomial.aeval_X, map_add, map_mul, map_sub, map_one,
        Polynomial.aeval_C, eq_intCast, Int.cast_natCast, map_natCast, LinearMap.add_apply,
        Module.End.mul_apply, Module.End.natCast_apply, LinearMap.sum_apply,
        galois_toLinearMap_pow_apply] at h
      rw [hy', h]
    have hA := (norm_galois_sub_one_pow_apply_le hγ (Γ (m + 1)) (nrm (m + 1)) (m + 1) (pw (m + 1)) (ind (m + 1)) hN0
      (p ^ m * (p - 1)) y hy).2
    have hB : ‖p • Polynomial.aeval (γ.toLinearMap : Module.End ℚ_[p] (PadicAlgCl p)) R y‖ ≤
        (p : ℝ)⁻¹ * ‖y‖ := by
      rw [nsmul_eq_mul, norm_mul, norm_natCast_prime_padicAlgCl_eq_inv]
      gcongr
      exact norm_aeval_galois_apply_le γ R y
    have hexp1 : ((p : ℝ) ^ (-(1 / ((e * p ^ (m + 1) : ℕ) : ℝ)))) ^ (p ^ m * (p - 1)) ≤
        (p : ℝ) ^ (-(1 / (2 * e : ℝ))) := by
      rw [← Real.rpow_mul_natCast hP0.le]
      apply Real.rpow_le_rpow_of_exponent_le hP1.le
      have key : 1 / (2 * (e : ℝ)) ≤
          1 / ((e * p ^ (m + 1) : ℕ) : ℝ) * ((p ^ m * (p - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hp.one_le]
        have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hP0 m
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith)
          (mul_pos hE0 (pow_pos hP0 _)), pow_succ]
        nlinarith [mul_nonneg (mul_nonneg hE0.le hq.le) (sub_nonneg.mpr hP2)]
      rw [neg_mul]
      exact neg_le_neg key
    have hexp2 : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(1 / (2 * e : ℝ))) := by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hP1.le
      apply neg_le_neg
      rw [div_le_one (by linarith)]
      linarith
    have hnorm' : ‖y'‖ ≤ (p : ℝ) ^ (-(1 / (2 * e : ℝ))) * ‖y‖ := by
      rw [hy'eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hA.trans (by gcongr)
      · exact hB.trans (by gcongr)
    rw [hsum]
    have ih' := ih (y := y') hfix'
    calc _ ≤ ((p : ℝ) ^ (-(1 / (2 * e : ℝ)))) ^ m * ‖y'‖ := ih'
      _ ≤ ((p : ℝ) ^ (-(1 / (2 * e : ℝ)))) ^ m * ((p : ℝ) ^ (-(1 / (2 * e : ℝ))) * ‖y‖) := by
          gcongr
      _ = ((p : ℝ) ^ (-(1 / (2 * e : ℝ)))) ^ (m + 1) * ‖y‖ := by ring

end MumfordTateTateForms
