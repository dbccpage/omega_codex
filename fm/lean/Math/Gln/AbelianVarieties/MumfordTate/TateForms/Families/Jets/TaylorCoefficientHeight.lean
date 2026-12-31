import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem conjugateBound_mono {H H' : ℝ} {x : ℂ} (hx : IsSmallAlgebraicInteger H x) (h : H ≤ H') : IsSmallAlgebraicInteger H' x :=
  ⟨hx.1, fun σ => (hx.2 σ).trans h⟩

theorem conjugateBound_mul {H H' : ℝ} {x y : ℂ} (hx : IsSmallAlgebraicInteger H x) (hy : IsSmallAlgebraicInteger H' y) : IsSmallAlgebraicInteger (H * H') (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem conjugateBound_add {H H' : ℝ} {x y : ℂ} (hx : IsSmallAlgebraicInteger H x) (hy : IsSmallAlgebraicInteger H' y) : IsSmallAlgebraicInteger (H + H') (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem conjugateBound_natCast (m : ℕ) : IsSmallAlgebraicInteger m (m : ℂ) :=
  ⟨isIntegral_natCast_complex m, fun σ => by rw [map_natCast, Complex.norm_natCast]⟩

theorem conjugateBound_pow {H : ℝ} {x : ℂ} (hx : IsSmallAlgebraicInteger H x) (k : ℕ) : IsSmallAlgebraicInteger (H ^ k) (x ^ k) := by
  induction k with
  | zero => simpa using conjugateBound_natCast 1
  | succ k ih => rw [pow_succ, pow_succ]; exact conjugateBound_mul ih hx

theorem conjugateBound_sum {ι : Type} (A : Finset ι) (H : ι → ℝ) (x : ι → ℂ) :
    (∀ i ∈ A, IsSmallAlgebraicInteger (H i) (x i)) → IsSmallAlgebraicInteger (∑ i ∈ A, H i) (∑ i ∈ A, x i) := by
  classical
  refine Finset.induction_on A (fun _ => by simpa using conjugateBound_natCast 0) fun a A ha ih h => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact conjugateBound_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem conjugateBound_prod {ι : Type} (A : Finset ι) (H : ι → ℝ) (x : ι → ℂ) :
    (∀ i ∈ A, IsSmallAlgebraicInteger (H i) (x i)) → IsSmallAlgebraicInteger (∏ i ∈ A, H i) (∏ i ∈ A, x i) := by
  classical
  refine Finset.induction_on A (fun _ => by simpa using conjugateBound_natCast 1) fun a A ha ih h => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact conjugateBound_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_bound_conjugates_of_isAlgebraic {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ B : ℕ, ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ B := by
  classical
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx.isIntegral
  obtain ⟨B, hB⟩ := ((((minpoly ℚ x).aroots ℂ).toFinset.finite_toSet).image fun r : ℂ => ‖r‖).bddAbove
  refine ⟨⌈B⌉₊, fun σ => ?_⟩
  have hr : σ x ∈ ((minpoly ℚ x).aroots ℂ).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨hp, ?_⟩
    have h1 := Polynomial.aeval_algHom_apply (RingHom.toRatAlgHom (σ : ℂ →+* ℂ)) x (minpoly ℚ x)
    rw [minpoly.aeval, map_zero] at h1
    simpa using h1
  exact (hB ⟨_, hr, rfl⟩).trans (Nat.le_ceil _)

theorem exists_denominator_of_isAlgebraic {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ d : ℕ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * x) := by
  have hx' : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hx
  obtain ⟨d, hd, hi⟩ := hx'.exists_integral_multiple
  have hi' : IsIntegral ℤ ((d : ℂ) * x) := by simpa [zsmul_eq_mul] using hi
  refine ⟨d.natAbs, Int.natAbs_ne_zero.2 hd, ?_⟩
  rcases Int.natAbs_eq d with h | h
  · rw [h, Int.cast_natCast] at hi'
    exact hi'
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at hi'
    simpa using hi'.neg

theorem exists_common_denominator_of_isAlgebraic {ι : Type} [Fintype ι] (x : ι → ℂ) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ i, IsIntegral ℤ ((m : ℂ) * x i) := by
  classical
  choose d hd hi using fun i => exists_denominator_of_isAlgebraic (hx i)
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => hd i, fun i => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [he, Nat.cast_mul, mul_comm (d i : ℂ), mul_assoc]
  exact (isIntegral_natCast_complex e).mul (hi i)

theorem exists_common_bound_conjugates {ι : Type} [Fintype ι] (x : ι → ℂ) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ B : ℕ, ∀ i (σ : ℂ ≃+* ℂ), ‖σ (x i)‖ ≤ B := by
  choose B hB using fun i => exists_bound_conjugates_of_isAlgebraic (hx i)
  refine ⟨∑ i, B i, fun i σ => (hB i σ).trans ?_⟩
  exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (B j)) (Finset.mem_univ i)

theorem isAlgebraic_of_mem_finiteDimensional [FiniteDimensional ℚ K] {x : ℂ} (hx : x ∈ K) : IsAlgebraic ℚ x :=
  (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : K)).algebraMap

theorem succ_le_two_pow_nat (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ]; omega

theorem card_support_le_succ_pow_of_totalDegree_le (k : ℕ) (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ k) :
    P.support.card ≤ (k + 1) ^ n := by
  classical
  have hsub : P.support ⊆ Finset.univ.image
      fun v : Fin n → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ) := by
    intro d hd
    have h1 : d.degree ≤ P.totalDegree := by
      rw [Finsupp.degree_apply]; exact MvPolynomial.le_totalDegree hd
    rw [Finset.mem_image]
    refine ⟨fun i => ⟨d i, Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans (h1.trans hP))⟩, Finset.mem_univ _, ?_⟩
    ext i; simp
  calc P.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (k + 1) ^ n := by simp

theorem conjugateBound_pow_mul_aeval (y : Fin n → ℂ) (m B k : ℕ) (hmB : m ≤ B) (hy : ∀ i, IsSmallAlgebraicInteger B ((m : ℂ) * y i))
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ k) (hc : ∀ μ, IsSmallAlgebraicInteger (2 ^ k) ((P.coeff μ : K) : ℂ)) :
    IsSmallAlgebraicInteger (((k + 1) ^ n * (2 ^ k * B ^ k) : ℕ) : ℝ) ((m : ℂ) ^ k * MvPolynomial.aeval y P) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine conjugateBound_mono (conjugateBound_sum P.support (fun _ => ((2 ^ k * B ^ k : ℕ) : ℝ)) _ fun d hd => ?_) ?_
  · have hdk : d.degree ≤ k := by
      refine le_trans ?_ hP
      rw [Finsupp.degree_apply]; exact MvPolynomial.le_totalDegree hd
    have hal : algebraMap K ℂ (P.coeff d) = ((P.coeff d : K) : ℂ) := rfl
    have e : (m : ℂ) ^ k * (algebraMap K ℂ (P.coeff d) * ∏ i, y i ^ d i) =
        ((P.coeff d : K) : ℂ) * ((m : ℂ) ^ (k - d.degree) * ∏ i, ((m : ℂ) * y i) ^ d i) := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [← Finsupp.degree_eq_sum, hal]
      rw [show (m : ℂ) ^ k = (m : ℂ) ^ (k - d.degree) * (m : ℂ) ^ d.degree by
        rw [← pow_add, Nat.sub_add_cancel hdk]]
      ring
    rw [e]
    refine conjugateBound_mono (conjugateBound_mul (hc d) (conjugateBound_mul (conjugateBound_pow (conjugateBound_natCast m) (k - d.degree))
      (conjugateBound_prod Finset.univ (fun i => (B : ℝ) ^ d i) _ fun i _ => conjugateBound_pow (hy i) (d i)))) ?_
    rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
    have h2 : (m : ℝ) ^ (k - d.degree) * (B : ℝ) ^ d.degree ≤ (B : ℝ) ^ k := by
      calc (m : ℝ) ^ (k - d.degree) * (B : ℝ) ^ d.degree ≤ (B : ℝ) ^ (k - d.degree) * (B : ℝ) ^ d.degree := by
            gcongr
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hdk]
    push_cast
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul, show (((k + 1) ^ n * (2 ^ k * B ^ k) : ℕ) : ℝ) =
        (((k + 1) ^ n : ℕ) : ℝ) * ((2 ^ k * B ^ k : ℕ) : ℝ) from Nat.cast_mul _ _]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_support_le_succ_pow_of_totalDegree_le k P hP) (Nat.cast_nonneg _)

theorem taylor_coeff_height_le_exp (B δ C₀ Cb s₀ n W cβ S q : ℕ) (hB1 : 1 ≤ B) (hcle : cβ ≤ W.factorial ^ n)
    (hSd : S = s₀ + s₀ * W * Nat.log 2 (W + 2)) (hqd : q = Cb * (S + 1)) :
    (cβ : ℝ) * ((B : ℝ) ^ (S + C₀) * ∑ _j : Fin δ, (((q + 1) ^ n * (2 ^ q * B ^ q) : ℕ) : ℝ) * (B : ℝ) ^ δ) ≤
      Real.exp ((((2 * B) * (2 * n + s₀ + C₀ + 2 * δ + Cb * (s₀ + 1) * (n + 2)) : ℕ) : ℝ) * ((W : ℝ) + 1) *
        (Nat.log 2 (W + 2) : ℝ)) := by
  obtain ⟨A, hAd⟩ : ∃ A, A = 2 * B := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = 2 * n + s₀ + C₀ + 2 * δ + Cb * (s₀ + 1) * (n + 2) := ⟨_, rfl⟩
  rw [← hAd, ← hMd]
  set L := Nat.log 2 (W + 2) with hL
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) (by omega)
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (W + 1) * L := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact Nat.mul_pos (Nat.succ_pos W) hL1
  have hA2 : 2 ≤ A := by omega
  have hBA : B ≤ A := by omega
  have hWL : W + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (W + 2)
  have hW : W.factorial ^ n ≤ A ^ ((L + 1) * W * n) := by
    calc W.factorial ^ n ≤ (W ^ W) ^ n := Nat.pow_le_pow_left (Nat.factorial_le_pow W) n
      _ ≤ ((2 ^ (L + 1)) ^ W) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) W) n
      _ ≤ ((A ^ (L + 1)) ^ W) ^ n := by gcongr
      _ = A ^ ((L + 1) * W * n) := by ring
  have hq2 : (q + 1) ^ n ≤ A ^ (q * n) := by
    calc (q + 1) ^ n ≤ (2 ^ q) ^ n := Nat.pow_le_pow_left (succ_le_two_pow_nat q) n
      _ ≤ (A ^ q) ^ n := by gcongr
      _ = A ^ (q * n) := by rw [← pow_mul]
  have hd2 : δ ≤ A ^ δ := (Nat.le_succ δ).trans ((succ_le_two_pow_nat δ).trans (Nat.pow_le_pow_left hA2 δ))
  have hS1 : S + 1 ≤ (s₀ + 1) * Q := by
    rw [hSd, hQd]; nlinarith [Nat.mul_le_mul_left s₀ hL1, Nat.mul_le_mul_right W hL1]
  have h1 : (L + 1) * W * n ≤ 2 * Q * n :=
    Nat.mul_le_mul_right n (by rw [hQd]; nlinarith [Nat.mul_le_mul_right W hL1])
  have h2 : S ≤ s₀ * Q := by
    rw [hSd, hQd]; nlinarith [Nat.mul_le_mul_left s₀ hL1]
  have h3 : q * (n + 2) ≤ Cb * ((s₀ + 1) * Q) * (n + 2) := by
    rw [hqd]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS1)
  have h4 : C₀ + 2 * δ ≤ (C₀ + 2 * δ) * Q := Nat.le_mul_of_pos_right _ hQ1
  have hexp : (L + 1) * W * n + (S + C₀) + δ + q * n + q + q + δ ≤ M * Q := by
    calc (L + 1) * W * n + (S + C₀) + δ + q * n + q + q + δ
          = (L + 1) * W * n + S + (C₀ + 2 * δ) + q * (n + 2) := by ring
      _ ≤ 2 * Q * n + s₀ * Q + (C₀ + 2 * δ) * Q + Cb * ((s₀ + 1) * Q) * (n + 2) :=
          add_le_add (add_le_add (add_le_add h1 h2) h4) h3
      _ = M * Q := by rw [hMd]; ring
  have hT : W.factorial ^ n * (B ^ (S + C₀) * (δ * ((q + 1) ^ n * (2 ^ q * B ^ q) * B ^ δ))) ≤ A ^ (M * Q) := by
    calc _ ≤ A ^ ((L + 1) * W * n) * (A ^ (S + C₀) * (A ^ δ * (A ^ (q * n) * (A ^ q * A ^ q) * A ^ δ))) :=
          Nat.mul_le_mul hW (Nat.mul_le_mul (Nat.pow_le_pow_left hBA _) (Nat.mul_le_mul hd2
            (Nat.mul_le_mul (Nat.mul_le_mul hq2 (Nat.mul_le_mul (Nat.pow_le_pow_left hA2 q)
              (Nat.pow_le_pow_left hBA q))) (Nat.pow_le_pow_left hBA δ))))
      _ = A ^ ((L + 1) * W * n + (S + C₀) + δ + q * n + q + q + δ) := by simp only [← pow_add]; congr 1; ring
      _ ≤ A ^ (M * Q) := Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) hA2) hexp
  have hcle' : (cβ : ℝ) ≤ (W.factorial ^ n : ℕ) := by exact_mod_cast hcle
  calc _ ≤ ((W.factorial ^ n * (B ^ (S + C₀) * (δ * ((q + 1) ^ n * (2 ^ q * B ^ q) * B ^ δ))) : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_mul (W.factorial ^ n)]
        refine mul_le_mul hcle' (le_of_eq ?_) (by positivity) (Nat.cast_nonneg _)
        push_cast; ring
    _ ≤ ((A ^ (M * Q) : ℕ) : ℝ) := by exact_mod_cast hT
    _ = (A : ℝ) ^ (M * Q) := by push_cast; ring
    _ ≤ (Real.exp A) ^ (M * Q) := by gcongr; linarith [Real.add_one_le_exp (A : ℝ)]
    _ = Real.exp (((A * M : ℕ) : ℝ) * ((W : ℝ) + 1) * (L : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [hQd]; push_cast; ring


theorem reg_ht [Fact l.Prime] (h : Std Φ K l) (he : ee (1 / (16 * l)) ∈ K) (X : Tow Φ K N) (z : Φ.T) (hz : Φ.fld z ≤ K) {J : Type} [Finite J] (f : J → BaseFunction Φ) (hf : ∀ i, f i ∈ RegK Φ K) :
    ∃ C : ℕ, ∀ W : ℕ, ∃ D : ℕ, D ≠ 0 ∧ ∀ i (β : Fin n →₀ ℕ), β.degree ≤ W →
      IsSmallAlgebraicInteger (Real.exp (C * (W + 1) * Nat.log 2 (W + 2))) (D * MvPowerSeries.coeff β (Φ.ser z (ext Φ (f i)))) := by
  classical
  haveI := h.fin
  haveI : Fintype J := Fintype.ofFinite J
  obtain ⟨δ, C₀, Cb, -, hB⟩ := functionFieldBase_holds K₀ n g l Φ K h.fam h.le h.fin he
  choose s hs using fun i => nice_reg h (hf i)
  obtain ⟨s₀, hs0⟩ : ∃ s₀, ∀ i, s i ≤ s₀ :=
    ⟨∑ i, s i, fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)⟩
  have hfld : Φ.fld z = K₀ ⊔ IntermediateField.adjoin ℚ (insert (Φ.a z) (Set.range (Φ.y z))) := rfl
  rw [hfld] at hz
  have hyK : ∀ i, Φ.y z i ∈ K := fun i =>
    hz ((le_sup_right : IntermediateField.adjoin ℚ _ ≤ K₀ ⊔ _)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have haK : Φ.a z ∈ K :=
    hz ((le_sup_right : IntermediateField.adjoin ℚ _ ≤ K₀ ⊔ _)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)))
  have hpolK : ∀ p : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b), MvPolynomial.aeval (Φ.y z) p ∈ K := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact h.le (mem_field_of_mem_localizedIntegers₂ c.2)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hyK i)
  have hbK : bd Φ z ∈ K := by
    refine mul_mem ?_ (hpolK _)
    first
      | exact pow_mem (natCast_mem K _) _
      | exact natCast_mem K _
  have hb0 : bd Φ z ≠ 0 := bd_ne h.fam z
  let v : Option (Option (Fin n)) → ℂ := fun o => match o with
    | none => Φ.a z
    | some none => (bd Φ z)⁻¹
    | some (some i) => Φ.y z i
  have hvK : ∀ o, v o ∈ K := by
    rintro (_ | _ | i)
    · exact haK
    · exact inv_mem hbK
    · exact hyK i
  obtain ⟨m, hm0, hmi⟩ := exists_common_denominator_of_isAlgebraic v fun o => isAlgebraic_of_mem_finiteDimensional (hvK o)
  obtain ⟨B₀, hB₀⟩ := exists_common_bound_conjugates (fun o => (m : ℂ) * v o) fun o => isAlgebraic_of_mem_finiteDimensional (mul_mem (natCast_mem K m) (hvK o))
  obtain ⟨B, hBd⟩ : ∃ B, B = B₀ + m + 1 := ⟨_, rfl⟩
  have hmB : m ≤ B := by omega
  have hv : ∀ o, IsSmallAlgebraicInteger B ((m : ℂ) * v o) := fun o =>
    ⟨hmi o, fun σ => (hB₀ o σ).trans (by exact_mod_cast (show B₀ ≤ B by omega))⟩
  have hva : IsSmallAlgebraicInteger B ((m : ℂ) * Φ.a z) := hv none
  have hvb : IsSmallAlgebraicInteger B ((m : ℂ) * (bd Φ z)⁻¹) := hv (some none)
  have hvy : ∀ i, IsSmallAlgebraicInteger B ((m : ℂ) * Φ.y z i) := fun i => hv (some (some i))
  refine ⟨(2 * B) * (2 * n + s₀ + C₀ + 2 * δ + Cb * (s₀ + 1) * (n + 2)), fun W => ?_⟩
  set L := Nat.log 2 (W + 2) with hL
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) (by omega)
  obtain ⟨S, hSd⟩ : ∃ S, S = s₀ + s₀ * W * L := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = Cb * (S + 1) := ⟨_, rfl⟩
  refine ⟨W.factorial ^ n * m ^ (S + C₀ + q + δ),
    mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero W)) (pow_ne_zero _ hm0), fun i β hβ => ?_⟩
  have hsz : X.HasIntegralSize S (X.D β ⟨f i, X.le (hf i)⟩) := by
    have h1 := ((hs i N X).mono h (hs0 i) (hs0 i)) β
    refine (X.isSz h).mono h1 ?_
    have hl : Nat.log 2 (β.degree + 2) ≤ L := Nat.log_mono_right (by omega)
    rw [hSd]
    gcongr
  obtain ⟨P, hP, hPb⟩ := hB N X S (X.D β ⟨f i, X.le (hf i)⟩) (coordDeriv_mem_regular h β (hf i)) hsz
  rw [← hqd] at hPb
  have hz' : bd Φ z ^ (S + C₀) * dy Φ β (f i) z =
      ∑ j, MvPolynomial.aeval (Φ.y z) (P j) * Φ.a z ^ (j : ℕ) := hP z
  obtain ⟨βf, cβ, hβc, hdz, hcle⟩ : ∃ βf cβ : ℕ, βf * cβ = W.factorial ^ n ∧
      dy Φ β (f i) z = (βf : ℂ) * MvPowerSeries.coeff β (Φ.ser z (ext Φ (f i))) ∧ cβ ≤ W.factorial ^ n := by
    refine ⟨∏ t, (β t).factorial, ∏ t, W.factorial / (β t).factorial, ?_, rfl, ?_⟩
    · rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun t _ =>
        Nat.mul_div_cancel' (Nat.factorial_dvd_factorial ((Finsupp.le_degree t β).trans hβ))]
      simp
    · calc ∏ t, W.factorial / (β t).factorial ≤ ∏ _t : Fin n, W.factorial :=
            Finset.prod_le_prod fun t _ => Nat.div_le_self _ _
        _ = W.factorial ^ n := by simp
  have hinv : ((bd Φ z)⁻¹) ^ (S + C₀) * bd Φ z ^ (S + C₀) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hb0)]
  have hsum : ∑ j : Fin δ, ((m : ℂ) ^ q * MvPolynomial.aeval (Φ.y z) (P j)) * ((m : ℂ) ^ δ * Φ.a z ^ (j : ℕ)) =
      (m : ℂ) ^ q * (m : ℂ) ^ δ * (bd Φ z ^ (S + C₀) * dy Φ β (f i) z) := by
    rw [hz', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfac : ((W.factorial ^ n * m ^ (S + C₀ + q + δ) : ℕ) : ℂ) =
      (cβ : ℂ) * (βf : ℂ) * (m : ℂ) ^ (S + C₀ + q + δ) := by
    rw [← hβc]; push_cast; ring
  have key : ((W.factorial ^ n * m ^ (S + C₀ + q + δ) : ℕ) : ℂ) * MvPowerSeries.coeff β (Φ.ser z (ext Φ (f i))) =
      (cβ : ℂ) * (((m : ℂ) * (bd Φ z)⁻¹) ^ (S + C₀) * ∑ j : Fin δ,
        ((m : ℂ) ^ q * MvPolynomial.aeval (Φ.y z) (P j)) * ((m : ℂ) ^ δ * Φ.a z ^ (j : ℕ))) := by
    rw [hfac, hsum]
    linear_combination (-((cβ : ℂ) * (m : ℂ) ^ (S + C₀ + q + δ))) * hdz -
      ((cβ : ℂ) * (m : ℂ) ^ (S + C₀ + q + δ) * dy Φ β (f i) z) * hinv
  rw [key]
  have hev : ∀ j, IsSmallAlgebraicInteger (((q + 1) ^ n * (2 ^ q * B ^ q) : ℕ) : ℝ)
      ((m : ℂ) ^ q * MvPolynomial.aeval (Φ.y z) (P j)) :=
    fun j => conjugateBound_pow_mul_aeval (Φ.y z) m B q hmB hvy (P j) (hPb j).1 (hPb j).2
  have hA : ∀ j : Fin δ, IsSmallAlgebraicInteger ((B : ℝ) ^ δ) ((m : ℂ) ^ δ * Φ.a z ^ (j : ℕ)) := by
    intro j
    have e1 : (m : ℂ) ^ δ * Φ.a z ^ (j : ℕ) = ((m : ℂ) * Φ.a z) ^ (j : ℕ) * (m : ℂ) ^ (δ - j) := by
      rw [mul_pow, show (m : ℂ) ^ δ = (m : ℂ) ^ (j : ℕ) * (m : ℂ) ^ (δ - j) by
        rw [← pow_add, Nat.add_sub_cancel' j.2.le]]
      ring
    rw [e1]
    refine conjugateBound_mono (conjugateBound_mul (conjugateBound_pow hva j) (conjugateBound_pow (conjugateBound_natCast m) (δ - j))) ?_
    calc (B : ℝ) ^ (j : ℕ) * (m : ℝ) ^ (δ - j) ≤ (B : ℝ) ^ (j : ℕ) * (B : ℝ) ^ (δ - j) := by gcongr
      _ = _ := by rw [← pow_add, Nat.add_sub_cancel' j.2.le]
  have hall := conjugateBound_mul (conjugateBound_natCast cβ) (conjugateBound_mul (conjugateBound_pow hvb (S + C₀))
    (conjugateBound_sum Finset.univ (fun _ => (((q + 1) ^ n * (2 ^ q * B ^ q) : ℕ) : ℝ) * (B : ℝ) ^ δ) _
      fun j _ => conjugateBound_mul (hev j) (hA j)))
  refine conjugateBound_mono hall ?_
  exact taylor_coeff_height_le_exp B δ C₀ Cb s₀ n W cβ S q (by omega) hcle hSd hqd

end MumfordTateTateForms.LU
