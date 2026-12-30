import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
variable {T : Type} {ν r p j : ℕ} [Fact p.Prime]

theorem differentiableAt_finset_prod_complex {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [DecidableEq ι]
    (u : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ u, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ u, f i y) x := by
  revert h
  refine Finset.induction_on u (fun _ => by simp) ?_
  intro a u ha ih h
  simp only [Finset.prod_insert ha]
  exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_sum_mul_const_mul {ι B : Type} [Fintype ι] [Fintype B] (a Y : ι → B → ℂ) (c : ℂ) :
    ∏ s, ∑ β, a s β * (c * Y s β) = c ^ Fintype.card ι * ∏ s, ∑ β, a s β * Y s β := by
  have : ∀ s, ∑ β, a s β * (c * Y s β) = c * ∑ β, a s β * Y s β := fun s => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem small_prod₂ {ι : Type} [DecidableEq ι] (u : Finset ι) {H : ι → ℝ} {x : ι → ℂ}
    (h : ∀ i ∈ u, IsSmallAlgebraicInteger (H i) (x i)) : IsSmallAlgebraicInteger (∏ i ∈ u, H i) (∏ i ∈ u, x i) := by
  revert h
  refine Finset.induction_on u (fun _ => ?_) ?_
  · simp only [Finset.prod_empty]; exact ⟨isIntegral_one, fun σ => by simp⟩
  · intro a u ha ih h
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem small_gaussianInt₂ (z : GaussianInt) : IsSmallAlgebraicInteger ‖(z : ℂ)‖ (z : ℂ) := by
  rw [GaussianInt.toComplex_def]; exact small_gaussianInt _ _

theorem norm_auxiliaryCoordinate_le (S : Sys (g + g) ν r) (ψ₀ ψ : T → Ten (ZMod (p ^ ν)) J (g + g)) (i : Fin r)
    (X : Co g) {Q E : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E) (ha : ∀ s β, ‖(S.a i s β : ℂ)‖ ≤ Q)
    (hX : ∀ β m, ‖X β (rr (p ^ ν) m)‖ ≤ E) :
    ‖S.fv j ψ₀ i X ψ‖ ≤ (Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) *
      (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * E)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D := by
  unfold Sys.fv
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * E)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D) fun α _ => ?_).trans ?_)
  · rw [norm_pow, norm_prod]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_ _
    refine (Finset.prod_le_prod₀ (g := fun _ => (Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * E))
      (fun _ _ => norm_nonneg _) fun s _ => ?_).trans (le_of_eq (by
        rw [Finset.prod_const, Finset.card_univ]))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Q * E) fun β _ => ?_).trans
      (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul])))
    rw [norm_mul]; exact mul_le_mul (ha s β) (hX β _) (norm_nonneg _) hQ
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)

theorem small_auxiliaryCoordinate (S : Sys (g + g) ν r) (ψ₀ ψ : T → Ten (ZMod (p ^ ν)) J (g + g)) (i : Fin r)
    (X : Co g) {Q E : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E) (ha : ∀ s β, ‖(S.a i s β : ℂ)‖ ≤ Q)
    (hX : ∀ β m, IsSmallAlgebraicInteger E (X β (rr (p ^ ν) m))) :
    IsSmallAlgebraicInteger ((Fintype.card (Mat (ZMod (p ^ ν)) (g + g)) : ℝ) *
      (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * E)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D) (S.fv j ψ₀ i X ψ) := by
  unfold Sys.fv
  refine (IsSmallAlgebraicInteger.sum _ (H := fun _ => (((Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * E)) ^
        Fintype.card (Fin ν × Fin (g + g) × Fin 5)) ^ S.D) fun α _ => ?_).mono ?_
  · refine IsSmallAlgebraicInteger.pow ?_ _
    refine (small_prod₂ _ (H := fun _ => (Fintype.card (CharacteristicVector₂ (g + g)) : ℝ) * (Q * E))
      fun s _ => ?_).mono (le_of_eq (by rw [Finset.prod_const, Finset.card_univ]))
    refine (IsSmallAlgebraicInteger.sum _ (H := fun _ => Q * E) fun β _ => ?_).mono
      (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    exact ((small_gaussianInt₂ _).mono (ha s β)).mul (hX β _)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)

theorem real_bound_le_exp_mul_cube (g p ν D : ℕ) (hp : 1 ≤ p) {Q L : ℝ} (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hν : (ν : ℝ) ≤ Q)
    (hD : (D : ℝ) ≤ Q) :
    Real.exp Q * (((p : ℝ) ^ ν) ^ ((g + g) * (g + g)) *
      (((4 : ℝ) ^ (g + g) * (Q * Real.exp L)) ^ (ν * ((g + g) * 5))) ^ D) ≤
    Real.exp ((1 + 4 * g ^ 2 * Real.log p + 10 * g * (2 * g * Real.log 4 + 2)) * Q ^ 3 * L) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hQe : Q ≤ Real.exp Q := by linarith [Real.add_one_le_exp Q]
  have h4 : (4 : ℝ) ^ (g + g) = Real.exp (((g + g : ℕ) : ℝ) * Real.log 4) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hP : ((p : ℝ) ^ ν) ^ ((g + g) * (g + g)) =
      Real.exp (((ν * ((g + g) * (g + g)) : ℕ) : ℝ) * Real.log p) := by
    rw [← Real.log_pow, Real.exp_log (by positivity), ← pow_mul]
  have hB : (4 : ℝ) ^ (g + g) * (Q * Real.exp L) ≤
      Real.exp (((g + g : ℕ) : ℝ) * Real.log 4 + Q + L) := by
    rw [h4, Real.exp_add, Real.exp_add, mul_assoc]
    gcongr
  have hB0 : 0 ≤ (4 : ℝ) ^ (g + g) * (Q * Real.exp L) := by
    have : (0 : ℝ) ≤ Q := by linarith
    positivity
  have hBk : (((4 : ℝ) ^ (g + g) * (Q * Real.exp L)) ^ (ν * ((g + g) * 5))) ^ D ≤
      Real.exp (((ν * ((g + g) * 5) * D : ℕ) : ℝ) * (((g + g : ℕ) : ℝ) * Real.log 4 + Q + L)) := by
    rw [← pow_mul, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hB0 hB _
  calc _ ≤ Real.exp Q * (Real.exp (((ν * ((g + g) * (g + g)) : ℕ) : ℝ) * Real.log p) *
        Real.exp (((ν * ((g + g) * 5) * D : ℕ) : ℝ) * (((g + g : ℕ) : ℝ) * Real.log 4 + Q + L))) := by
        rw [hP]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBk (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (Q + ((ν * ((g + g) * (g + g)) : ℕ) : ℝ) * Real.log p +
        ((ν * ((g + g) * 5) * D : ℕ) : ℝ) * (((g + g : ℕ) : ℝ) * Real.log 4 + Q + L)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        have hQ0 : (0 : ℝ) ≤ Q := by linarith
        have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
        have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
        have hQL : 1 ≤ Q * L := by nlinarith
        have hQ2L : 1 ≤ Q ^ 2 * L := by nlinarith
        have h1 : Q ≤ Q ^ 3 * L := by nlinarith
        have h3 : (ν : ℝ) * D ≤ Q ^ 2 := by nlinarith [mul_le_mul hν hD hD0 hQ0]
        have a1 : 2 * g * Real.log 4 ≤ 2 * g * Real.log 4 * (Q * L) :=
          le_mul_of_one_le_right (by positivity) hQL
        have a2 : Q ≤ Q * L := le_mul_of_one_le_right hQ0 hL
        have a3 : L ≤ Q * L := le_mul_of_one_le_left (by linarith) hQ
        have h4' : 2 * g * Real.log 4 + Q + L ≤ (2 * g * Real.log 4 + 2) * (Q * L) := by linarith
        have h5 : (ν : ℝ) * D * (2 * g * Real.log 4 + Q + L) ≤
            Q ^ 2 * ((2 * g * Real.log 4 + 2) * (Q * L)) :=
          mul_le_mul h3 h4' (by positivity) (by positivity)
        have h5' := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 10 * g)
        have h6 : (ν : ℝ) * (4 * g ^ 2 * Real.log p) ≤ Q ^ 3 * L * (4 * g ^ 2 * Real.log p) :=
          mul_le_mul_of_nonneg_right (hν.trans h1) (by positivity)
        nlinarith [h5', h6, h1]

def transportIntegerVector (p ν : ℕ) (q : Fin 5 → ℤ) (α : Mat (ZMod (p ^ ν)) (g + g))
    (s : Fin ν × Fin (g + g) × Fin 5) : Fin (g + g) → ℤ :=
  fun b => 8 * q s.2.2 * p ^ (s.1 : ℕ) * (α b s.2.1).val

theorem prod_circleExp_eq_circleExp_sum {ι : Type} (u : Finset ι) (f : ι → ℝ) :
    ∏ s ∈ u, ee (f s) = ee (∑ s ∈ u, f s) := by
  simp only [ee, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem circleExp_intCast_eq_one (n : ℤ) : ee (n : ℝ) = 1 := by
  unfold ee; convert Complex.exp_int_mul_two_pi_mul_I n using 2; push_cast; ring

theorem circleExp_neg_mul_self (y : ℝ) : ee (-y) * ee y = 1 := by
  unfold ee; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring

theorem quasiPeriodic_add_eight_smul {X' : Co g} (hX : AuxiliaryFunctionProperty X') (β : CharacteristicVector₂ (g + g)) (x : Fin (g + g) → ℝ)
    (b : Fin (g + g) → ℤ) : X' β (x + zr (8 • b)) = ee (-(RealAlternatingForm (zr (8 • b)) x / 2)) * X' β x := by
  have h := congrFun (hX β b) x
  simp only [tr] at h
  rw [← h, ← mul_assoc, circleExp_neg_mul_self, one_mul]

theorem half_symplecticForm_eight_smul_ratVector (N : ℕ) (c : ℤ) (x y : Fin (g + g) → ℤ) :
    RealAlternatingForm (zr (8 • (c • x))) (rr N fun b => 8 * c * y b) / 2 =
      32 * (c : ℝ) ^ 2 * ((x ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ y) : ℤ) : ℝ) / N := by
  have hEs : ∀ a b, StandardAlternatingMatrix₂ ℝ g a b = ((StandardAlternatingMatrix₂ ℤ g a b : ℤ) : ℝ) := fun a b => by
    rw [← symplecticForm_map (Int.castRingHom ℝ)]; simp
  simp only [RealAlternatingForm, zr, rr, dotProduct, Matrix.mulVec, hEs, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem sum_neg_five_squares_div (q : Fin 5 → ℤ) {D : ℝ} (hD : D ≠ 0) {t : ℤ}
    (htR : ∑ k, (q k : ℝ) ^ 2 = D * t) (P Z : ℝ) :
    ∑ k, -(32 * ((q k : ℝ) * P) ^ 2 * Z / D) = -(32 * P ^ 2 * Z * t) := by
  calc ∑ k, -(32 * ((q k : ℝ) * P) ^ 2 * Z / D) = -(32 * P ^ 2 * Z / D) * ∑ k, (q k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [htR]; field_simp

theorem prod_sum_ratVector_mulVec_eq_mul_of_quasiPeriodic (S : Sys (g + g) ν r) (i : Fin r) {X' : Co g} (hX : AuxiliaryFunctionProperty X') {t : ℤ}
    (ht : ∑ k, S.q k ^ 2 = ((p ^ ν : ℕ) : ℤ) * t) (U : Mat ℤ (g + g))
    (α : Mat (ZMod (p ^ ν)) (g + g)) :
    ∏ s, ∑ β, (S.a i s β : ℂ) * X' β (rr (p ^ ν) (U *ᵥ transportIntegerVector p ν S.q α s)) =
    ∏ s, ∑ β, (S.a i s β : ℂ) * X' β (rr (p ^ ν) (transportIntegerVector p ν S.q (U.map (↑) * α) s)) := by
  haveI : NeZero (p ^ ν) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set Um : Mat (ZMod (p ^ ν)) (g + g) := U.map (↑) with hUm
  have hl : ∀ a b, ∃ l : ℤ, ∑ c, U b c * ((α c a).val : ℤ) =
      (((Um * α) b a).val : ℤ) + ((p ^ ν : ℕ) : ℤ) * l := by
    intro a b
    have hc : ((((Um * α) b a).val : ℤ) : ZMod (p ^ ν)) =
        ((∑ c, U b c * ((α c a).val : ℤ) : ℤ) : ZMod (p ^ ν)) := by
      push_cast
      simp [Matrix.mul_apply, hUm]
    obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hc
    exact ⟨l, by linarith⟩
  choose l hl using hl
  have hN : ((p ^ ν : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (p ^ ν))
  have hs : ∀ s : Fin ν × Fin (g + g) × Fin 5, rr (p ^ ν) (U *ᵥ transportIntegerVector p ν S.q α s) =
      rr (p ^ ν) (transportIntegerVector p ν S.q (Um * α) s) + zr (8 • ((S.q s.2.2 * p ^ (s.1 : ℕ)) • l s.2.1)) := by
    intro s
    funext b
    have hb : (U *ᵥ transportIntegerVector p ν S.q α s) b = transportIntegerVector p ν S.q (Um * α) s b +
        ((p ^ ν : ℕ) : ℤ) * (8 * (S.q s.2.2 * p ^ (s.1 : ℕ) * l s.2.1 b)) := by
      calc (U *ᵥ transportIntegerVector p ν S.q α s) b
          = 8 * S.q s.2.2 * (p : ℤ) ^ (s.1 : ℕ) * ∑ c, U b c * ((α c s.2.1).val : ℤ) := by
            simp only [Matrix.mulVec, dotProduct, transportIntegerVector, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hl]; simp only [transportIntegerVector]; ring
    rw [Pi.add_apply]
    simp only [rr, zr]
    rw [hb, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div, mul_div_cancel_left₀ _ hN]
    congr 1
  have hfac : ∀ s : Fin ν × Fin (g + g) × Fin 5,
      ∑ β, (S.a i s β : ℂ) * X' β (rr (p ^ ν) (U *ᵥ transportIntegerVector p ν S.q α s)) =
      ee (-(RealAlternatingForm (zr (8 • ((S.q s.2.2 * p ^ (s.1 : ℕ)) • l s.2.1)))
        (rr (p ^ ν) (transportIntegerVector p ν S.q (Um * α) s)) / 2)) *
      ∑ β, (S.a i s β : ℂ) * X' β (rr (p ^ ν) (transportIntegerVector p ν S.q (Um * α) s)) := by
    intro s
    rw [hs s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [quasiPeriodic_add_eight_smul hX]; ring
  have hM : ∀ s : Fin ν × Fin (g + g) × Fin 5, transportIntegerVector p ν S.q (Um * α) s =
      fun b => 8 * (S.q s.2.2 * p ^ (s.1 : ℕ)) * (((Um * α) b s.2.1).val : ℤ) := fun s => by
    funext b; simp only [transportIntegerVector]; ring
  have htR : ∑ k, (S.q k : ℝ) ^ 2 = (p : ℝ) ^ ν * t := by exact_mod_cast ht
  have hD : (p : ℝ) ^ ν ≠ 0 := by exact_mod_cast (NeZero.ne (p ^ ν))
  have hsum : ∑ s : Fin ν × Fin (g + g) × Fin 5, -(RealAlternatingForm (zr (8 • ((S.q s.2.2 * p ^ (s.1 : ℕ)) • l s.2.1)))
      (rr (p ^ ν) (transportIntegerVector p ν S.q (Um * α) s)) / 2) =
      ((-(∑ i : Fin ν, ∑ a : Fin (g + g), 32 * ((p : ℤ) ^ (i : ℕ)) ^ 2 *
        (l a ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ fun b => (((Um * α) b a).val : ℤ))) * t) : ℤ) : ℝ) := by
    simp only [hM, half_symplecticForm_eight_smul_ratVector, Fintype.sum_prod_type]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact sum_neg_five_squares_div S.q hD htR _ _
  rw [Finset.prod_congr rfl fun s _ => hfac s, Finset.prod_mul_distrib, prod_circleExp_eq_circleExp_sum, hsum,
    circleExp_intCast_eq_one, one_mul]

theorem tensor_eval_smul {R : Type} [CommRing R] (w : Ten R J n) (c : R) (M : Mat R n) :
    ev (c • w) M = c • ev w M := by
  funext I
  simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem carries_mul₂ {R : Type} [CommRing R] {ψ₀ ψ ψ' : T → Ten R J (g + g)}
    {α W : Mat R (g + g)} (hα : Carries j ψ₀ ψ α) (hW : Carries j ψ ψ' W) :
    Carries j ψ₀ ψ' (W * α) := by
  obtain ⟨c, hc, h1, h2⟩ := hα
  obtain ⟨c', hc', h1', h2'⟩ := hW
  refine ⟨c' * c, hc'.mul hc, ?_, fun t => ?_⟩
  · have e : (W * α)ᵀ * StandardAlternatingMatrix₂ R g * (W * α) = αᵀ * (Wᵀ * StandardAlternatingMatrix₂ R g * W) * α := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e, h1', Matrix.mul_smul, Matrix.smul_mul, h1, smul_smul]
  · rw [← ev_mul, h2', tensor_eval_smul, h2, smul_smul, mul_pow]

theorem exists_inverse_of_carries {R : Type} [CommRing R] {ψ ψ' : T → Ten R J (g + g)}
    {W : Mat R (g + g)} (hW : Carries j ψ ψ' W) : ∃ V, V * W = 1 ∧ W * V = 1 := by
  obtain ⟨c', hc', h1', -⟩ := hW
  have hVW : (-(((hc'.unit⁻¹ : Rˣ) : R) • (StandardAlternatingMatrix₂ R g * Wᵀ * StandardAlternatingMatrix₂ R g))) * W = 1 := by
    have e : StandardAlternatingMatrix₂ R g * Wᵀ * StandardAlternatingMatrix₂ R g * W = StandardAlternatingMatrix₂ R g * (Wᵀ * StandardAlternatingMatrix₂ R g * W) := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.neg_mul, Matrix.smul_mul, e, h1', Matrix.mul_smul, symplecticForm_mul_self, smul_smul,
      hc'.val_inv_mul, one_smul, neg_neg]
  exact ⟨_, hVW, mul_eq_one_comm.1 hVW⟩

theorem carries_inv {R : Type} [CommRing R] {ψ ψ' : T → Ten R J (g + g)}
    {W V : Mat R (g + g)} (hW : Carries j ψ ψ' W) (hWV : W * V = 1) : Carries j ψ' ψ V := by
  obtain ⟨c', hc', h1', h2'⟩ := hW
  refine ⟨↑hc'.unit⁻¹, Units.isUnit _, ?_, fun t => ?_⟩
  · calc Vᵀ * StandardAlternatingMatrix₂ R g * V = ((↑hc'.unit⁻¹ : R) * c') • (Vᵀ * StandardAlternatingMatrix₂ R g * V) := by
          rw [hc'.val_inv_mul, one_smul]
      _ = (↑hc'.unit⁻¹ : R) • (Vᵀ * (c' • StandardAlternatingMatrix₂ R g) * V) := by
          rw [mul_smul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (↑hc'.unit⁻¹ : R) • ((W * V)ᵀ * StandardAlternatingMatrix₂ R g * (W * V)) := by
          rw [← h1', Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWV, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · calc ev (ψ t) V = ((↑hc'.unit⁻¹ : R) ^ j * c' ^ j) • ev (ψ t) V := by
          rw [← mul_pow, hc'.val_inv_mul, one_pow, one_smul]
      _ = (↑hc'.unit⁻¹ : R) ^ j • ev (c' ^ j • ψ t) V := by rw [tensor_eval_smul, smul_smul]
      _ = _ := by rw [← h2', ev_mul, hWV, ev_one]

end MumfordTateTateForms
