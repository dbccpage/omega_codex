import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.LargePoints
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem rationalMapKeepsNearOrigin_holds (hG0 : G0) (hL0 : L0) (hL2 : L2) : RationalMapKeepsNearOrigin := by
  intro l κ B _ _ _ a hl hl2 hch hκac hFb hUl hBac hOk haq δ hδ ρ hρ0 hρ1 p hp
  have _f : Fact l.Prime := ⟨hl⟩
  have _c := hch
  have _u : IsUltrametricDist B := hUl.1
  have _cB : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have _a := hBac
  let T : Subring B := (algebraMap κ B).range
  have hT : ∀ c ∈ T, c ≠ 0 → ‖c‖ = 1 := by
    rintro c ⟨c0, rfl⟩ hc
    obtain ⟨N, hN, hcN⟩ := exists_pow_eq_self_of_isIntegral c0 (hFb c0)
    exact norm_eq_one_of_pow_eq_self _ hc N hN (by rw [← map_pow, hcN])
  have htT : (algebraMap κ B a) ∈ T := ⟨a, rfl⟩
  have hinj := (algebraMap κ B).injective
  have ht1 : ‖(algebraMap κ B a)‖ = 1 := hT _ htT (fun h => hOk.2.1 ((map_eq_zero_iff _ hinj).1 h))
  have ht2 : ‖(algebraMap κ B a) - 1‖ = 1 := hT _ (sub_mem htT (one_mem _)) (by
    rw [← map_one (algebraMap κ B), ← map_sub]; intro h
    exact sub_ne_zero.2 hOk.2.2 ((map_eq_zero_iff _ hinj).1 h))
  have h2n : ‖(2 : B)‖ = 1 := norm_two_eq_one_of_charP hl2
  have h20 : (2 : B) ≠ 0 := fun h => by rw [h, norm_zero] at h2n; exact zero_ne_one h2n
  have ht0 : (algebraMap κ B a) ≠ 0 := fun h => by rw [h, norm_zero] at ht1; exact zero_ne_one ht1
  have ht1' : (algebraMap κ B a) ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at ht2; exact zero_ne_one ht2
  have htle : ‖(algebraMap κ B a)‖ ≤ 1 := ht1.le
  obtain ⟨D, hW⟩ := hG0 B (algebraMap κ B a) inferInstance (by simp) htle
  obtain ⟨K, nK, ⟨L⟩⟩ := hL0 0 B hUl
  obtain ⟨C, -, hCι⟩ := hL2 0 B B K D L (RingHom.id B) (fun c => le_rfl)
  have hCt : C.ι (algebraMap κ B a) = (algebraMap κ B a) := by rw [hCι]; rfl
  have key : ∀ s : B, C.ι (algebraMap κ B a) = s → ‖s‖ = 1 → ‖s - 1‖ = 1 → ∀ d : ℝ, 0 ≤ d → ∀ R ∈ NearOriginSubgroup s d, R ≠ 0 →
      ∃ X Y, HasAffineCoordinates₂ R X Y ∧ 1 < ‖X‖ ∧ ‖X‖ ≤ d * ‖Y‖ := by
    rintro s rfl h1 h1'; exact (exists_classToPoint_and_nearOrigin_coords C (algebraMap κ B a) hW hBac h2n h1 h1').2
  have hchar := key (algebraMap κ B a) hCt ht1 ht2
  rcases hδ with hδ0 | ⟨P3, hP3c, hev⟩
  · subst hδ0; exact zero_mem _
  have hcT : ∀ i d, (P3 i).coeff d ∈ T := fun i d => hP3c i d
  choose A Bq hA hB hAB using fun i => exists_eval_eq_add_mul_on_legendre (P3 i) (hcT i) htT
  set Bad : Set (Pt (algebraMap κ B a)) := {P | ¬ ∀ x y, HasAffineCoordinates₂ P x y → MvPolynomial.eval ![x, y] (P3 2) ≠ 0 ∧
    HasAffineCoordinates₂ (δ P) (MvPolynomial.eval ![x, y] (P3 0) / MvPolynomial.eval ![x, y] (P3 2))
      (MvPolynomial.eval ![x, y] (P3 1) / MvPolynomial.eval ![x, y] (P3 2))} with hBaddef
  have hBad : Bad.Finite := Filter.eventually_cofinite.1 hev
  have rd : ∀ P ∉ Bad, ∀ x y, HasAffineCoordinates₂ P x y → (A 2).eval x + y * (Bq 2).eval x ≠ 0 ∧
      HasAffineCoordinates₂ (δ P) (((A 0).eval x + y * (Bq 0).eval x) / ((A 2).eval x + y * (Bq 2).eval x))
        (((A 1).eval x + y * (Bq 1).eval x) / ((A 2).eval x + y * (Bq 2).eval x)) := by
    intro P hP x y hco
    have hP' := not_not.1 hP
    obtain ⟨h1, h2⟩ := hP' x y hco
    have e := fun i => hAB i x y (legendre_equation_of_coords₂ hco)
    rw [e 0, e 1, e 2] at h2; rw [e 2] at h1
    exact ⟨h1, h2⟩
  have hX := ratio_pole_or_near_constant hT (hA 0) (hB 0) (hA 2) (hB 2) htle
  have hY := ratio_pole_or_near_constant hT (hA 1) (hB 1) (hA 2) (hB 2) htle
  have core : ∀ (q : Pt (algebraMap κ B a)) (x y : B), HasAffineCoordinates₂ q x y → 1 < ‖x‖ → 1 ≤ ρ ^ 2 * ‖x‖ → δ q ∈ NearOriginSubgroup (algebraMap κ B a) ρ := by
    intro q x y hq hx hr
    obtain ⟨f, hfi, hf⟩ := exists_injective_points_norm_le h20 ht0 ht1' hx
    choose fx fy hfc hfx using hf
    have hfU : ∀ n, 1 < ‖fx n‖ := fun n => lt_of_lt_of_le hx (hfx n)
    have hfr : ∀ n, 1 ≤ ρ ^ 2 * ‖fx n‖ := fun n =>
      le_trans hr (mul_le_mul_of_nonneg_left (hfx n) (by positivity))
    obtain ⟨n1, hn1⟩ := exists_not_mem_finite_of_injective hfi hBad
    obtain ⟨hne1, hco1⟩ := rd _ hn1 _ _ (hfc n1)
    have hcv1 := legendre_equation_of_coords₂ (hfc n1)
    rcases hX with ⟨m0, hm0, hX0⟩ | ⟨c0, hc0, hX0⟩
    · have e1 := hX0 _ _ hcv1 (hfU n1) hne1
      have hσ := hfU n1
      have hXbig : 1 < ‖((A 0).eval (fx n1) + fy n1 * (Bq 0).eval (fx n1)) /
          ((A 2).eval (fx n1) + fy n1 * (Bq 2).eval (fx n1))‖ := by
        apply lt_of_sq_lt_sq_of_nonneg zero_le_one (norm_nonneg _)
        rw [e1, one_pow]; exact one_lt_pow₀ hσ (by omega)
      have hy3 := norm_sq_eq_norm_cube_on_legendre htle (legendre_equation_of_coords₂ hco1) hXbig
      obtain ⟨m1, -, hY0⟩ : ∃ m1 : ℕ, 1 ≤ m1 ∧ ∀ x y : B, y ^ 2 = x * (x - 1) * (x - (algebraMap κ B a)) → 1 < ‖x‖ →
          (A 2).eval x + y * (Bq 2).eval x ≠ 0 →
          ‖((A 1).eval x + y * (Bq 1).eval x) / ((A 2).eval x + y * (Bq 2).eval x)‖ ^ 2 = ‖x‖ ^ m1 := by
        rcases hY with h | ⟨c1, hc1, hY1⟩
        · exact h
        · exfalso
          have hle := norm_le_one_of_norm_sub_lt_one (hY1 _ _ hcv1 (hfU n1) hne1) hc1
          have : 1 < ‖((A 0).eval (fx n1) + fy n1 * (Bq 0).eval (fx n1)) /
              ((A 2).eval (fx n1) + fy n1 * (Bq 2).eval (fx n1))‖ ^ 3 := one_lt_pow₀ hXbig (by norm_num)
          rw [← hy3] at this
          nlinarith [norm_nonneg (((A 1).eval (fx n1) + fy n1 * (Bq 1).eval (fx n1)) /
              ((A 2).eval (fx n1) + fy n1 * (Bq 2).eval (fx n1)))]
      have e2 := hY0 _ _ hcv1 (hfU n1) hne1
      have hm : 2 * m1 = 3 * m0 := by
        have h0 : (0 : ℝ) < ‖fx n1‖ := lt_trans zero_lt_one hσ
        apply (pow_right_inj₀ h0 (ne_of_gt hσ)).1
        rw [pow_mul', pow_mul', ← e1, ← e2, hy3]; ring
      have hm0e : 2 ≤ m0 := by omega
      have goodcase : ∀ P ∉ Bad, ∀ x y : B, HasAffineCoordinates₂ P x y → 1 < ‖x‖ → 1 ≤ ρ ^ 2 * ‖x‖ → δ P ∈ NearOriginSubgroup (algebraMap κ B a) ρ := by
        intro P hP x y hco hx1 hr1
        obtain ⟨hne, hcoP⟩ := rd P hP x y hco
        have e := hX0 _ _ (legendre_equation_of_coords₂ hco) hx1 hne
        set X := ((A 0).eval x + y * (Bq 0).eval x) / ((A 2).eval x + y * (Bq 2).eval x)
        have hXx : ‖x‖ ≤ ‖X‖ := by
          have : ‖x‖ ^ 2 ≤ ‖X‖ ^ 2 := by rw [e]; exact pow_le_pow_right₀ hx1.le hm0e
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
        exact mem_nearOriginSubgroup_of_one_lt_norm₂ htle hρ0.le hcoP (lt_of_lt_of_le hx1 hXx)
          (le_trans hr1 (mul_le_mul_of_nonneg_left hXx (by positivity)))
      by_cases hqB : q ∈ Bad
      · have hfin : (Bad ∪ ((q + ·) ⁻¹' Bad) ∪ {-q}).Finite :=
          (hBad.union (hBad.preimage (add_right_injective q).injOn)).union (Set.finite_singleton _)
        obtain ⟨n2, hn2⟩ := exists_not_mem_finite_of_injective hfi hfin
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, not_or] at hn2
        obtain ⟨⟨hr2, hqr⟩, hneg⟩ := hn2
        have hqE : q ∈ NearOriginSubgroup (algebraMap κ B a) ρ := mem_nearOriginSubgroup_of_one_lt_norm₂ htle hρ0.le hq hx hr
        have hrE : f n2 ∈ NearOriginSubgroup (algebraMap κ B a) ρ := mem_nearOriginSubgroup_of_one_lt_norm₂ htle hρ0.le (hfc n2) (hfU n2) (hfr n2)
        have hsum : q + f n2 ≠ 0 := fun h => hneg (eq_neg_of_add_eq_zero_right h)
        obtain ⟨X, Y, hcoS, hX1, hXY⟩ := hchar ρ hρ0.le _ (add_mem hqE hrE) hsum
        have h1 := goodcase _ hqr X Y hcoS hX1 (one_le_sq_mul_norm_of_norm_le htle hcoS hX1 hXY)
        have h2 := goodcase _ hr2 _ _ (hfc n2) (hfU n2) (hfr n2)
        have e : δ q = δ (q + f n2) - δ (f n2) := by rw [map_add]; abel
        rw [e]; exact sub_mem h1 h2
      · exact goodcase q hqB x y hq hx hr
    · exfalso
      obtain ⟨c1, hc1, hY1⟩ : ∃ c1 : B, ‖c1‖ ≤ 1 ∧ ∀ x y : B, y ^ 2 = x * (x - 1) * (x - (algebraMap κ B a)) → 1 < ‖x‖ →
          (A 2).eval x + y * (Bq 2).eval x ≠ 0 →
          ‖((A 1).eval x + y * (Bq 1).eval x) / ((A 2).eval x + y * (Bq 2).eval x) - c1‖ < 1 := by
        rcases hY with ⟨m1, hm1, hY0⟩ | h
        · exfalso
          have hXle := norm_le_one_of_norm_sub_lt_one (hX0 _ _ hcv1 (hfU n1) hne1) hc0
          have e2 := hY0 _ _ hcv1 (hfU n1) hne1
          have hcub := norm_legendre_cubic_le_one htle hXle
          rw [← legendre_equation_of_coords₂ hco1, norm_pow, e2] at hcub
          have : 1 < ‖fx n1‖ ^ m1 := one_lt_pow₀ (hfU n1) (by omega)
          linarith
        · exact h
      have hfin : (Bad ∪ {f n1} ∪ ((f n1 - ·) ⁻¹' Bad)).Finite :=
        (hBad.union (Set.finite_singleton _)).union (hBad.preimage (sub_right_injective).injOn)
      obtain ⟨n2, hn2⟩ := exists_not_mem_finite_of_injective hfi hfin
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, not_or] at hn2
      obtain ⟨⟨hq2, hneq⟩, hp'B⟩ := hn2
      have h1E : f n1 ∈ NearOriginSubgroup (algebraMap κ B a) 1 := mem_nearOriginSubgroup_of_one_lt_norm₂ htle zero_le_one (hfc n1) (hfU n1) (by rw [one_pow, one_mul]; exact (hfU n1).le)
      have h2E : f n2 ∈ NearOriginSubgroup (algebraMap κ B a) 1 := mem_nearOriginSubgroup_of_one_lt_norm₂ htle zero_le_one (hfc n2) (hfU n2) (by rw [one_pow, one_mul]; exact (hfU n2).le)
      have hp'0 : f n1 - f n2 ≠ 0 := sub_ne_zero.2 (Ne.symm hneq)
      obtain ⟨x', y', hco', hx'⟩ := one_lt_norm_x_of_mem_nearOriginSubgroup h2n ht1 ht2 (sub_mem h1E h2E) hp'0
      obtain ⟨hne', hcoδ'⟩ := rd _ hp'B _ _ hco'
      obtain ⟨hneq2, hcoq⟩ := rd _ hq2 _ _ (hfc n2)
      have hcv' := legendre_equation_of_coords₂ hco'
      have hcv2 := legendre_equation_of_coords₂ (hfc n2)
      have a1 := hX0 _ _ hcv1 (hfU n1) hne1
      have a2 := hX0 _ _ hcv' hx' hne'
      have b1 := hY1 _ _ hcv1 (hfU n1) hne1
      have b2 := hY1 _ _ hcv' hx' hne'
      have aq := hX0 _ _ hcv2 (hfU n2) hneq2
      set X1 := ((A 0).eval (fx n1) + fy n1 * (Bq 0).eval (fx n1)) / ((A 2).eval (fx n1) + fy n1 * (Bq 2).eval (fx n1))
      set X2 := ((A 0).eval x' + y' * (Bq 0).eval x') / ((A 2).eval x' + y' * (Bq 2).eval x')
      set Y1 := ((A 1).eval (fx n1) + fy n1 * (Bq 1).eval (fx n1)) / ((A 2).eval (fx n1) + fy n1 * (Bq 2).eval (fx n1))
      set Y2 := ((A 1).eval x' + y' * (Bq 1).eval x') / ((A 2).eval x' + y' * (Bq 2).eval x')
      set Xq := ((A 0).eval (fx n2) + fy n2 * (Bq 0).eval (fx n2)) / ((A 2).eval (fx n2) + fy n2 * (Bq 2).eval (fx n2))
      set d := max (max ‖X1 - c0‖ ‖X2 - c0‖) (max ‖Y1 - c1‖ ‖Y2 - c1‖)
      have hd : d < 1 := max_lt (max_lt a1 a2) (max_lt b1 b2)
      have hdx : ‖X1 - X2‖ ≤ d := by
        have e : X1 - X2 = (X1 - c0) - (X2 - c0) := by ring
        rw [e]; exact (norm_sub_le_max_of_ultrametric₂ _ _).trans (le_trans (le_refl _) (le_max_left _ _))
      have hdy : ‖Y1 - Y2‖ ≤ d := by
        have e : Y1 - Y2 = (Y1 - c1) - (Y2 - c1) := by ring
        rw [e]; exact (norm_sub_le_max_of_ultrametric₂ _ _).trans (le_max_right _ _)
      have hyp338 := norm_le_one_of_norm_sub_lt_one a1 hc0
      have e : δ (f n1) - δ (f n1 - f n2) = δ (f n2) := by rw [← map_sub, sub_sub_cancel]
      rcases sub_eq_zero_or_exists_co_norm_le h2n ht1 ht2 hd hco1 hcoδ' hyp338 hdx hdy with h0 | ⟨X, Y, hXY, hX, -⟩
      · rw [e] at h0; exact point_ne_zero_of_coordinates hcoq h0
      · rw [e] at hXY
        have := (coords_unique₂ hXY hcoq).1
        rw [this] at hX
        exact absurd (norm_le_one_of_norm_sub_lt_one aq hc0) (not_le.2 hX)
  induction hp using AddSubgroup.closure_induction with
  | mem q hq =>
    by_cases h0 : q = 0
    · rw [h0, map_zero]; exact zero_mem _
    · obtain ⟨x, y, h⟩ : ∃ x y, HasAffineCoordinates₂ q x y := by
        rcases q with _ | ⟨x, y, h⟩
        · exact absurd rfl h0
        · exact ⟨x, y, h, rfl⟩
      obtain ⟨hx, hxy⟩ := hq x y h
      exact core q x y h hx (one_le_sq_mul_norm_of_norm_le htle h hx hxy)
  | zero => rw [map_zero]; exact zero_mem _
  | add q r _ _ hq hr => rw [map_add]; exact add_mem hq hr
  | neg q _ hq => rw [map_neg]; exact neg_mem hq

theorem cover_over_tilt_holds (hG0 : G0) (hG1 : G1) (hC1 : C1) (hM0 : M0) (hL0 : L0) (hL2 : L2) (hW2 : W2) (hN1 : N1)
    (hN4 : N4) (hG2 : G2) (hT2 : T2) : G3 :=
  cover_over_tilt_of_rationalMapKeepsNearOrigin hG0 hG1 hC1 hM0 hL0 hL2 hW2 hN1 hN4 hG2 hT2 (rationalMapKeepsNearOrigin_holds hG0 hL0 hL2)

end PadicSections.G.LocalCurveModels
