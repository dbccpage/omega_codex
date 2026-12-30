import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ParameterInequalities
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

section gam
variable {k : Fld} [NumberField k] [IsCMField k]

theorem Qp_le_pow_of_card_le (P : InfinitePlace k → Multiset (ℤ × ℂ)) (s : ℂ) (Y : ℝ) (hY0 : 0 ≤ Y)
    (hk : ∀ w, ∀ c ∈ P w, |(c.1 : ℝ)| ≤ Y) (hu : ∀ w, ∀ c ∈ P w, ‖s + c.2‖ ≤ Y) (hs : ‖s‖ ≤ Y) (R : ℕ)
    (hcard : ∀ w, Multiset.card (P w) ≤ R) :
    ArchimedeanParameterProduct P ≤ (9 * (1 + Y) ^ 2) ^ (R * Fintype.card (InfinitePlace k)) := by
  have hB : (1 : ℝ) ≤ 9 * (1 + Y) ^ 2 := by nlinarith
  unfold ArchimedeanParameterProduct
  calc ∏ w, ((P w).map fun c => (1 + ‖c.2 + (c.1 : ℂ) / 2‖) * (1 + ‖c.2 - (c.1 : ℂ) / 2‖)).prod
      ≤ ∏ _w : InfinitePlace k, (9 * (1 + Y) ^ 2) ^ R := by
        apply Finset.prod_le_prod₀
        · intro w _; exact mprod_nonneg _ _ (fun c _ => by positivity)
        intro w _
        refine (mprod_le_pow _ _ _ (fun c _ => by positivity) ?_).trans (pow_le_pow_right₀ hB (hcard w))
        intro c hc
        have h1 : ‖(c.1 : ℂ) / 2‖ = |(c.1 : ℝ)| / 2 := by rw [norm_div, Complex.norm_intCast]; norm_num
        have h2 : ‖c.2‖ ≤ 2 * Y := by
          calc ‖c.2‖ = ‖(s + c.2) - s‖ := by ring_nf
            _ ≤ ‖s + c.2‖ + ‖s‖ := norm_sub_le _ _
            _ ≤ 2 * Y := by linarith [hu w c hc]
        have h3 : ‖c.2 + (c.1 : ℂ) / 2‖ ≤ 3 * Y := by
          calc _ ≤ ‖c.2‖ + ‖(c.1 : ℂ) / 2‖ := norm_add_le _ _
            _ ≤ 3 * Y := by rw [h1]; linarith [hk w c hc]
        have h4 : ‖c.2 - (c.1 : ℂ) / 2‖ ≤ 3 * Y := by
          calc _ ≤ ‖c.2‖ + ‖(c.1 : ℂ) / 2‖ := norm_sub_le _ _
            _ ≤ 3 * Y := by rw [h1]; linarith [hk w c hc]
        have h5 : 0 ≤ ‖c.2 + (c.1 : ℂ) / 2‖ := norm_nonneg _
        have h6 : 0 ≤ ‖c.2 - (c.1 : ℂ) / 2‖ := norm_nonneg _
        nlinarith
    _ = (9 * (1 + Y) ^ 2) ^ (R * Fintype.card (InfinitePlace k)) := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

end gam

theorem rpow_neg_two_mul_le_mul_rpow (Y X : ℝ) (L n₀ N : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (htN : 2 * t ≤ N) (hY : 0 ≤ Y) (hX1 : 1 ≤ X)
    (hX : X ≤ 9 ^ n₀ * (1 + Y) ^ (2 * n₀ + 2)) :
    ((1 + Y) / (4 * L + 4)) ^ (-(2 * t)) ≤
      (4 * L + 4) ^ N * 9 ^ (n₀ * N) * X ^ (-(1 / ((n₀ : ℝ) + 1) * t)) := by
  have hY1 : (1 : ℝ) ≤ 1 + Y := by linarith
  have hD : (1 : ℝ) ≤ 4 * L + 4 := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have hn : (0 : ℝ) < (n₀ : ℝ) + 1 := by positivity
  set κ : ℝ := 1 / ((n₀ : ℝ) + 1) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hn]; have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _; linarith
  have e1 : ((1 + Y) / (4 * L + 4)) ^ (-(2 * t)) = (1 + Y) ^ (-(2 * t)) * (4 * L + 4) ^ (2 * t) := by
    rw [Real.div_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith : (0 : ℝ) ≤ 4 * L + 4), div_inv_eq_mul]
  have e2 : ((4 : ℝ) * L + 4) ^ (2 * t) ≤ (4 * L + 4) ^ N := by
    calc ((4 : ℝ) * L + 4) ^ (2 * t) ≤ (4 * L + 4) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hD htN
      _ = _ := Real.rpow_natCast _ _
  have hB : (0 : ℝ) < 9 ^ n₀ * (1 + Y) ^ (2 * n₀ + 2) := by positivity
  have h3 := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < X) hX (by nlinarith : -(κ * t) ≤ 0)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h3
  have e4 : (((1 + Y) ^ (2 * n₀ + 2) : ℝ)) ^ (-(κ * t)) = (1 + Y) ^ (-(2 * t)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    rw [hκ]; push_cast; field_simp
  have e5 : ((9 : ℝ) ^ n₀) ^ (-(κ * t)) = ((9 : ℝ) ^ ((n₀ : ℝ) * (κ * t)))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_neg, Real.rpow_neg (by norm_num)]
  rw [e4, e5] at h3
  have h9 : (0 : ℝ) < (9 : ℝ) ^ ((n₀ : ℝ) * (κ * t)) := by positivity
  have h3' : (1 + Y) ^ (-(2 * t)) ≤ (9 : ℝ) ^ ((n₀ : ℝ) * (κ * t)) * X ^ (-(κ * t)) := by
    rw [inv_mul_le_iff₀ h9] at h3; linarith
  have e6 : (9 : ℝ) ^ ((n₀ : ℝ) * (κ * t)) ≤ 9 ^ (n₀ * N) := by
    calc (9 : ℝ) ^ ((n₀ : ℝ) * (κ * t)) ≤ (9 : ℝ) ^ (((n₀ * N : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have : κ * t ≤ N := by nlinarith
          have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
          nlinarith
      _ = _ := Real.rpow_natCast _ _
  have hXp : 0 ≤ X ^ (-(κ * t)) := by positivity
  have hYp : 0 ≤ (1 + Y) ^ (-(2 * t)) := by positivity
  rw [e1]
  calc (1 + Y) ^ (-(2 * t)) * (4 * L + 4) ^ (2 * t) ≤ ((9 : ℝ) ^ (n₀ * N) * X ^ (-(κ * t))) * (4 * L + 4) ^ N := by
        apply mul_le_mul (h3'.trans (mul_le_mul_of_nonneg_right e6 hXp)) e2 (by positivity) (by positivity)
    _ = _ := by ring

section gam2
variable {k : Fld} [NumberField k] [IsCMField k]

theorem one_le_Qp (P : InfinitePlace k → Multiset (ℤ × ℂ)) : 1 ≤ ArchimedeanParameterProduct P := by
  unfold ArchimedeanParameterProduct
  apply Finset.prod_induction _ (fun y : ℝ => 1 ≤ y) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
  intro w _
  apply Multiset.prod_induction (fun y : ℝ => 1 ≤ y) _ (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
  intro y hy
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hy
  exact one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg (c.2 + (c.1 : ℂ) / 2)])
    (by linarith [norm_nonneg (c.2 - (c.1 : ℂ) / 2)])

theorem gam_final (hstir : ArtinGalois.AutomorphicAnalyticInputs.StirlingGammaRatioBound) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (Tw : Tower2 k) (R : ℕ) :
    ∃ K : ℝ, ∀ (P : InfinitePlace k → Multiset (ℤ × ℂ)) (s : ℂ),
      (∀ w, ∀ c ∈ P w, |c.2.re| ≤ 1 / 2 - θ) → (∀ w, (P w).map (fun c => (c.1, -star c.2)) = P w) →
      (∀ w, Multiset.card (P w) ≤ R) → ((Finset.univ.val.bind P).map Prod.snd).sum = 0 →
      Finset.univ.val.bind P ≠ 0 → 0 ≤ s.re → s.re ≤ θ / 2 →
      ‖gamInf Tw P s‖ ≤ K * (ArchimedeanParameterProduct P * (1 + ‖s‖)) ^
        (-(1 / (((R * Fintype.card (InfinitePlace k) : ℕ) : ℝ) + 1) * ((Tw.N : ℝ) * s.re))) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hstir (2 / θ) (by positivity)
  obtain ⟨L, hL⟩ := weight_bound Tw
  set n₀ : ℕ := R * Fintype.card (InfinitePlace k) with hn₀
  set C1 : ℝ := max 1 (C * (2 * Real.pi)) with hC1
  refine ⟨C1 ^ (Tw.N * n₀) * ((4 * L + 4) ^ Tw.N * 9 ^ (n₀ * Tw.N)), ?_⟩
  intro P s hP1 hP2 hcard hsum hne hs0 hs1
  have hup := gam_upper θ hθ hθ1 C hC0 (fun z d h1 h2 h3 => (hC z d h1 h2 h3).1) Tw P hP1 hP2 s hs0 hs1
  obtain ⟨cs, hcsS, hmax⟩ := Multiset.exists_max_image (ParameterMaxNorm s) hne
  obtain ⟨ws, -, hcsP⟩ := Multiset.mem_bind.mp hcsS
  have hY0 : 0 ≤ ParameterMaxNorm s cs := le_max_of_le_left (abs_nonneg _)
  have hall : ∀ w, ∀ c ∈ P w, ParameterMaxNorm s c ≤ ParameterMaxNorm s cs := fun w c hc =>
    hmax c (Multiset.mem_bind.mpr ⟨w, Finset.mem_univ _, hc⟩)
  have hsY : ‖s‖ ≤ ParameterMaxNorm s cs := s_le_max _ hne hsum s _ (fun c hc => by
    obtain ⟨w, -, hw⟩ := Multiset.mem_bind.mp hc
    exact (le_max_right _ _).trans (hall w c hw))
  have hQ := Qp_le_pow_of_card_le P s (ParameterMaxNorm s cs) hY0 (fun w c hc => (le_max_left _ _).trans (hall w c hc))
    (fun w c hc => (le_max_right _ _).trans (hall w c hc)) hsY R hcard
  have hσ2 : 2 * s.re ≤ 1 := by linarith
  have hf0 : ∀ x : ℤ × ℤ × ℂ, 0 ≤ (1 + ‖gammaNumeratorArgument s x‖) ^ (-(2 * s.re)) := fun x => by positivity
  have hf1 : ∀ x : ℤ × ℤ × ℂ, (1 + ‖gammaNumeratorArgument s x‖) ^ (-(2 * s.re)) ≤ 1 := fun x =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (gammaNumeratorArgument s x)]) (by linarith)
  have hc0 : 0 ≤ C * (2 * Real.pi) ^ (2 * s.re) := by positivity
  have hc0C1 : C * (2 * Real.pi) ^ (2 * s.re) ≤ C1 := by
    have : (2 * Real.pi) ^ (2 * s.re) ≤ 2 * Real.pi := by
      calc (2 * Real.pi) ^ (2 * s.re) ≤ (2 * Real.pi) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hσ2
        _ = 2 * Real.pi := Real.rpow_one _
    exact (mul_le_mul_of_nonneg_left this hC0.le).trans (le_max_right _ _)
  have hA : ‖gamInf Tw P s‖ ≤ (∏ w : InfinitePlace k, (C * (2 * Real.pi) ^ (2 * s.re)) ^
      Multiset.card (Tw.l w.embedding ×ˢ P w)) *
      ∏ w : InfinitePlace k, ((Tw.l w.embedding ×ˢ P w).map fun x => (1 + ‖gammaNumeratorArgument s x‖) ^ (-(2 * s.re))).prod := by
    rw [← Finset.prod_mul_distrib]
    refine hup.trans (le_of_eq ?_)
    apply Finset.prod_congr rfl; intro w _
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  have hcardM : ∀ w : InfinitePlace k, Multiset.card (Tw.l w.embedding ×ˢ P w) ≤ Tw.N * R := by
    intro w; rw [Multiset.card_product, Tw.card]; exact Nat.mul_le_mul_left _ (hcard w)
  have hA1 : (∏ w : InfinitePlace k, (C * (2 * Real.pi) ^ (2 * s.re)) ^ Multiset.card (Tw.l w.embedding ×ˢ P w)) ≤
      C1 ^ (Tw.N * n₀) := by
    calc _ ≤ ∏ _w : InfinitePlace k, C1 ^ (Tw.N * R) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun w _ =>
            (pow_le_pow_left₀ hc0 hc0C1 _).trans (pow_le_pow_right₀ (le_max_left _ _) (hcardM w)))
      _ = C1 ^ (Tw.N * n₀) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, hn₀, mul_assoc]
  set b : ℝ := ((1 + ParameterMaxNorm s cs) / (4 * L + 4)) ^ (-(2 * s.re)) with hb
  have hA2 : ∏ w : InfinitePlace k, ((Tw.l w.embedding ×ˢ P w).map fun x => (1 + ‖gammaNumeratorArgument s x‖) ^ (-(2 * s.re))).prod ≤
      b ^ Tw.N := by
    refine (prod_le_single_of_le_one (fun w : InfinitePlace k => ((Tw.l w.embedding ×ˢ P w).map fun x =>
      (1 + ‖gammaNumeratorArgument s x‖) ^ (-(2 * s.re))).prod) ws (fun w => mprod_nonneg _ _ (fun x _ => hf0 x))
      (fun w => mprod_le_one _ _ (fun x _ => hf0 x) (fun x _ => hf1 x))).trans ?_
    refine (prod_map_product_le_prod_map_of_mem (Tw.l ws.embedding) (P ws) cs hcsP (fun x => (1 + ‖gammaNumeratorArgument s x‖) ^ (-(2 * s.re))) hf0 hf1).trans ?_
    rw [← Tw.card ws.embedding]
    apply mprod_le_pow _ _ _ (fun x _ => hf0 _)
    intro l hl
    have hfl := factor_lower θ hθ hθ1 L s (l, cs) (hL ws l hl) (hP1 ws cs hcsP) hs0 hs1
    have hD : (0 : ℝ) < 4 * L + 4 := by positivity
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    rw [div_le_iff₀ hD]; unfold ParameterMaxNorm; linarith
  have hX1 : 1 ≤ ArchimedeanParameterProduct P * (1 + ‖s‖) := one_le_mul_of_one_le_of_one_le (one_le_Qp P) (by linarith [norm_nonneg s])
  have hX : ArchimedeanParameterProduct P * (1 + ‖s‖) ≤ 9 ^ n₀ * (1 + ParameterMaxNorm s cs) ^ (2 * n₀ + 2) := by
    have h1 : (9 * (1 + ParameterMaxNorm s cs) ^ 2) ^ n₀ = 9 ^ n₀ * (1 + ParameterMaxNorm s cs) ^ (2 * n₀) := by rw [mul_pow, ← pow_mul]
    have h2 : 1 + ‖s‖ ≤ (1 + ParameterMaxNorm s cs) ^ 2 := by nlinarith
    calc ArchimedeanParameterProduct P * (1 + ‖s‖) ≤ (9 * (1 + ParameterMaxNorm s cs) ^ 2) ^ n₀ * (1 + ParameterMaxNorm s cs) ^ 2 :=
          mul_le_mul hQ h2 (by positivity) (by positivity)
      _ = 9 ^ n₀ * (1 + ParameterMaxNorm s cs) ^ (2 * n₀ + 2) := by rw [h1, pow_add]; ring
  have hB := rpow_neg_two_mul_le_mul_rpow (ParameterMaxNorm s cs) (ArchimedeanParameterProduct P * (1 + ‖s‖)) L n₀ Tw.N (s.re * Tw.N) (by positivity) (by nlinarith) hY0 hX1 hX
  have hbN : b ^ Tw.N = ((1 + ParameterMaxNorm s cs) / (4 * L + 4)) ^ (-(2 * (s.re * Tw.N))) := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  rw [← hbN] at hB
  calc ‖gamInf Tw P s‖ ≤ C1 ^ (Tw.N * n₀) * b ^ Tw.N :=
        hA.trans (mul_le_mul hA1 hA2 (Finset.prod_nonneg fun w _ => mprod_nonneg _ _ (fun x _ => hf0 x)) (by positivity))
    _ ≤ C1 ^ (Tw.N * n₀) * ((4 * L + 4) ^ Tw.N * 9 ^ (n₀ * Tw.N) *
          (ArchimedeanParameterProduct P * (1 + ‖s‖)) ^ (-(1 / ((n₀ : ℝ) + 1) * (s.re * Tw.N)))) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring_nf
end gam2
end ArtinGaloisProofs.a12_wt
