import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Lemmas
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers
abbrev CfK (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) : Type :=
  Σ m : Fin (r + 1), {π : Fin m → ArtinGalois.PW.Form k // ∑ a, (π a).out.1.n = r}
def SliceMeasureToConfigurations : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
  (w : RamanujanSelberg.G k r → ℂ) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ), 0 < r → Z.Unr Sg → Z.IsWhittakerSpectralMeasure Sg w ν d →
  ∃ Λ : ConfigurationMeasure k, (∀ (m : ℕ) (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F →
      (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ t, F t * Λ.d π t ∂Λ.ν π) ∧
    HasSum (fun c : CfK k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1) (∫ x, d x ∂ν) ∧
    ∑' c : CfK k r, Λ.ν c.2.1 Set.univ ≤ (r.factorial : ENNReal) * ν Set.univ
def Glue : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) {ι : Type} (Λt : ι → ConfigurationMeasure k) (E : ι → ℂ) (Et : ℂ),
  (∀ t, HasSum (fun c : CfK k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ s, (Λt t).d c.2.1 s ∂(Λt t).ν c.2.1) (E t)) →
  HasSum E Et → ∑' t, ∑' c : CfK k r, (Λt t).ν c.2.1 Set.univ < ⊤ →
  ∃ Λ : ConfigurationMeasure k, (∀ (m : ℕ) (π : Fin m → ArtinGalois.PW.Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F →
      (∃ B, ∀ s, ‖F s‖ ≤ B) → HasSum (fun t => ∫ s, F s * (Λt t).d π s ∂(Λt t).ν π) (∫ s, F s * Λ.d π s ∂Λ.ν π)) ∧
    HasSum (fun c : CfK k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ s, Λ.d c.2.1 s ∂Λ.ν c.2.1) Et ∧
    ∑' c : CfK k r, Λ.ν c.2.1 Set.univ ≤ ∑' t, ∑' c : CfK k r, (Λt t).ν c.2.1 Set.univ
def ZeroSl : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), 0 < r →
  ∃ Sg : Finset (RamanujanSelberg.Pl k), Z.Unr Sg ∧ Z.InPoincareClosure Sg (Z.P 0) ∧ Z.IsWhittakerSpectralMeasure Sg (Z.P 0) 0 0
def DyadicSumOverSlices : Prop := ∀ {ι : Type} (P : ι → Prop) (Q : ι → ℝ) (a : ι → ENNReal) (A Lv y O M : ℝ), 0 < y → 1 ≤ Lv → 0 ≤ O →
  0 ≤ A → 2 * O + 1 ≤ M → (∀ i, a i ≠ 0 → P i) →
  (∀ i, P i → y⁻¹ ≤ Q i ∧ a i ≤ ENNReal.ofReal (A * (Lv * max 1 (Q i)) ^ O * Q i ^ (-M))) →
  (∀ x ≥ (1 : ℝ), {i | P i ∧ Q i ≤ x}.Finite ∧ ({i | P i ∧ Q i ≤ x}.ncard : ℝ) ≤ A * (Lv * x) ^ O) →
  ∑' i, a i ≤ ENNReal.ofReal (2 ^ (2 * O + 1) * A ^ 2 * Lv ^ (2 * O) * max 1 y⁻¹ ^ (2 * O) * y ^ M)
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGaloisProofs.SliceSpectralMeasureAssembly

theorem count_bd {n0 C P O₁ OD K₁ B' : ℝ} (h : n0 ≤ C * P ^ O₁) (hP : 1 ≤ P) (hO : O₁ ≤ OD) (hB' : 1 ≤ B')
    (hK : |C| ≤ K₁) : n0 ≤ K₁ * B' * P ^ OD := by
  have h1 : P ^ O₁ ≤ P ^ OD := Real.rpow_le_rpow_of_exponent_le hP hO
  have h2 : 0 < P ^ O₁ := Real.rpow_pos_of_pos (by linarith) _
  have h3 : C * P ^ O₁ ≤ |C| * P ^ OD :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) h2.le).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
  have h4 : |C| * P ^ OD ≤ K₁ * B' * P ^ OD := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 0 ≤ |C| := abs_nonneg C
    nlinarith
  linarith

theorem assemble (hX : SliceMeasureToConfigurations) (hG : Glue) (hZ : ZeroSl) (hD : DyadicSumOverSlices) : ArtinGalois.BaseChangeLemmaOfInputs.SliceMeasureOfUniformSlices := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.SliceMeasureOfUniformSlices
  intro hT hNP hSl hSM k _ _ k' L K _ _ hS T gc hB g n O hn
  have hsm : ∀ r : ℕ, 0 < r → ∃ (j : ℕ) (C : ℝ), ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → (g.Z r).Sob j B w →
      ∃ ν d, (g.Z r).IsWhittakerSpectralMeasure Sg w ν d ∧ ν Set.univ ≤ ENNReal.ofReal (C * (L : ℝ) ^ C * B) := by
    intro r hr
    obtain ⟨j, C, h⟩ := hSM k r (g.Z r) hr
    exact ⟨j, C, fun Sg w L B h1 h2 h3 h4 h5 h6 => (h Sg w L B h1 h2 h3 h4 h5 h6).1⟩
  choose! jf Cf hjC using hsm
  have hJ : ∀ r ≤ n, jf r ≤ ∑ r ∈ Finset.range (n + 1), jf r := fun r hr =>
    Finset.single_le_sum (f := jf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hCa0 : 0 ≤ ∑ r ∈ Finset.range (n + 1), |Cf r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCa : ∀ r ≤ n, Cf r ≤ ∑ r ∈ Finset.range (n + 1), |Cf r| := fun r hr => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun r => |Cf r|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  obtain ⟨O₁, M₁', hsl⟩ := hSl k g n hB
  set Ca : ℝ := ∑ r ∈ Finset.range (n + 1), |Cf r| with hCadef
  set OD : ℝ := (|O₁| + 1) * (Ca + 1) with hODdef
  have hOD0 : 0 ≤ OD := by positivity
  have hO₁OD : O₁ ≤ OD := by
    have := le_abs_self O₁
    nlinarith
  have hO₁CaOD : O₁ * Ca + O₁ ≤ OD := by
    have := le_abs_self O₁
    have h2 : O₁ * (Ca + 1) ≤ |O₁| * (Ca + 1) := mul_le_mul_of_nonneg_right this (by linarith)
    nlinarith
  refine ⟨2 * |O| + 2 * |O| * OD + 2 * (2 * (n : ℝ) + 1) * OD,
    max M₁' (max (2 * OD + 1) ((∑ r ∈ Finset.range (n + 1), jf r : ℕ) : ℝ)), ?_⟩
  intro M₀ hM₀
  obtain ⟨κ₀, hκ⟩ := hsl M₀ ((le_max_left _ _).trans hM₀)
  refine ⟨κ₀, fun κ hκ₀ Tw hN S M hM hM' => ?_⟩
  have hM1 := (le_max_right M₁' _).trans hM₀
  have hMOD : 2 * OD + 1 ≤ M := by
    have := (le_max_left _ _).trans hM1
    linarith
  have hJM : ((∑ r ∈ Finset.range (n + 1), jf r : ℕ) : ℝ) ≤ M := by
    have := (le_max_right _ _).trans hM1
    linarith
  obtain ⟨C, hC⟩ := hκ κ hκ₀ Tw.l S.Φa S.arch M hM hM' _ hJM
  obtain ⟨C₀, hC₀⟩ := S.size
  refine ⟨2 ^ (2 * OD + 1) * (((n.factorial : ℝ) + 1) * (Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1)) ^ 2 *
    max C₀ 1 ^ 2 * max C₀ 1 ^ (2 * OD) * max C₀ 1 ^ M, fun i μ hμ r hr => ?_⟩
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
  have hr0 : 0 < r := hr1
  obtain ⟨Lv, hLvC, hSz⟩ := hC₀ i μ hμ
  have hT1 : 1 ≤ Tw.T i.1 := T_one_le _ _
  have hlen1 : (1 : ℝ) ≤ (len μ : ℝ) := by exact_mod_cast len_one_le μ
  have hX1 : 1 ≤ Tw.X i.1 := one_le_pow₀ hT1
  have hXl1 : 1 ≤ Tw.X i.1 * (len μ : ℝ) := one_le_mul_of_one_le_of_one_le hX1 hlen1
  have hC₁ : 1 ≤ max C₀ 1 := le_max_right _ _
  have hB'1 : 1 ≤ max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O| :=
    one_le_mul_of_one_le_of_one_le hC₁ (Real.one_le_rpow hXl1 (abs_nonneg _))
  have hBle : C₀ * (Tw.X i.1 * (len μ : ℝ)) ^ O ≤ max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O| :=
    mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hXl1 (le_abs_self _)) (by positivity) (by linarith)
  have hSz' : Size g (S.Φf i μ) (max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O|) Lv
      (fun r => max C₀ 1 * len μ * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) :=
    size_mono hSz hBle (fun r => by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hLv1 : (1 : ℝ) ≤ Lv := by exact_mod_cast hSz.pos
  have hLvB : (Lv : ℝ) ≤ max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O| := hLvC.trans hBle
  obtain ⟨f, -, -, hPure⟩ := S.pure i μ hμ
  obtain ⟨hA1, hA2, hA3⟩ := hC (S.Φf i μ) _ Lv _ hB'1 (pure_inv hPure) hSz' r hr
  have hy0 : 0 < max C₀ 1 * len μ * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ)) := by
    have : 0 < Tw.T i.1 := by linarith
    positivity
  obtain ⟨Sg0, hU0, hH0, hM0⟩ := hZ k r (g.Z r) hr0
  have hper : ∀ t : ValuationSlice k, ∃ (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ),
      (g.Z r).Unr Sg ∧ (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φa * S.Φf i μ) M t)) ∧
      (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φa * S.Φf i μ) M t)) ν d ∧
      (slice g _ r (S.Φa * S.Φf i μ) M t ≠ 0 → (r.factorial : ENNReal) * ν Set.univ ≤
        ENNReal.ofReal ((((n.factorial : ℝ) + 1) * (Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1)) *
          (max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O|) * (Lv * max 1 t.Q) ^ OD * t.Q ^ (-M))) ∧
      (slice g _ r (S.Φa * S.Φf i μ) M t = 0 → ν = 0) := by
    intro t
    by_cases h0 : slice g _ r (S.Φa * S.Φf i μ) M t = 0
    · refine ⟨Sg0, 0, 0, hU0, ?_, ?_, fun h => absurd h0 h, fun _ => rfl⟩
      · rw [h0]; exact hH0
      · rw [h0]; exact hM0
    · obtain ⟨hQ, L', Sg, hL'0, hL'le, hU, hH, hLev, hSob⟩ := hA1 t h0
      have hQ0 : 0 < t.Q := lt_of_lt_of_le (inv_pos.mpr hy0) hQ
      have hm1 : (1 : ℝ) ≤ max 1 t.Q := le_max_left _ _
      have hP1 : 1 ≤ (Lv : ℝ) * max 1 t.Q := one_le_mul_of_one_le_of_one_le hLv1 hm1
      have hCpos : 0 < C := by
        by_contra hc
        push Not at hc
        have := mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < Lv * max 1 t.Q) O₁).le
        have : (1 : ℝ) ≤ L' := by exact_mod_cast hL'0
        linarith
      have hB0 : 0 ≤ C * (max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O|) * (Lv * max 1 t.Q) ^ O₁ * t.Q ^ (-M) := by
        have := Real.rpow_pos_of_pos hQ0 (-M)
        have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < Lv * max 1 t.Q) O₁
        have : 0 ≤ max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O| := by linarith
        positivity
      obtain ⟨ν, d, hSM', hνb⟩ := hjC r hr0 Sg _ L' _ hU hH hL'0 hLev hB0 (sobolev_anti_order _ (hJ r hrn) hSob)
      exact ⟨Sg, ν, d, hU, hH, hSM', fun _ => slice_bd hνb hL'0 hL'le hLv1 hm1 (hCa r hrn) hCa0 hB'1 hQ0 hO₁CaOD
        (Nat.le_trans hrn (Nat.le_refl n)), fun h => absurd h h0⟩
  choose Sg ν d hU hH hSMs hbd hzero using hper
  have hxf := fun t => hX hT hNP k r (g.Z r) (Sg t) _ (ν t) (d t) hr0 (hU t) (hSMs t)
  choose Λt hΛa hΛb hΛc using hxf
  have hK1 : |C| ≤ ((n.factorial : ℝ) + 1) * (Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1) := by
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by have : (0:ℝ) ≤ n.factorial := Nat.cast_nonneg _
                                                    linarith
    have h2 : (1 : ℝ) ≤ Ca + 1 := by linarith
    have h3 : (1 : ℝ) ≤ (|C| + 1) ^ Ca := Real.one_le_rpow (by linarith [abs_nonneg C]) hCa0
    have h4 : (1 : ℝ) ≤ ((n.factorial : ℝ) + 1) * (Ca + 1) * (|C| + 1) ^ Ca :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have h5 := le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ |C| + 1) h4
    linarith
  have hA0 : 0 ≤ (((n.factorial : ℝ) + 1) * (Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1)) *
      (max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O|) := by
    have : 0 ≤ max C₀ 1 * (Tw.X i.1 * (len μ : ℝ)) ^ |O| := by linarith
    have : 0 ≤ Ca + 1 := by linarith
    positivity
  have hDy := hD (fun t => slice g _ r (S.Φa * S.Φf i μ) M t ≠ 0) (fun t => t.Q)
    (fun t => (r.factorial : ENNReal) * ν t Set.univ) _ Lv _ OD M hy0 hLv1 hOD0 hA0 hMOD
    (fun t ht h0 => by rw [hzero t h0] at ht; simp at ht) (fun t ht => ⟨(hA1 t ht).1, hbd t ht⟩)
    (fun x hx => ⟨(hA2 x hx).1, count_bd (hA2 x hx).2 (one_le_mul_of_one_le_of_one_le hLv1 hx) hO₁OD hB'1 hK1⟩)
  have hsumt : ∑' t, ∑' c : CfK k r, (Λt t).ν c.2.1 Set.univ ≤ ∑' t, (r.factorial : ENNReal) * ν t Set.univ :=
    ENNReal.tsum_le_tsum fun t => hΛc t
  have hfin : ∑' t, ∑' c : CfK k r, (Λt t).ν c.2.1 Set.univ < ⊤ :=
    lt_of_le_of_lt (hsumt.trans hDy) ENNReal.ofReal_lt_top
  have hE : ∀ t, HasSum (fun c : CfK k r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ s, (Λt t).d c.2.1 s ∂(Λt t).ν c.2.1)
      ((g.Z r).WhittakerCoefficientAt ((g.Z r).P (slice g _ r (S.Φa * S.Φf i μ) M t)) 1) := fun t => by
    have h := ((hSMs t).2.2.2.2 [] (by simp)).2
    simp only [List.map_nil, List.prod_nil, one_mul, List.foldr_nil] at h
    rw [← h]; exact hΛb t
  obtain ⟨Λ, hLa, hLb, hLc⟩ := hG k r Λt _ _ hE hA3 hfin
  refine ⟨Λ, ⟨Sg, ν, d, fun t => ⟨hU t, hH t, hSMs t⟩, ?_, ?_⟩, hLb, ?_⟩
  · calc ∑' t, ν t Set.univ ≤ ∑' t, (r.factorial : ENNReal) * ν t Set.univ :=
          ENNReal.tsum_le_tsum fun t => le_mul_of_one_le_left' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
      _ < ⊤ := lt_of_le_of_lt hDy ENNReal.ofReal_lt_top
  · intro m π hπ F hF hFb
    have h := hLa m π hπ F hF hFb
    convert h using 1
    funext t
    exact hΛa t m π hπ F hF hFb
  · refine hLc.trans (hsumt.trans (hDy.trans (ENNReal.ofReal_le_ofReal ?_)))
    have hTe : Tw.T i.1 ^ ((r * (2 * n + 1 - r) : ℝ)) ≤ (Tw.X i.1 * (len μ : ℝ)) ^ (2 * (n : ℝ) + 1) := by
      have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have hr0' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      calc Tw.T i.1 ^ ((r * (2 * n + 1 - r) : ℝ)) ≤ Tw.T i.1 ^ ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1)) :=
            Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith)
        _ = (Tw.T i.1 ^ Tw.N) ^ (2 * (n : ℝ) + 1) := by
            rw [Real.rpow_mul (by linarith), hN, ← Real.rpow_natCast]; push_cast; ring_nf
        _ = Tw.X i.1 ^ (2 * (n : ℝ) + 1) := rfl
        _ ≤ _ := Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_right (by linarith) hlen1) (by positivity)
    have he : (0 : ℝ) ≤ (r * (2 * n + 1 - r) : ℝ) := by
      have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have hr0' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      apply mul_nonneg hr0'; linarith
    exact num_bd hC₁ hXl1 hlen1 hT1 he (by positivity) hOD0 (abs_nonneg O) (by linarith) hTe rfl hLv1 hLvB hA0 le_rfl
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
