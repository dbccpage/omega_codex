import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.LevelGrowth
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowRankBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

def MBd : Prop := Ana → ∀ R r, r < R → P8 R r → ForallTwistData fun k _ _ k' L K _ _ hS T gc =>
  ∃ δ > (0 : ℝ), ∃ C₂ C₃ : ℝ, ∀ η > (0 : ℝ), ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ O : ℝ, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ g₀ : ℕ,
    ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → (∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1) → ∀ G : GeometricSideData Tw n,
    Split T gc G O M₀ → (∀ M, M₀ < M → M < 2 * M₀ → ∃ Ω : ConfigurationMeasure k, ∀ r' ∈ Finset.Icc 1 R, EpsilonIntegralIdentity T gc G R r' η C O M Ω) →
    ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω →
    ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ), ∃ K ≥ (0 : ℝ), ∃ e₁ : ℕ, ∀ i : Fam Tw, e₁ ≤ i.1 →
      ∀ r' ∈ Finset.Icc 1 r, ∀ (c' : Cf (base T) r') (t : Fin c'.1 → ℝ),
        ‖(W0 T Tw n gc).placewiseMean i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i))
            ((W0 T Tw n gc).J (List.ofFn fun a => (c'.2.1 a, line (th R / 10) t a)))‖ ≤
          K * Cc c'.2.1 t ^ C₂ * (W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10) - δ)

theorem fac_le (m : ℕ) : ‖(((m.factorial : ℂ) * (2 * (Real.pi : ℂ)) ^ m))⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h1 : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ))‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have h2 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
  exact one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ h1)


theorem fin_bd (Kb K₁ T C₃ C' a δ : ℝ) (N : ℕ) (hT : 0 < T) (hKb : 0 ≤ Kb) :
    (Kb * T ^ C₃ * (T ^ N) ^ (a - δ)) * max (K₁ * T ^ C' * (T ^ N) ^ (-a)) 0 =
      Kb * max K₁ 0 * T ^ (C₃ + C' - N * δ) := by
  have hX : 0 < T ^ N := pow_pos hT N
  have hP : 0 ≤ T ^ C' * (T ^ N) ^ (-a) := mul_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hX.le _)
  have hm : max (K₁ * T ^ C' * (T ^ N) ^ (-a)) 0 = max K₁ 0 * (T ^ C' * (T ^ N) ^ (-a)) := by
    rw [max_mul_of_nonneg _ _ hP, zero_mul, mul_assoc]
  rw [hm]
  have e1 : (T ^ N) ^ (a - δ) * (T ^ N) ^ (-a) = T ^ (-(N * δ)) := by
    rw [← Real.rpow_add hX, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; congr 1; ring
  have e2 : T ^ (C₃ + C' - N * δ) = T ^ C₃ * T ^ C' * T ^ (-(N * δ)) := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT]; ring_nf
  rw [e2, ← e1]; ring

theorem red (hM : TestPolynomialLengthBound) (hB : MBd) : TestPolynomialLowRankTerms := by
  unfold TestPolynomialLowRankTerms
  intro A R r hrR hP8
  unfold Fr ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb η hη C
  obtain ⟨-, h8⟩ := hP8 k k' L K hS T gc hb
  obtain ⟨δ, hδ, C₂, C₃, hBd⟩ := hB A R r hrR hP8 k k' L K hS T gc hb
  obtain ⟨nB, hBd⟩ := hBd η hη C
  obtain ⟨C', n8, h8'⟩ := h8 η hη C C₂
  obtain ⟨nM, hM'⟩ := hM A R r hrR hP8 k k' L K hS T gc hb η hη C
  obtain ⟨nδ, hnδ⟩ := exists_nat_gt ((C' + C₃ + 1) / δ)
  refine ⟨max (max n8 nM) (max nB nδ), fun n hn O => ?_⟩
  have hn8 : n8 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnM : nM ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnB : nB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnδ' : nδ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨M₁a, ha⟩ := h8' n hn8 O
  obtain ⟨M₁b, hb'⟩ := hM' n hnM O
  obtain ⟨M₁c, hc'⟩ := hBd n hnB O
  refine ⟨max (max M₁a M₁b) M₁c, fun M₀ hM₀ => ?_⟩
  obtain ⟨g₁, h1⟩ := ha M₀ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀)
  obtain ⟨g₂, h2⟩ := hb' M₀ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀)
  obtain ⟨gB, h3⟩ := hc' M₀ (le_trans (le_max_right _ _) hM₀)
  refine ⟨max (max g₁ g₂) gB, fun Tw hN hg hlev G hSp hL => ?_⟩
  have hg₁ : g₁ ≤ Tw.Gap := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg
  have hg₂ : g₂ ≤ Tw.Gap := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg
  have hgB : gB ≤ Tw.Gap := le_trans (le_max_right _ _) hg
  intro M Ω hM0 hM2 hL74 c x
  have hmem := h2 Tw hN hg₂ hlev G hSp hL M Ω hM0 hM2 hL74 c x
  have hP := h1 Tw hN hg₁ hlev G hSp hL
  obtain ⟨Kb, hKb, e₁, hbd⟩ := h3 Tw hN hgB hlev G hSp hL M Ω hM0 hM2 hL74 c x
  rw [show (0 : ℂ) = ∑ r' ∈ Finset.Icc 1 r, (0 : ℂ) by simp]
  refine tendsto_finsetSum _ fun r' hr' => ?_
  obtain ⟨hPc, hPcB, -⟩ := hP r' hr'
  have hσ : th R / 10 ∈ ({th R / 20, th R / 10} : Set ℝ) := by simp
  obtain ⟨K₁, hK₁⟩ := hPcB (th R / 10) hσ
  have hParameterPos : ∀ i : Fam Tw, 0 < (W0 T Tw n gc).T i := fun i => ArtinGaloisProofs.e_moments.T_pos Tw.toTower i.1
  have hXpos : ∀ i : Fam Tw, 0 < (W0 T Tw n gc).X i := fun i => pow_pos (hParameterPos i) _
  have key : ∀ i : Fam Tw, e₁ ≤ i.1 → ‖G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i))‖ ≤
      (Kb * (W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10) - δ)) *
        max (K₁ * (W0 T Tw n gc).T i ^ C' * (W0 T Tw n gc).X i ^ (-((r' : ℝ) * (th R / 10)))) 0 := by
    intro i hi
    exact core (fun _ => volume) (fun c' : Cf (base T) r' => (((c'.1.val.factorial : ℂ) * (2 * (Real.pi : ℂ)) ^ c'.1.val))⁻¹)
      (fun c' t => (∏ a, om T Tw n gc i (c'.2.1 a) (line (th R / 10) t a)) *
        ∏ a, ∏ b, if a < b then (W0 T Tw n gc).pf 0 (c'.2.1 a, line (th R / 10) t a) (c'.2.1 b, line (th R / 10) t b) else 1)
      (fun c' t => (W0 T Tw n gc).placewiseMean i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i))
            ((W0 T Tw n gc).J (List.ofFn fun a => (c'.2.1 a, line (th R / 10) t a))))
      (fun c' t => Cc c'.2.1 t ^ C₂) _ _ _
      (mul_nonneg (mul_nonneg hKb (Real.rpow_nonneg (hParameterPos i).le _)) (Real.rpow_nonneg (hXpos i).le _))
      (fun c' => fac_le _) (hPc (th R / 10) hσ i _ _ (hmem i))
      (fun c' t => (hbd i hi r' hr' c' t).trans_eq (by ring)) (hK₁ i)
  have hNd : C₃ + C' - ((2 * n + 1 : ℕ) : ℝ) * δ < 0 := by
    have h1 : (C' + C₃ + 1) / δ < n := lt_of_lt_of_le hnδ (by exact_mod_cast hnδ')
    have h2 : C' + C₃ + 1 < n * δ := by rwa [div_lt_iff₀ hδ] at h1
    have h3 : (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hlim : Tendsto (fun i : Fam Tw => Kb * max K₁ 0 * (W0 T Tw n gc).T i ^ (C₃ + C' - ((2 * n + 1 : ℕ) : ℝ) * δ))
      (GrowingLevelFilter Tw) (𝓝 0) := by
    have hT : Tendsto (fun i : Fam Tw => (W0 T Tw n gc).T i) (GrowingLevelFilter Tw) atTop :=
      (T_tendsto Tw.toTower).comp tendsto_comap
    have := (tendsto_rpow_neg_atTop (neg_pos.2 hNd)).comp hT
    simp only [neg_neg] at this
    simpa using this.const_mul (Kb * max K₁ 0)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_comap : Tendsto (fun i : Fam Tw => i.1) (GrowingLevelFilter Tw) atTop).eventually (eventually_ge_atTop e₁)]
    with i hi
  refine (key i hi).trans (le_of_eq ?_)
  exact fin_bd Kb K₁ _ C₃ C' _ δ (2 * n + 1) (hParameterPos i) hKb

end ArtinGaloisProofs.LowRankBound
