import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

def Lap : Prop := ∀ (M M₁ θ A₂ : ℝ), 0 < θ → θ < M → M₁ < M → ∃ c₀ : ℝ, 0 ≤ c₀ ∧
  ∀ (ν : Measure (Fin 1 → ℝ)) (ρ : (Fin 1 → ℝ) → ℂ) (H g₀ : ℂ → ℂ) (Q K K₂ : ℝ),
    IsFiniteMeasure ν → AEStronglyMeasurable ρ ν → (∀ t, ‖ρ t‖ ≤ Q) →
    DifferentiableOn ℂ g₀ {u | u.re < θ} → (∀ u : ℂ, u.re < -1 / 2 → g₀ u = u * H u) →
    (∀ u : ℂ, -2 ≤ u.re → u.re ≤ θ / 2 → ‖g₀ u‖ ≤ K * Real.exp (u.im ^ 2 / 2)) →
    (∀ t : ℝ, ‖g₀ (-3 / 2 + t * I)‖ ≤ K₂ * (1 + |t|) ^ A₂) →
    (∀ x : Fin 1 → ℂ, ∫ t, g0 x (line M t) * ρ t ∂ν =
      ((2 * Real.pi : ℂ) ^ 1)⁻¹ * ∫ t, g0 x (line (-2) t) * H (line (-2) t 0)) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M} ∧
      (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) ∧
      ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M₁ → ‖g u‖ ≤ c₀ * (Q * (ν Set.univ).toReal + K₂) * (1 + ‖u‖) ^ (|A₂| + 2)

def Glue : Prop := ∀ (M₀ : ℝ) (H : ℂ → ℂ), 0 < M₀ →
  (∀ M, M₀ < M → M < 2 * M₀ → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M} ∧
      ∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) →
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < 2 * M₀} ∧
    (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) ∧
    ∀ (M : ℝ) (g' : ℂ → ℂ), DifferentiableOn ℂ g' {u | -2 < u.re ∧ u.re < M} →
      (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g' u = u * H u) →
      ∀ u : ℂ, -2 < u.re → u.re < M → u.re < 2 * M₀ → g' u = g u

def CondGe : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : Form k), 1 ≤ (base T).cond π

def AsaiUniformBound : Prop := Ana → ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (R : ℕ) (σ : ℝ) (Tw : Tower2 k) (n : ℕ), 1 ≤ σ →
  ∃ K₁ : ℝ, ∀ (c : ℤˣ) (π : Form k), (base T).rank π ≤ R →
    ContinuousOn (fun u => Apm c (sh ((W0 T Tw n gc).dat π) u)) {u | σ ≤ u.re} ∧
    ∀ u : ℂ, σ ≤ u.re → ‖Apm c (sh ((W0 T Tw n gc).dat π) u)‖ ≤ K₁ ∧
      ‖(Apm c (sh ((W0 T Tw n gc).dat π) u))⁻¹‖ ≤ K₁

def ResiduePolynomialBound : Prop := Ana → ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (R : ℕ) (Tw : Tower2 k) (n : ℕ),
  ∃ A K₁ : ℝ, ∀ π : Form k, (base T).rank π ≤ R → (W0 T Tw n gc).Res π ≤ K₁ * (base T).cond π ^ A

def MassPolynomialBound : Prop := Ana → ∀ R r : ℕ, 1 ≤ r → r ≤ R → ForallTwistData fun k _ _ k' L K _ _ hS T gc =>
  ∀ (Tw : Tower2 k) (n : ℕ) (G : GeometricSideData Tw n) (η C O M : ℝ) (Ω : ConfigurationMeasure k), 0 < η → 0 < M → R < Tw.N →
    (∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1) → EpsilonIntegralIdentity T gc G R r η C O M Ω →
    ∃ A K₁ : ℝ, ∀ π : Form k, π.out.1.n = r → (Ω.ν ![π] Set.univ).toReal ≤ K₁ * (base T).cond π ^ A

def AsaiContinuationGrowth : Prop := AsaiUniformBound → Ana → ∀ R : ℕ, ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (Tw : Tower2 k) (n : ℕ), R < Tw.N →
  ∃ A K₁ : ℝ, ∀ π : Form k, (base T).rank π ≤ R → ∃ g₀ : ℂ → ℂ,
    DifferentiableOn ℂ g₀ {u | u.re < th R} ∧
    (∀ u : ℂ, u.re < -1 / 2 → g₀ u = u * (gam Tw π u * Apm 1 (sh ((W0 T Tw n gc).dat (conjugateDualForm π)) (-u)))) ∧
    (∃ K : ℝ, ∀ u : ℂ, -2 ≤ u.re → u.re ≤ th R / 2 → ‖g₀ u‖ ≤ K * Real.exp (u.im ^ 2 / 2)) ∧
    ∀ t : ℝ, ‖g₀ (-3 / 2 + t * I)‖ ≤ K₁ * (base T).cond π ^ A * (1 + |t|) ^ A


section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
theorem eq3_one (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (π : Form k) (M : ℝ)
    (Ω : ConfigurationMeasure k) (h : InductionStepIdentity T Tw n gc ![π] M Ω) (x : Fin 1 → ℂ) :
    ∫ t, g0 x (line M t) * ((((W0 T Tw n gc).Res π : ℝ) : ℂ) * 1 /
        Apm (-1) (sh ((W0 T Tw n gc).dat π) (line M t 0)) * Ω.d ![π] t) ∂(Ω.ν ![π]) =
      ((2 * Real.pi : ℂ) ^ 1)⁻¹ * ∫ t, g0 x (line (-2) t) *
        (gam Tw π (line (-2) t 0) * Apm 1 (sh ((W0 T Tw n gc).dat (conjugateDualForm π)) (-line (-2) t 0))) := by
  have e := h x
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.cons_val_zero, ne_eq, not_true_eq_false, false_and,
    if_false, mul_one] at e
  convert e using 1
  · congr 1; funext t; ring
  · congr 2; funext t; ring
end

theorem assemble (hL : Lap) (hG : Glue) (hC : CondGe) (hAp : AsaiUniformBound) (hR : ResiduePolynomialBound) (hMs : MassPolynomialBound) (hCt : AsaiContinuationGrowth) :
    ArtinGalois.BaseChangeLemmaOfInputs.FamilyCountThirdClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.FamilyCountThirdClaim S3
  intro hA R r h1 hr hE
  unfold E3 Fr ForallTwistData at hE
  unfold C3 Fr ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hb η hη C
  obtain ⟨n₀, hn₀⟩ := hE k k' L K hS T gc hb η hη C
  refine ⟨max n₀ R, fun n hn O => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hn₀ n (le_of_max_le_left hn) O
  refine ⟨max M₁ 1, fun M₀ hM₀ => ?_⟩
  obtain ⟨g₀, hg₀⟩ := hM₁ M₀ (le_trans (le_max_left _ _) hM₀)
  refine ⟨g₀, fun Tw hN hgap hfam G hsp hΩ => ?_⟩
  have hE3 : ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R r η C O M Ω →
      ∀ c : Cf (base T) r, InductionStepIdentity T Tw n gc c.2.1 M Ω := hg₀ Tw hN hgap hfam G hsp hΩ
  clear hE hn₀ hM₁ hg₀
  show ∀ M < 2 * M₀, ∃ A A' : ℝ, ∀ π : Form k, π.out.1.n = r → ∃ g, IsCompletedContinuation T Tw n gc π (2 * M₀) g ∧
    ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M → ‖g u‖ ≤ A * ((base T).cond π * (1 + ‖u‖)) ^ A'
  intro M hM
  have hM0 : 1 ≤ M₀ := le_trans (le_max_right _ _) hM₀
  have hnR : R ≤ n := le_of_max_le_right hn
  have hRN : R < Tw.N := by omega
  have hth : 0 < th R := by unfold th; positivity
  have hth1 : th R ≤ 1 := by
    unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]
  obtain ⟨Kap, hKap⟩ := hAp hA k k' L K hS T gc hb R 1 Tw n le_rfl
  obtain ⟨Ar, Kr, hRes⟩ := hR hA k k' L K hS T gc hb R Tw n
  obtain ⟨Ac, Kc, hCont⟩ := hCt hAp hA R k k' L K hS T gc hb Tw n hRN
  set M' : ℝ := (max M M₀ + 2 * M₀) / 2 with hM'
  have hmx : max M M₀ < 2 * M₀ := max_lt hM (by linarith)
  have hM'1 : M₀ < M' := by have := le_max_right M M₀; rw [hM']; linarith
  have hM'2 : M' < 2 * M₀ := by rw [hM']; linarith
  have hM'3 : max M M₀ < M' := by rw [hM']; linarith
  obtain ⟨Ω', hΩ'⟩ := hΩ M' hM'1 hM'2
  have hL74 := hΩ' r (Finset.mem_Icc.2 ⟨h1, hr⟩)
  obtain ⟨Am, Km, hJetProductMassStatement⟩ := hMs hA R r h1 hr k k' L K hS T gc hb Tw n G η C O M' Ω' hη (by linarith) hRN hfam hL74
  obtain ⟨c₀, hc₀, hLap⟩ := hL M' (max M M₀) (th R) Ac hth (by linarith) hM'3
  refine ⟨c₀ * (|Kr| * |Kap| * |Km| + |Kc|), |Ar| + |Am| + |Ac| + 2, fun π hπ => ?_⟩
  have hrk : (base T).rank π ≤ R := by show π.out.1.n ≤ R; omega
  obtain ⟨g₁, hg₁d, hg₁e, ⟨Kg, hg₁b⟩, hg₁l⟩ := hCont π hrk
  have hcond : 1 ≤ (base T).cond π := hC k k' L K hS T π
  set H : ℂ → ℂ := fun u => gam Tw π u * Apm 1 (sh ((W0 T Tw n gc).dat (conjugateDualForm π)) (-u)) with hH
  let cfg : Cf (base T) r := ⟨⟨1, by omega⟩, ⟨![π], by
    show ∑ a : Fin 1, (base T).rank (![π] a) = r
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; exact hπ⟩⟩
  have hApπ := hKap (-1) π hrk
  have hKap0 : 0 ≤ Kap := le_trans (norm_nonneg _) (hApπ.2 1 (by simp)).1
  have hRes0 : 0 ≤ (W0 T Tw n gc).Res π := by unfold TowerWithFamilies.Res; exact norm_nonneg _
  have step : ∀ (M'' M₁'' : ℝ) (Ω'' : ConfigurationMeasure k) (c₀' : ℝ), M₀ < M'' → M'' < 2 * M₀ → EpsilonIntegralIdentity T gc G R r η C O M'' Ω'' →
      (∀ (ν : Measure (Fin 1 → ℝ)) (ρ : (Fin 1 → ℝ) → ℂ) (H g₀ : ℂ → ℂ) (Q K K₂ : ℝ),
        IsFiniteMeasure ν → AEStronglyMeasurable ρ ν → (∀ t, ‖ρ t‖ ≤ Q) →
        DifferentiableOn ℂ g₀ {u | u.re < th R} → (∀ u : ℂ, u.re < -1 / 2 → g₀ u = u * H u) →
        (∀ u : ℂ, -2 ≤ u.re → u.re ≤ th R / 2 → ‖g₀ u‖ ≤ K * Real.exp (u.im ^ 2 / 2)) →
        (∀ t : ℝ, ‖g₀ (-3 / 2 + t * I)‖ ≤ K₂ * (1 + |t|) ^ Ac) →
        (∀ x : Fin 1 → ℂ, ∫ t, g0 x (line M'' t) * ρ t ∂ν =
          ((2 * Real.pi : ℂ) ^ 1)⁻¹ * ∫ t, g0 x (line (-2) t) * H (line (-2) t 0)) →
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M''} ∧
          (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) ∧
          ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M₁'' → ‖g u‖ ≤ c₀' * (Q * (ν Set.univ).toReal + K₂) * (1 + ‖u‖) ^ (|Ac| + 2)) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | -2 < u.re ∧ u.re < M''} ∧
        (∀ u : ℂ, -2 < u.re → u.re < -1 / 2 → g u = u * H u) ∧
        ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M₁'' → ‖g u‖ ≤ c₀' * ((W0 T Tw n gc).Res π * Kap * ((Ω''.ν ![π]) Set.univ).toReal +
          Kc * (base T).cond π ^ Ac) * (1 + ‖u‖) ^ (|Ac| + 2) := by
    intro M'' M₁'' Ω'' c₀' h h' hL hLap'
    have hfin := Ω''.fin 1 ![π]
    have := hfin.1
    have hcont : Continuous fun t : Fin 1 → ℝ => Apm (-1) (sh ((W0 T Tw n gc).dat π) (line M'' t 0)) := by
      refine hApπ.1.comp_continuous (by unfold line; fun_prop) (fun t => ?_)
      show 1 ≤ (line M'' t 0).re
      simp [line]; linarith
    have hne : ∀ t : Fin 1 → ℝ, Apm (-1) (sh ((W0 T Tw n gc).dat π) (line M'' t 0)) ≠ 0 := fun t => by
      unfold Apm; exact Complex.exp_ne_zero _
    have hmeas : AEStronglyMeasurable (fun t : Fin 1 → ℝ => (((W0 T Tw n gc).Res π : ℝ) : ℂ) * 1 /
        Apm (-1) (sh ((W0 T Tw n gc).dat π) (line M'' t 0)) * Ω''.d ![π] t) (Ω''.ν ![π]) := by
      refine AEStronglyMeasurable.mul ?_ hfin.2.1.aestronglyMeasurable
      exact ((continuous_const.div hcont hne)).aestronglyMeasurable
    have hQ : ∀ t : Fin 1 → ℝ, ‖(((W0 T Tw n gc).Res π : ℝ) : ℂ) * 1 /
        Apm (-1) (sh ((W0 T Tw n gc).dat π) (line M'' t 0)) * Ω''.d ![π] t‖ ≤ (W0 T Tw n gc).Res π * Kap := by
      intro t
      have h1 : 1 ≤ (line M'' t 0).re := by simp [line]; linarith
      have hb := (hApπ.2 _ h1).2
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRes0, norm_one, mul_one,
        div_eq_mul_inv, ← norm_inv]
      have hd := hfin.2.2 t
      calc (W0 T Tw n gc).Res π * ‖(Apm (-1) (sh ((W0 T Tw n gc).dat π) (line M'' t 0)))⁻¹‖ * ‖Ω''.d ![π] t‖
          ≤ (W0 T Tw n gc).Res π * Kap * 1 := by gcongr
        _ = _ := mul_one _
    exact hLap' (Ω''.ν ![π]) _ H g₁ _ Kg _ hfin.1 hmeas hQ hg₁d hg₁e hg₁b hg₁l
      (fun x => eq3_one T Tw n gc π M'' Ω'' (hE3 M'' Ω'' h h' hL cfg) x)
  obtain ⟨g, hgd, hge, hgu⟩ := hG M₀ H (by linarith) (fun M'' h h' => by
    obtain ⟨Ω'', hΩ''⟩ := hΩ M'' h h'
    obtain ⟨c', -, hL'⟩ := hL M'' M₀ (th R) Ac hth (by linarith) h
    obtain ⟨g, hd, he, -⟩ := step M'' M₀ Ω'' c' h h' (hΩ'' r (Finset.mem_Icc.2 ⟨h1, hr⟩)) hL'
    exact ⟨g, hd, he⟩)
  obtain ⟨g', hd', he', hb'⟩ := step M' (max M M₀) Ω' c₀ hM'1 hM'2 hL74 hLap
  refine ⟨g, ⟨hgd, fun u h h' => by rw [hge u h h', hH, mul_assoc]⟩, fun u hu hu' => ?_⟩
  have hmu : u.re ≤ max M M₀ := le_trans hu' (le_max_left _ _)
  rw [← hgu M' g' hd' he' u (by linarith) (by linarith) (by linarith)]
  refine le_trans (hb' u hu hmu) ?_
  set x := (base T).cond π
  set y := 1 + ‖u‖
  have hy : 1 ≤ y := by simp [y]
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  set E := |Ar| + |Am| + |Ac| + 2
  have hxE : ∀ a : ℝ, a ≤ E → x ^ a ≤ x ^ E := fun a ha => Real.rpow_le_rpow_of_exponent_le hcond ha
  have hxE' : ∀ a : ℝ, x ^ a ≤ x ^ |a| := fun a => Real.rpow_le_rpow_of_exponent_le hcond (le_abs_self a)
  have hν := hJetProductMassStatement π hπ
  have hν0 : 0 ≤ ((Ω'.ν ![π]) Set.univ).toReal := ENNReal.toReal_nonneg
  have hR' := hRes π hrk
  have t1 : (W0 T Tw n gc).Res π * Kap * ((Ω'.ν ![π]) Set.univ).toReal ≤ |Kr| * |Kap| * |Km| * x ^ E := by
    have a1 : (W0 T Tw n gc).Res π ≤ |Kr| * x ^ |Ar| := le_trans hR' (by
      calc Kr * x ^ Ar ≤ |Kr| * x ^ Ar := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hx0 _)
        _ ≤ |Kr| * x ^ |Ar| := mul_le_mul_of_nonneg_left (hxE' Ar) (abs_nonneg _))
    have a2 : ((Ω'.ν ![π]) Set.univ).toReal ≤ |Km| * x ^ |Am| := le_trans hν (by
      calc Km * x ^ Am ≤ |Km| * x ^ Am := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hx0 _)
        _ ≤ |Km| * x ^ |Am| := mul_le_mul_of_nonneg_left (hxE' Am) (abs_nonneg _))
    have a3 : x ^ |Ar| * x ^ |Am| ≤ x ^ E := by
      rw [← Real.rpow_add (by linarith)]; apply hxE; simp only [E]; linarith [abs_nonneg Ac]
    have p1 : 0 ≤ x ^ |Ar| := Real.rpow_nonneg hx0 _
    have p2 : 0 ≤ x ^ |Am| := Real.rpow_nonneg hx0 _
    calc (W0 T Tw n gc).Res π * Kap * ((Ω'.ν ![π]) Set.univ).toReal
        ≤ (|Kr| * x ^ |Ar|) * Kap * (|Km| * x ^ |Am|) := by gcongr
      _ = |Kr| * |Kap| * |Km| * (x ^ |Ar| * x ^ |Am|) := by rw [abs_of_nonneg hKap0]; ring
      _ ≤ |Kr| * |Kap| * |Km| * x ^ E := by gcongr
  have t2 : Kc * x ^ Ac ≤ |Kc| * x ^ E := by
    calc Kc * x ^ Ac ≤ |Kc| * x ^ Ac := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hx0 _)
      _ ≤ |Kc| * x ^ E := mul_le_mul_of_nonneg_left
          (hxE Ac (by simp only [E]; linarith [le_abs_self Ac, abs_nonneg Ar, abs_nonneg Am])) (abs_nonneg _)
  have t3 : y ^ (|Ac| + 2) ≤ y ^ E := Real.rpow_le_rpow_of_exponent_le hy (by simp only [E]; linarith [abs_nonneg Ar, abs_nonneg Am])
  have p3 : 0 ≤ y ^ (|Ac| + 2) := Real.rpow_nonneg hy0 _
  rw [Real.mul_rpow hx0 hy0]
  calc c₀ * ((W0 T Tw n gc).Res π * Kap * ((Ω'.ν ![π]) Set.univ).toReal + Kc * x ^ Ac) * y ^ (|Ac| + 2)
      ≤ c₀ * (|Kr| * |Kap| * |Km| * x ^ E + |Kc| * x ^ E) * y ^ (|Ac| + 2) := by gcongr
    _ ≤ c₀ * (|Kr| * |Kap| * |Km| * x ^ E + |Kc| * x ^ E) * y ^ E := by
      apply mul_le_mul_of_nonneg_left t3
      have : 0 ≤ x ^ E := Real.rpow_nonneg hx0 _
      positivity
    _ = c₀ * (|Kr| * |Kap| * |Km| + |Kc|) * (x ^ E * y ^ E) := by ring
end ArtinGalois.AutomorphicHeckeAnalysis
