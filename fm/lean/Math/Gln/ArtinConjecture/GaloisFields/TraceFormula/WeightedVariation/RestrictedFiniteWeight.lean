import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.FiniteWeight
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4
variable {k : Fld} [NumberField k] [IsCMField k]
def RestrictedFiniteWeightBound : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, ArtinGalois.AutomorphicHeckeAnalysis.L9.SysW S → M₀ < M → M < 2 * M₀ → ∃ K : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ (t : ValuationSlice k) (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) →
      (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ν d →
      ∃ f : ArtinGalois.Pair.Dat k → ENNReal, Measurable f ∧ (∀ᵐ x ∂ν, WXw T Sg r (fun c _ => CcF c.2.1 ^ (η * M)) x ≤ f x) ∧
      ∫⁻ x, f x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (K * Tw.T i.1 ^ (C * M) *
        Tw.X i.1 ^ O' * max 1 t.Q ^ O' * t.Q ^ (-(M / 2)) * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ) * (M / 2)))
def PerSlice3 : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, ArtinGalois.AutomorphicHeckeAnalysis.L9.SysW S → M₀ < M → M < 2 * M₀ → ∃ K : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ (t : ValuationSlice k) (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) →
      (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ν d →
      (slice g _ r (S.Φ i 0) M t = 0 → ∫⁻ x, SpectralDataWeight T Sg r (η * M) x * ‖d x‖₊ ∂ν = 0) ∧
      ∫⁻ x, SpectralDataWeight T Sg r (η * M) x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (K * Tw.T i.1 ^ (C * M) * Tw.X i.1 ^ O' * max 1 t.Q ^ O' *
        t.Q ^ (-(M / 2)) * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ) * (M / 2)))
def Core3 : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, ArtinGalois.AutomorphicHeckeAnalysis.L9.SysW S → M₀ < M → M < 2 * M₀ → ∃ K₁ : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
      (∀ t, (g.Z r).Unr (Sg t) ∧ (g.Z r).InPoincareClosure (Sg t) ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ∧
        (g.Z r).IsWhittakerSpectralMeasure (Sg t) ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) (ν t) (d t)) →
      ∑' t, ∫⁻ x, SpectralDataWeight T (Sg t) r (η * M) x * ‖d t x‖₊ ∂ν t ≤
        ENNReal.ofReal (K₁ * Tw.X i.1 ^ (O' - r * M) * Tw.T i.1 ^ (C * M))

theorem restrictedFiniteWeightBound_of (hRef : ArtinGalois.AutomorphicHeckeAnalysis.L9.ReferenceLevelBound) (hCond : CondCar) (hConf : ConfCnt) : RestrictedFiniteWeightBound := by
  intro htree hnp htr hsl ha hb hc k _ _ k' L K _ _ hSt T gc hB g R
  obtain ⟨c₁, c₂, hRL⟩ := hRef htree hnp htr hsl ha hb hc k k' L K hSt T gc hB g R
  have hAr : ∀ r : ℕ, 0 < r → _ := fun r hr => ha k r (g.Z r) hr
  choose! ja Ca hA using hAr
  have hCr : ∀ r : ℕ, 0 < r → _ := fun r hr => hCond htree htr hb k r (g.Z r) hr
  choose! jc Cc hCc0 hCC using hCr
  set jtot : ℕ := ∑ r ∈ Finset.range (R + 1), (ja r + jc r) with hjtot
  set Cm : ℝ := ∑ r ∈ Finset.range (R + 1), max (Cc r) 0 with hCmdef
  set Cam : ℝ := ∑ r ∈ Finset.range (R + 1), max (Ca r) 0 with hCamdef
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun r _ => le_max_right _ _
  have hCam0 : 0 ≤ Cam := Finset.sum_nonneg fun r _ => le_max_right _ _
  set η : ℝ := 1 / (2 * (Cm + 1) * (max c₂ 0 + 1)) with hηdef
  have hc2 : 0 ≤ max c₂ 0 := le_max_right _ _
  have hη : 0 < η := by rw [hηdef]; positivity
  have hsm : max c₂ 0 * Cm * η ≤ 1 / 2 := by
    rw [hηdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨η, hη, max c₁ 0 * Cm * η, fun n O hn => ?_⟩
  obtain ⟨κR, hRL⟩ := hRL n O hn
  obtain ⟨OS, M1S, hSl⟩ := hsl k g n hB
  set OSp := max OS 0 with hOSpdef
  set Op := max O 0 with hOpdef
  refine ⟨Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1), max M1S jtot, fun M₀ hM₀ => ?_⟩
  obtain ⟨κS, hSl⟩ := hSl M₀ ((le_max_left _ _).trans hM₀)
  refine ⟨max κR κS, fun κ hκ Tw hN S M hW h1 h2 => ?_⟩
  have hjM : (jtot : ℝ) ≤ M := by linarith [le_max_right M1S (jtot : ℝ)]
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) hjM
  obtain ⟨K₁, hRL⟩ := hRL κ ((le_max_left _ _).trans hκ) Tw hN S M hW
  obtain ⟨CS, hSl⟩ := hSl κ ((le_max_right _ _).trans hκ) Tw.l S.Φa S.arch M h1 h2 jtot hjM
  obtain ⟨Cs, hCs⟩ := S.size
  set Cy := max Cs 1 with hCydef
  have hCy : 1 ≤ Cy := le_max_right _ _
  have hCy0 : 0 < Cy := by linarith
  refine ⟨((R.factorial : ℝ) ^ 2 * (Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1))) *
      max K₁ 1 ^ (Cm * (η * M)) * Cy ^ (M / 2)), fun i r hr t Sg ν d hU hH hSM => ?_⟩
  have hrR : r ≤ R := (Finset.mem_Icc.mp hr).2
  have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
  have hrn : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr0, hrR.trans hn⟩
  obtain ⟨Lv, hLv, hSize⟩ := hCs i 0 (fun q hq => by rw [Finsupp.support_zero] at hq; exact absurd hq (Finset.notMem_empty q))
  rw [len_zero_eq, mul_one] at hLv hSize
  simp only [mul_one] at hSize
  set Tv := Tw.T i.1 with hTvdef
  set e : ℝ := (r * (2 * n + 1 - r) : ℝ) with hedef
  have hT : 1 ≤ Tv := T_one_le Tw i.1
  have hT0 : 0 < Tv := by linarith
  have hX1 : 1 ≤ Tw.X i.1 := X_one_le Tw i.1
  have hy : ∀ r' : ℕ, Cs * Tv ^ (-(r' * (2 * n + 1 - r') : ℝ)) ≤ Cy * Tv ^ (-(r' * (2 * n + 1 - r') : ℝ)) :=
    fun r' => mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _)
  have hSize' : Size g (S.Φf i 0) (max (Cs * Tw.X i.1 ^ O) 1) Lv
      (fun r' => Cy * Tv ^ (-(r' * (2 * n + 1 - r') : ℝ))) :=
    { pos := hSize.pos
      sup := fun s hs => (hSize.sup s hs).trans (le_max_left _ _)
      lev := hSize.lev
      supp := hSize.supp
      minor := fun s hs hne r' h h1 h2 h3 T' hT1 hT2 => (hSize.minor s hs hne r' h h1 h2 h3 T' hT1 hT2).trans (hy r') }
  have hinv : ∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → S.Φf i 0 s = S.Φf i 0 s' := by
    obtain ⟨f, -, -, hpure⟩ := S.pure i 0 (fun q hq => by rw [Finsupp.support_zero] at hq; exact absurd hq (Finset.notMem_empty q))
    unfold ArtinGalois.SliceCentralCharacter.Pure at hpure
    obtain ⟨Φs, Φi, hprod, -⟩ := hpure
    intro s s' hs hs' hcpt
    exact (hprod s hs).trans (by simp only [hcpt]; exact (hprod s' hs').symm)
  obtain ⟨hsupp, -, -⟩ := hSl (S.Φf i 0) _ Lv _ (le_max_right _ _) hinv hSize' r hrn
  obtain ⟨Lr, hLr0, hLrb, hLrLev⟩ := hRL i r hr t
  have hmd : Measurable d := hSM.2.1
  have hms : MeasurableSet {x | d x = 0} := hmd (measurableSet_singleton 0)
  have hjr : ja r + jc r ≤ jtot := Finset.single_le_sum (f := fun r => ja r + jc r) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hrR))
  have hjar : ja r ≤ jtot := (Nat.le_add_right _ _).trans hjr
  have hjcr : jc r ≤ jtot := (Nat.le_add_left _ _).trans hjr
  have hCcr : Cc r ≤ Cm := (le_max_left _ _).trans (single_le_sum_range (fun r => max (Cc r) 0) (fun _ => le_max_right _ _) hrR)
  have hCar0 : max (Ca r) 0 ≤ Cam := single_le_sum_range (fun r => max (Ca r) 0) (fun _ => le_max_right _ _) hrR
  have hCar : Ca r ≤ Cam := (le_max_left _ _).trans hCar0
  have hs : 0 ≤ η * M := mul_nonneg hη.le hM
  have hRf : ((r.factorial : ℝ)) ^ 2 ≤ ((R.factorial : ℝ)) ^ 2 := by
    have : (r.factorial : ℝ) ≤ R.factorial := by exact_mod_cast Nat.factorial_le hrR
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  set cst : ℝ := (r.factorial : ℝ) ^ 2 * (Lr : ℝ) ^ (Cm * (η * M)) with hcst
  have hLr1 : (1 : ℝ) ≤ Lr := by exact_mod_cast hLr0
  have hcst0 : 0 ≤ cst := by rw [hcst]; have := Real.rpow_nonneg (show (0 : ℝ) ≤ Lr by linarith) (Cm * (η * M)); positivity
  let f : ArtinGalois.Pair.Dat k → ℝ≥0∞ := fun x => if d x = 0 then ⊤ else ENNReal.ofReal cst
  have hfm : Measurable f := Measurable.ite hms measurable_const measurable_const
  have hfint : ∫⁻ x, f x * ‖d x‖₊ ∂ν = ENNReal.ofReal cst * ∫⁻ x, (‖d x‖₊ : ℝ≥0∞) ∂ν := by
    rw [← lintegral_const_mul _ hmd.nnnorm.coe_nnreal_ennreal]
    refine lintegral_congr fun x => ?_
    by_cases hdx : d x = 0 <;> simp [f, hdx]
  refine ⟨f, hfm, ?_, ?_⟩
  · by_cases h0 : slice g _ r (S.Φ i 0) M t = 0
    · have hH0 := hH
      have hSM0 := hSM
      rw [h0, P_zero] at hH0 hSM0
      have hd0 := ae_zero_of_zero (g.Z r) Sg ν d hSM0
        (hA r hr0 Sg 0 1 0 hU hH0 one_pos (fun _ _ _ _ => rfl) le_rfl (by
          intro l hl
          rw [der_zero]
          refine ⟨continuous_const, by simp, fun _ a g' => ?_⟩
          simpa using differentiableAt_const (c := (0 : ℂ)) (x := (0 : ℝ)))).2
      filter_upwards [hd0] with x hx
      simp [f, hx]
    · obtain ⟨hq, L', Sg', hL'0, hL'b, -, -, hLev', hSob⟩ := hsupp t h0
      have hae := hCC r hr0 Sg _ Lr _ ν d hU hH hLr0 hLrLev (sobolev_mono_order _ hjcr hSob) hSM
      filter_upwards [hae, hSM.2.2.2.1] with x hx1 hx2
      by_cases hdx : d x = 0
      · simp [f, hdx]
      · obtain ⟨S', hS'⟩ := hx2
        have hp := hx1 hdx S' hS'
        simp only [f, hdx, if_false]
        refine (hConf htree k k' L K hSt T r Sg x S' (η * M) hS').trans (ENNReal.ofReal_le_ofReal ?_)
        have hprod0 : 0 ≤ ∏ a, finiteConductor (S'.f a) :=
          Finset.prod_nonneg fun a _ => by linarith [one_le_finiteConductor (S'.f a)]
        rw [hcst]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (∏ a, finiteConductor (S'.f a)) ^ (η * M) ≤ ((Lr : ℝ) ^ Cc r) ^ (η * M) := Real.rpow_le_rpow hprod0 hp hs
          _ = (Lr : ℝ) ^ (Cc r * (η * M)) := by rw [← Real.rpow_mul (by linarith)]
          _ ≤ (Lr : ℝ) ^ (Cm * (η * M)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (mul_le_mul_of_nonneg_right hCcr hs)
  · rw [hfint]
    by_cases h0 : slice g _ r (S.Φ i 0) M t = 0
    · have hH0 := hH
      have hSM0 := hSM
      rw [h0, P_zero] at hH0 hSM0
      have hd0 := ae_zero_of_zero (g.Z r) Sg ν d hSM0
        (hA r hr0 Sg 0 1 0 hU hH0 one_pos (fun _ _ _ _ => rfl) le_rfl (by
          intro l hl
          rw [der_zero]
          refine ⟨continuous_const, by simp, fun _ a g' => ?_⟩
          simpa using differentiableAt_const (c := (0 : ℂ)) (x := (0 : ℝ)))).2
      have hz : ∫⁻ x, (‖d x‖₊ : ℝ≥0∞) ∂ν = 0 := by
        rw [lintegral_eq_zero_iff hmd.nnnorm.coe_nnreal_ennreal]
        filter_upwards [hd0] with x hx
        simp [hx]
      rw [hz, mul_zero]
      exact bot_le
    · obtain ⟨hq, L', Sg', hL'0, hL'b, -, -, hLev', hSob⟩ := hsupp t h0
      have hLv1 : (1 : ℝ) ≤ Lv := Nat.one_le_cast.mpr hSize.pos
      have hQ0 : 0 < t.Q := Q_pos t
      have hm1 : (1 : ℝ) ≤ max 1 t.Q := le_max_left _ _
      have hL'1 : (1 : ℝ) ≤ L' := Nat.one_le_cast.mpr hL'0
      have hP1 : (1 : ℝ) ≤ Lv * max 1 t.Q := by nlinarith
      have hCS : 0 < CS := by
        by_contra hc
        push Not at hc
        have : CS * ((Lv : ℝ) * max 1 t.Q) ^ OS ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg (by linarith) _)
        linarith
      have hXO : 1 ≤ Tw.X i.1 ^ Op := Real.one_le_rpow hX1 (le_max_right _ _)
      have hBsz0 : (0 : ℝ) ≤ max (Cs * Tw.X i.1 ^ O) 1 := le_trans zero_le_one (le_max_right _ _)
      have hLvX : (Lv : ℝ) ≤ Cy * Tw.X i.1 ^ Op := by
        calc (Lv : ℝ) ≤ Cs * Tw.X i.1 ^ O := hLv
          _ ≤ Cy * Tw.X i.1 ^ O := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ Cy * Tw.X i.1 ^ Op :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) (by linarith)
      have hBsz : max (Cs * Tw.X i.1 ^ O) 1 ≤ Cy * Tw.X i.1 ^ Op := by
        refine max_le ?_ (one_le_mul_of_one_le_of_one_le hCy hXO)
        calc Cs * Tw.X i.1 ^ O ≤ Cy * Tw.X i.1 ^ O :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ Cy * Tw.X i.1 ^ Op :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) (by linarith)
      have hB0 : 0 ≤ CS * max (Cs * Tw.X i.1 ^ O) 1 * ((Lv : ℝ) * max 1 t.Q) ^ OS * t.Q ^ (-M) := by
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ Lv * max 1 t.Q by linarith) OS
        have := Real.rpow_nonneg hQ0.le (-M)
        positivity
      have hΦ : S.Φ i 0 = S.Φa * S.Φf i 0 := rfl
      rw [← hΦ] at hLev' hSob
      have uniformSliceProperty := hA r hr0 Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) L'
        (CS * max (Cs * Tw.X i.1 ^ O) 1 * ((Lv : ℝ) * max 1 t.Q) ^ OS * t.Q ^ (-M)) hU hH hL'0 hLev' hB0
        (sobolev_mono_order _ hjar hSob)
      have htv := total_variation_le (g.Z r) Sg _ _ ν d hSM uniformSliceProperty.1 uniformSliceProperty.2
      have hβ := alg_beta (Tw.X i.1) t.Q Lv (max (Cs * Tw.X i.1 ^ O) 1) L' CS (Ca r) Cam OS OSp Op Cy M hX1 hQ0 hLv1
        hLvX hBsz0 hBsz hCy (le_max_right _ _) hL'1 hL'b hCar (hCam0) (le_max_left _ _) (le_max_right _ _)
      have hqe : Tv ^ e / Cy ≤ t.Q := by
        have h := hq
        rw [Real.rpow_neg hT0.le, mul_inv, inv_inv] at h
        rwa [div_eq_inv_mul]
      have hα := alg_alpha Tv t.Q e Cy K₁ c₁ c₂ Lr M η Cm hT hCy hQ0 hqe
        (by rw [hedef]; exact mul_nonneg (Nat.cast_nonneg _) (by
          have : (r : ℝ) ≤ n := by exact_mod_cast hrR.trans hn
          linarith)) hM hCm0 hη.le hsm hLr1 hLrb
      have hOSp0 : 0 ≤ OSp := le_max_right _ _
      have hOp0 : 0 ≤ Op := le_max_right _ _
      have hq1 : 0 ≤ OSp * (Cam + 1) := mul_nonneg hOSp0 (by linarith)
      have hq2 : 0 ≤ Op * (1 + OSp * (Cam + 1)) := mul_nonneg hOp0 (by linarith)
      have hu0 : 0 ≤ max (Ca r) 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)) := by
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ max CS 1 by linarith [le_max_right CS 1]) (Cam + 1)
        have := Real.rpow_nonneg hCy0.le (1 + OSp * (Cam + 1))
        have := le_max_right (Ca r) 0
        positivity
      have huU : max (Ca r) 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)) ≤
          Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)) := by
        have a1 := Real.rpow_nonneg (show (0 : ℝ) ≤ max CS 1 by linarith [le_max_right CS 1]) (Cam + 1)
        have a2 := Real.rpow_nonneg hCy0.le (1 + OSp * (Cam + 1))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCar0 a1) a2
      have hz0 : 0 ≤ (Lr : ℝ) ^ (Cm * (η * M)) * t.Q ^ (-M) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hQ0.le _)
      have hγ := alg_gamma ((r.factorial : ℝ) ^ 2) ((R.factorial : ℝ) ^ 2)
        (max (Ca r) 0 * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)))
        (Cam * max CS 1 ^ (Cam + 1) * Cy ^ (1 + OSp * (Cam + 1)))
        ((Lr : ℝ) ^ (Cm * (η * M)) * t.Q ^ (-M)) _ (Tw.X i.1) (max 1 t.Q)
        (Op * (1 + OSp * (Cam + 1))) (OSp * (Cam + 1)) (Op * (1 + OSp * (Cam + 1)) + OSp * (Cam + 1))
        (by positivity) hRf hu0 huU hX1 hm1 (by linarith) (by linarith) hz0 hα
      calc ENNReal.ofReal cst * ∫⁻ x, (‖d x‖₊ : ℝ≥0∞) ∂ν
          ≤ ENNReal.ofReal cst * ENNReal.ofReal (Ca r * (L' : ℝ) ^ Ca r *
              (CS * max (Cs * Tw.X i.1 ^ O) 1 * ((Lv : ℝ) * max 1 t.Q) ^ OS * t.Q ^ (-M))) := by gcongr
        _ = ENNReal.ofReal (cst * (Ca r * (L' : ℝ) ^ Ca r *
              (CS * max (Cs * Tw.X i.1 ^ O) 1 * ((Lv : ℝ) * max 1 t.Q) ^ OS * t.Q ^ (-M)))) :=
            (ENNReal.ofReal_mul hcst0).symm
        _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_mul_of_nonneg_left hβ hcst0).trans ?_
          refine le_trans (le_of_eq ?_) (hγ.trans (le_of_eq ?_))
          · rw [hcst]; ring
          · ring

end ArtinGaloisProofs.a12_l4n
