import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMajorantDecay
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.SD

variable {k : Fld} [NumberField k] [IsCMField k]

theorem slice_eq (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r) :
    slice g N r Φ M t a = ∫ b, SliceIntegrand g N r Φ M t a b ∂meas g N r := by
  unfold slice SliceIntegrand
  rw [integral_const_mul]
  by_cases h : cnd t a
  · have h' : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v) := h
    rw [if_pos h', if_pos h]
    unfold GlobalChoices.H
    rw [mul_assoc, show ∀ x y z : ℂ, x * (y * z) = x * z * y from fun x y z => by ring]
    rfl
  · have h' : ¬ ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v) := h
    rw [if_neg h', if_neg h, zero_mul]

theorem eT_zero {r : ℕ} (a : RamanujanSelberg.G k r) (x : LieAlgebraBasisIndex k r) : eT a x 0 = a := by
  unfold eT
  have : (Matrix.isUnit_exp (((0 : ℝ) : ℂ) • x.X)).unit = 1 := by
    ext1; simp
  rw [this, map_one, mul_one]


theorem eT_add {r : ℕ} (a : RamanujanSelberg.G k r) (x : LieAlgebraBasisIndex k r) (s h : ℝ) : eT (eT a x s) x h = eT a x (s + h) := by
  unfold eT
  rw [mul_assoc, ← map_mul]
  congr 2
  ext1
  simp only [Units.val_mul, IsUnit.unit_spec]
  rw [show (((s + h : ℝ) : ℂ) • x.X) = ((s : ℂ) • x.X) + ((h : ℂ) • x.X) by push_cast; rw [add_smul]]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl x.X).smul_left (s : ℂ)).smul_right (h : ℂ))).symm

theorem der_cons {r : ℕ} (x : LieAlgebraBasisIndex k r) (d : List (LieAlgebraBasisIndex k r)) (F : RamanujanSelberg.G k r → ℂ) (a : RamanujanSelberg.G k r) :
    der (x :: d) F a = deriv (fun s : ℝ => der d F (eT a x s)) 0 := rfl

theorem kDom : DifferentiationUnderIntegral₂ := by
  intro k _ _ r β _ μ G j hmeas hdiff hdom d
  induction d with
  | nil => intro _ a; rfl
  | cons x d ih =>
    intro hlen a
    have hl : d.length ≤ j := by simp at hlen; omega
    have hl' : d.length < j := by simp at hlen; omega
    have ih' : der d (fun a' => ∫ b, G a' b ∂μ) = fun a' => ∫ b, der d (fun a'' => G a'' b) a' ∂μ :=
      funext (ih hl)
    rw [der_cons, ih']
    obtain ⟨Bd, hBi, hBb⟩ := hdom d hl a
    obtain ⟨Bd', hBi', hBb'⟩ := hdom (x :: d) hlen a
    have hs : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hF_int : Integrable (fun b => der d (fun a'' => G a'' b) (eT a x 0)) μ := by
      refine hBi.mono' (hmeas d hl _) (ae_of_all _ fun b => ?_)
      exact hBb x 0 (by simp) b
    have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s b => der d (fun a'' => G a'' b) (eT a x s))
      (F' := fun s b => der (x :: d) (fun a'' => G a'' b) (eT a x s)) hs
      (Eventually.of_forall fun s => hmeas d hl _) hF_int (hmeas (x :: d) hlen _)
      (ae_of_all _ fun b s hs' => hBb' x s (abs_le.mpr hs') b) hBi'
      (ae_of_all _ fun b s _ => by
        have h1 := (hdiff d hl' x (eT a x s) b).hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ => der d (fun a'' => G a'' b) (eT (eT a x s) x (u - s)))
            (deriv (fun h : ℝ => der d (fun a'' => G a'' b) (eT (eT a x s) x h)) 0) s := by
          have h1' : HasDerivAt (fun h : ℝ => der d (fun a'' => G a'' b) (eT (eT a x s) x h))
              (deriv (fun h : ℝ => der d (fun a'' => G a'' b) (eT (eT a x s) x h)) 0) (s - s) := by
            rw [sub_self]; exact h1
          exact h1'.comp_sub_const s s
        have h3 : (fun u : ℝ => der d (fun a'' => G a'' b) (eT (eT a x s) x (u - s))) =
            fun u => der d (fun a'' => G a'' b) (eT a x u) := by
          funext u; rw [eT_add, add_sub_cancel]
        rw [h3] at h2
        exact h2)
    rw [H.2.deriv, eT_zero]


theorem ab_nonneg {r : ℕ} (a : RamanujanSelberg.G k r) : 0 ≤ ab a := by
  unfold ab
  refine mul_nonneg (finprod_nonneg fun w => ?_) (Finset.prod_nonneg fun w _ => by positivity)
  unfold localAbsDet; positivity

theorem zero_le_TB (g : GlobalChoices k) (N r : ℕ) (b : SliceIntegrationDomain g N r) : 0 ≤ ArchimedeanRowSize g N r b := by
  unfold ArchimedeanRowSize
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => ?_
  split_ifs <;> positivity

theorem mnorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm; positivity

theorem Maj_mono (g : GlobalChoices k) (N r : ℕ) (Φf : RamanujanSelberg.G k N → ℂ) (M κ : ℝ) {i j : ℕ} (hij : i ≤ j) (t : ValuationSlice k)
    (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r) : IntegrandDerivativeMajorant g N r Φf M κ i t a b ≤ IntegrandDerivativeMajorant g N r Φf M κ j t a b := by
  unfold IntegrandDerivativeMajorant
  have h1 : 0 ≤ (if cnd t a then ab a ^ (((N : ℝ) - r - 1) / 2 + M) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (ab_nonneg a) _
    · exact le_rfl
  have h2 : 0 ≤ (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g N r a b)) ^ (-κ)) :=
    Finset.prod_nonneg fun w _ => Real.rpow_nonneg (mnorm_nonneg _) _
  have h3 : (1 + ArchimedeanRowSize g N r b) ^ i ≤ (1 + ArchimedeanRowSize g N r b) ^ j :=
    pow_le_pow_right₀ (by linarith [zero_le_TB g N r b]) hij
  have h4 := mul_le_mul_of_nonneg_left h3 h1
  have h5 := mul_le_mul_of_nonneg_right h4 h2
  exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

theorem Maj_nonneg (g : GlobalChoices k) (N r : ℕ) (Φf : RamanujanSelberg.G k N → ℂ) (M κ : ℝ) (j : ℕ) (t : ValuationSlice k)
    (a : RamanujanSelberg.G k r) (b : SliceIntegrationDomain g N r) : 0 ≤ IntegrandDerivativeMajorant g N r Φf M κ j t a b := by
  unfold IntegrandDerivativeMajorant
  have h1 : 0 ≤ (if cnd t a then ab a ^ (((N : ℝ) - r - 1) / 2 + M) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (ab_nonneg a) _
    · exact le_rfl
  have h2 : 0 ≤ (∏ w : InfinitePlace k, ArtinGalois.KA.entrywiseNorm (cI w (sP g N r a b)) ^ (-κ)) :=
    Finset.prod_nonneg fun w _ => Real.rpow_nonneg (mnorm_nonneg _) _
  have h3 : 0 ≤ (1 + ArchimedeanRowSize g N r b) ^ j := pow_nonneg (by linarith [zero_le_TB g N r b]) _
  positivity

end ArtinGaloisProofs.SliceMajorantDecay
namespace ArtinGaloisProofs.SliceMajorantDecay
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.SD

theorem slice_decay_of_pieces (hD : DifferentiationUnderIntegral₂) (hP : IntegrandPointwiseDifferentiable) (hI : MajorantIntegralBound) : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDecayOfArchimedeanRegularity := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDecayOfArchimedeanRegularity ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDecayBoundOfUnimodular ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceDecayBound
  intro hAR hU hCS k _ _ g n hBF K
  obtain ⟨O', M₁, hI1⟩ := hI hAR hU hCS k g n hBF K
  obtain ⟨κP, hP1⟩ := hP hAR hU hCS k g n hBF
  refine ⟨O', M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κI, hI2⟩ := hI1 M₀ hM₀
  refine ⟨max κP ⌈κI⌉₊, fun κ hκ l Φa hA M hM1 hM2 j hj => ?_⟩
  obtain ⟨CP, hP2⟩ := hP1 κ (le_of_max_le_left hκ) l Φa hA M j
  have hκI : κI ≤ (κ : ℝ) := (Nat.le_ceil κI).trans (by exact_mod_cast le_of_max_le_right hκ)
  obtain ⟨CI, hI3⟩ := hI2 κ hκI M hM1 hM2 j hj
  refine ⟨max CP 0 * CI, fun Φf B Lv y hB hfin hS r hr t _ d hd a => ?_⟩
  have key := hP2 Φf B Lv y hB hfin hS r hr t
  have bnd : ∀ d' : List (LieAlgebraBasisIndex k r), d'.length ≤ j → ∀ a' b, ∀ Bd : SliceIntegrationDomain g (2 * n + 1) r → ℝ,
      IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ j t a' b ≤ Bd b →
      ‖der d' (fun a'' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a'' b) a'‖ ≤ max CP 0 * Bd b := by
    intro d' hd' a' b Bd hB'
    calc _ ≤ CP * IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ d'.length t a' b := (key d' hd').1 a' b
      _ ≤ max CP 0 * IntegrandDerivativeMajorant g (2 * n + 1) r Φf M κ j t a' b :=
          mul_le_mul (le_max_left _ _) (Maj_mono _ _ _ _ _ _ hd' _ _ _) (Maj_nonneg _ _ _ _ _ _ _ _ _ _)
            (le_max_right _ _)
      _ ≤ max CP 0 * Bd b := mul_le_mul_of_nonneg_left hB' (le_max_right _ _)
  have dom : ∀ d' : List (LieAlgebraBasisIndex k r), d'.length ≤ j → ∀ a', ∃ Bd : SliceIntegrationDomain g (2 * n + 1) r → ℝ,
      Integrable Bd (meas g (2 * n + 1) r) ∧ ∀ (x : LieAlgebraBasisIndex k r) (s : ℝ), |s| ≤ 1 → ∀ b,
        ‖der d' (fun a'' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a'' b) (eT a' x s)‖ ≤ Bd b := by
    intro d' hd' a'
    obtain ⟨Bd, hBi, hBb, -⟩ := hI3 Φf B Lv y hB hfin hS r hr t a'
    exact ⟨fun b => max CP 0 * Bd b, hBi.const_mul _, fun x s hs b => bnd d' hd' _ b Bd (hBb x s hs b)⟩
  have hder := hD k r _ (meas g (2 * n + 1) r) (fun a' b => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b) j
    (fun d' hd' a' => (key d' hd').2.1 a') (fun d' hd' x a' b => (key d' hd'.le).2.2 hd' x a' b) dom d hd a
  rw [show slice g (2 * n + 1) r (Φa * Φf) M t =
      fun a' => ∫ b, SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a' b ∂meas g (2 * n + 1) r from funext (slice_eq _ _ _ _ _ _),
    hder]
  obtain ⟨Bd, hBi, hBb, hBI⟩ := hI3 Φf B Lv y hB hfin hS r hr t a
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace k))
  have hr1 : 0 < r := (Finset.mem_Icc.mp hr).1
  let x : LieAlgebraBasisIndex k r := (w, ⟨0, hr1⟩, ⟨0, hr1⟩, true)
  have hpt : ∀ b, ‖der d (fun a'' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a'' b) a‖ ≤ max CP 0 * Bd b := by
    intro b
    refine bnd d hd a b Bd ?_
    have := hBb x 0 (by simp) b
    rwa [eT_zero] at this
  calc ‖∫ b, der d (fun a'' => SliceIntegrand g (2 * n + 1) r (Φa * Φf) M t a'' b) a ∂meas g (2 * n + 1) r‖
      ≤ ∫ b, max CP 0 * Bd b ∂meas g (2 * n + 1) r :=
        norm_integral_le_of_norm_le (hBi.const_mul _) (ae_of_all _ hpt)
    _ = max CP 0 * ∫ b, Bd b ∂meas g (2 * n + 1) r := integral_const_mul _ _
    _ ≤ max CP 0 * (CI * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M) * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a) :=
        mul_le_mul_of_nonneg_left hBI (le_max_right _ _)
    _ = max CP 0 * CI * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M) * ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight K a := by ring

end ArtinGaloisProofs.SliceMajorantDecay
