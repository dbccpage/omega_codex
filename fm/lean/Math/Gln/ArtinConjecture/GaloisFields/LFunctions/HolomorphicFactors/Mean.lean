import Gln.ArtinConjecture.GaloisFields.LFunctions.HolomorphicFactors.UniformDataBound
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.GroupMeanBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {h : ℕ}

theorem mul_pow_mem_lenK (hP : MeanValueSeriesProperties.Poly) (hW : W.Ax c) {f b : W.K → ℂ} {l lb : ℝ} (hf : f ∈ W.LenK i l)
    (hb : b ∈ W.LenK i lb) : ∀ k : ℕ, f * b ^ k ∈ W.LenK i (l * lb ^ k)
  | 0 => by simpa using hf
  | k + 1 => by
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (((hP B c W hW.pl hW.a3).2 i).2.2.2.1 _ _ (mul_pow_mem_lenK hP hW hf hb k)).2.2.2.2 _ _ hb

theorem nrmK_two_le_of_forall_norm_le [IsProbabilityMeasure W.μK] {f : W.K → ℂ} {s : ℝ} (hs : 0 ≤ s) (hf : ∀ g, ‖f g‖ ≤ s) :
    W.integralLpNorm 2 f ≤ s := by
  have h1 : ∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK ≤ s ^ (2 : ℝ) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun g => by positivity) (integrable_const (s ^ (2 : ℝ)))
      (ae_of_all _ fun g => ?_)).trans (le_of_eq (by simp))
    exact Real.rpow_le_rpow (norm_nonneg _) (hf g) (by norm_num)
  unfold TowerWithFamilies.integralLpNorm
  refine (Real.rpow_le_rpow (integral_nonneg fun g => by positivity) h1 (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hs]
  norm_num

def IsAdmissibleMeanData (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (y' M : ℝ) (A : (Fin h → ℂ) → (Fin h → ℂ) → B.P → ℂ) : Prop :=
  (∀ p, Continuous fun z : (Fin h → ℂ) × (Fin h → ℂ) => A z.1 z.2 p) ∧
  (∀ z ∈ StripLineRegion Finset.univ (2 * W.ι i) (2 * y' + 2 * W.ι i), ∀ z' ∈ StripLineRegion Finset.univ (2 * W.ι i) (2 * y' + 2 * W.ι i),
    ∀ p, ‖A z z' p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) ∧
  ∀ z z' k p, Differentiable ℂ (fun w => A (Function.update z k w) z' p) ∧
    Differentiable ℂ fun w => A z (Function.update z' k w) p

theorem update_mem_rg_of_mem_strip {a b : ℝ} {z : Fin h → ℂ} (hz : z ∈ StripLineRegion Finset.univ a b) {w : ℂ} (hw : w ∈ strip a b) (k : Fin h) :
    Function.update z k w ∈ StripLineRegion Finset.univ a b := by
  intro a'
  simp only [Finset.mem_univ, if_true]
  rcases eq_or_ne a' k with rfl | hne
  · simpa using ⟨hw.1.le, hw.2.le⟩
  · simpa [hne] using hz a'

theorem core (hApi : MeanValueSeriesProperties.MeanValueBasicProperties) (h71 : LabelledConfigurationBounds.BiasLengthSymmetrySize₂) (B : Base) (c : Consts) (Y : Set (Option B.Form)) (h : ℕ)
    (e₂ e₃ : ℝ) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) : ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TowerWithFamilies B, W.Ax c → ∀ M : ℝ, W.EventuallyWithUniformConstant fun i K =>
      ∀ (ψ : Fin h → Option B.Form) (u u' : ℂ) (y' : ℝ) (f : W.Pt i → ℂ) (cf : List (Ptc B)) (k k' : ℕ)
        (υ₁ α₁ υ₂ α₂ : ℝ), Std W c i ψ Y c.y e₃ u u' y' f cf k k' →
        ∀ A : (Fin h → ℂ) → (Fin h → ℂ) → B.P → ℂ, IsAdmissibleMeanData W c i y' M A →
        ∃ H : (Fin h → ℂ) → (Fin h → ℂ) → ℂ,
          Good (2 * W.ι i) (2 * y' + 2 * W.ι i) (K * W.T i ^ C * ((1 + |υ₁|) * (1 + |υ₂|)) ^ C) C H ∧
          ∀ z z', H z z' = W.mean i (PowerWeightedFunction W c i y' e₂ u u' f k k' υ₁ α₁ υ₂ α₂ z z') (A z z') := by
  obtain ⟨hMono, -, hPoly, -, hMeanStatement, -, hPt⟩ := hApi
  obtain ⟨C', hC'⟩ := h71 c e₂ he₂
  set D' := max C' 0
  have hD' : 0 ≤ D' := le_max_right _ _
  refine ⟨8 * e₃ + 4 * c.A * (2 * e₂ + D'), by positivity, fun W hW M => ?_⟩
  obtain ⟨K₀, T₁, -, h1⟩ := hC' B W hW 1
  obtain ⟨Ks₀, hsup⟩ := hW.a3.sup
  obtain ⟨K32₀, h32⟩ := hW.a3.l32 M
  set K₁ := max K₀ 1
  set Ks := max Ks₀ 1
  set K32 := max K32₀ 1
  have hK₁ : 1 ≤ K₁ := le_max_right _ _
  have hKs : 1 ≤ Ks := le_max_right _ _
  have hK32 : 1 ≤ K32 := le_max_right _ _
  set S₂ := ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ))
  refine ⟨K32 * Ks * (Ks * K₁ * K₁ * K₁) ^ (4 * c.A) * Real.exp (M ^ 2 * S₂ / 2), T₁, by positivity,
    fun i hi ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ hstd A hA => ?_⟩
  obtain ⟨-, -, -, -, -, hy0, hy, hfL, hfn, hk, hk', -, -⟩ := hstd
  obtain ⟨hcont, hAb, hdiff⟩ := hA
  obtain ⟨o, -, -, hP⟩ := hPt B c W hW i
  have : IsProbabilityMeasure W.μK := (hPoly B c W hW.pl hW.a3).1
  have hmono := (hMono B.toPlaces hW.pl)
  have hT1 : 1 ≤ W.T i := by linarith [hW.T1 i]
  have hT0 : 0 < W.T i := by linarith
  have hι : 0 ≤ W.ι i := by have := Real.log_nonneg hT1; unfold TowerWithFamilies.ι TowerWithFamilies.𝓛; positivity
  have hX : 1 ≤ W.X i := one_le_pow₀ hT1
  have hb : ∀ (v : ℂ) (υ : ℝ), ∃ b : W.K → ℂ,
      b = (fun g => bias W c i e₂ (sh (part 0 (W.X i ^ c.A) W.φ) (v + CoefficientwiseIntegralClaims.lυ W i y' v ((υ, 0, 0) : LineParameters h))) (o, g)) ∧
      b ∈ W.LenK i (K₁ * W.T i ^ e₂) ∧ ∀ g, ‖b g‖ ≤ Ks * (K₁ * W.T i ^ e₂) * (K₁ * W.T i ^ D') := by
    intro v υ
    have htame : Tame W c i 1 (part 0 (W.X i ^ c.A) W.φ) := by
      refine ⟨1, fun _ => 1, fun _ => W.φ, fun _ => 0, fun _ => Set.Ioc 0 (W.X i ^ c.A), le_rfl,
        fun _ => ⟨Or.inl rfl, le_rfl, Set.ordConnected_Ioc, Or.inl rfl⟩, ?_⟩
      funext p
      simp [part, sh, Set.mem_Ioc]
    have hre : (v + CoefficientwiseIntegralClaims.lυ W i y' v ((υ, 0, 0) : LineParameters h)).re = y' + W.ι i := by simp [CoefficientwiseIntegralClaims.lυ]
    obtain ⟨hl, hn⟩ := (h1 i hi).2 _ htame (v + CoefficientwiseIntegralClaims.lυ W i y' v ((υ, 0, 0) : LineParameters h))
      (Or.inr ⟨by rw [hre]; linarith, fun p hp => by simp [part, not_le.2 hp]⟩)
    have hle : K₀ * W.T i ^ e₂ ≤ K₁ * W.T i ^ e₂ := by gcongr; exact le_max_left _ _
    have hl' := ((hP _).2.1 _).1 (((hPoly B c W hW.pl hW.a3).2 i).2.1 hle hl)
    refine ⟨_, rfl, hl', fun g => ?_⟩
    have h2 : 1 ≤ K₁ * W.T i ^ e₂ := one_le_mul_of_one_le_of_one_le hK₁ (Real.one_le_rpow hT1 he₂)
    refine (hsup i _ h2 _ hl' g).trans ?_
    rw [(hP _).1 2] at hn
    have hn0 : 0 ≤ W.integralLpNorm 2 fun g => bias W c i e₂
        (sh (part 0 (W.X i ^ c.A) W.φ) (v + CoefficientwiseIntegralClaims.lυ W i y' v ((υ, 0, 0) : LineParameters h))) (o, g) :=
      Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
    refine mul_le_mul (by gcongr; exact le_max_left _ _) (hn.trans ?_) hn0 (by positivity)
    calc K₀ * W.T i ^ C' * W.X i ^ (-(v + CoefficientwiseIntegralClaims.lυ W i y' v ((υ, 0, 0) : LineParameters h)).re / 2)
        ≤ K₁ * W.T i ^ D' * 1 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_left _ _
          · exact Real.rpow_le_one_of_one_le_of_nonpos hX (by rw [hre]; linarith)
      _ = _ := mul_one _
  obtain ⟨b₁, eb₁, hb₁, nb₁⟩ := hb u υ₁
  obtain ⟨b₂, eb₂, hb₂, nb₂⟩ := hb u' υ₂
  set l₀ := (W.T i ^ e₃) ^ 4 with hl₀d
  set lb := K₁ * W.T i ^ e₂ with hlbd
  set nb := Ks * lb * (K₁ * W.T i ^ D') with hnbd
  have hl₀ : 1 ≤ l₀ := one_le_pow₀ (Real.one_le_rpow hT1 he₃)
  have hlb : 1 ≤ lb := one_le_mul_of_one_le_of_one_le hK₁ (Real.one_le_rpow hT1 he₂)
  have hnb : 1 ≤ nb := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKs hlb)
    (one_le_mul_of_one_le_of_one_le hK₁ (Real.one_le_rpow hT1 hD'))
  set fS : W.K → ℂ := fun g => f (o, g)
  have hfS : fS ∈ W.LenK i l₀ := ((hP f).2.1 _).1 hfL
  have hb₂' : star b₂ ∈ W.LenK i lb := (((hPoly B c W hW.pl hW.a3).2 i).2.2.2.1 _ _ hb₂).2.2.1
  set F : W.K → ℂ := fS * b₁ ^ k * star b₂ ^ k'
  set L := l₀ * lb ^ k * lb ^ k'
  have hF : F ∈ W.LenK i L := mul_pow_mem_lenK hPoly hW (mul_pow_mem_lenK hPoly hW hfS hb₁ k) hb₂' k'
  have hL : 1 ≤ L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl₀ (one_le_pow₀ hlb)) (one_le_pow₀ hlb)
  have hFn : W.integralLpNorm 2 F ≤ Ks * l₀ * nb ^ (4 * c.A) := by
    refine nrmK_two_le_of_forall_norm_le (by positivity) fun g => ?_
    have hfg : ‖fS g‖ ≤ Ks * l₀ := by
      refine (hsup i _ hl₀ _ hfS g).trans ?_
      rw [(hP f).1 2] at hfn
      calc Ks₀ * l₀ * W.integralLpNorm 2 fS ≤ Ks * l₀ * 1 :=
            mul_le_mul (by gcongr; exact le_max_left _ _) hfn
              (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
        _ = _ := mul_one _
    calc ‖F g‖ = ‖fS g‖ * ‖b₁ g‖ ^ k * ‖b₂ g‖ ^ k' := by simp [F]
      _ ≤ Ks * l₀ * nb ^ k * nb ^ k' := by gcongr <;> first | exact nb₁ g | exact nb₂ g
      _ ≤ Ks * l₀ * nb ^ (4 * c.A) := by
          rw [mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnb (by omega)) (by positivity)
  obtain ⟨-, -, -, hmc, hmd⟩ := (hMeanStatement B c W hW.pl hW.a3).2 i L hL F hF
  refine ⟨fun z z' => W.placewiseMean i F (A z z'), ⟨?_, ?_⟩, ?_⟩
  · exact hmc _ _ (fun z : (Fin h → ℂ) × (Fin h → ℂ) => A z.1 z.2) M (fun p => (hcont p).continuousOn)
      fun z hz p => hAb z.1 hz.1 z.2 hz.2 p
  · intro z hz z' hz'
    refine ⟨?_, fun j => ⟨?_, ?_⟩⟩
    · have hball : A z z' ∈ {a : B.P → ℂ | ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)} := hAb z hz z' hz'
      have hsh : ∀ p, ‖sh (A z z') ((1 : ℝ) : ℂ) p‖ ^ 2 ≤ M ^ 2 * (nm p : ℝ) ^ (-(2 : ℝ)) := by
        intro p
        have hn1 := one_le_cast_nm hW.pl p
        have hnp : 0 < (nm p : ℝ) := by linarith
        have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hAb z hz z' hz' p)) (by positivity)
        have := bd_sh (u := ((1 : ℝ) : ℂ)) (y := -1) hW.pl hM p (hAb z hz z' hz' p)
          (by have := theta_pos c; simp; linarith)
        refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast ((nm p : ℝ) ^ (-(1 : ℝ))), ← Real.rpow_mul hnp.le]
        norm_num
      have hs2 : Summable fun p : B.P => (nm p : ℝ) ^ (-(2 : ℝ)) := hmono.2.2.1 2 (by norm_num)
      have hsum := Summable.of_nonneg_of_le (fun p => by positivity) hsh (hs2.mul_left (M ^ 2))
      have hnsq : nsq (sh (A z z') ((1 : ℝ) : ℂ)) ≤ M ^ 2 * S₂ :=
        (hsum.tsum_le_tsum hsh (hs2.mul_left _)).trans (le_of_eq tsum_mul_left)
      have hm := ((h32 i).2 L hL F hF).2 (A z z') hball 1 zero_le_one hsum
      have hn0 : 0 ≤ W.integralLpNorm 2 F := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
      have hLb : L ≤ l₀ * lb ^ (4 * c.A) := by
        simp only [L]
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlb (by omega)) (by positivity)
      have h2 : ‖W.placewiseMean i F (A z z')‖ ≤
          K32 * (Ks * l₀ * nb ^ (4 * c.A)) * (l₀ * lb ^ (4 * c.A)) * Real.exp (M ^ 2 * S₂ / 2) := by
        refine hm.trans ?_
        rw [Real.rpow_one]
        gcongr
        exact le_max_left _ _
      set C := 8 * e₃ + 4 * (c.A : ℝ) * (2 * e₂ + D') with hCd
      have e : K32 * (Ks * l₀ * nb ^ (4 * c.A)) * (l₀ * lb ^ (4 * c.A)) * Real.exp (M ^ 2 * S₂ / 2) =
          K32 * Ks * (Ks * K₁ * K₁ * K₁) ^ (4 * c.A) * Real.exp (M ^ 2 * S₂ / 2) * W.T i ^ C := by
        have hp : ∀ (x : ℝ) (n : ℕ), (W.T i ^ x) ^ n = W.T i ^ (x * n) := fun x n => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
        simp only [hl₀d, hnbd, hlbd, mul_pow, hp]
        have : W.T i ^ C = W.T i ^ (e₃ * (4 : ℕ)) * W.T i ^ (e₃ * (4 : ℕ)) *
            W.T i ^ (e₂ * (4 * c.A : ℕ)) * W.T i ^ (e₂ * (4 * c.A : ℕ)) * W.T i ^ (D' * (4 * c.A : ℕ)) := by
          simp only [← Real.rpow_add hT0]
          congr 1
          rw [hCd]; push_cast; ring
        rw [this]
        ring
      have hC0 : 0 ≤ C := by rw [hCd]; positivity
      have hυ : 1 ≤ ((1 + |υ₁|) * (1 + |υ₂|)) ^ C :=
        Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) hC0
      have hpr : ∀ w : Fin h → ℂ, 1 ≤ ∏ a, (1 + ‖w a‖) ^ C := fun w =>
        Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
          fun a _ => Real.one_le_rpow (by simp) hC0
      refine h2.trans (e.le.trans ?_)
      have hK : 0 ≤ K32 * Ks * (Ks * K₁ * K₁ * K₁) ^ (4 * c.A) * Real.exp (M ^ 2 * S₂ / 2) * W.T i ^ C := by
        positivity
      exact ((le_mul_of_one_le_right hK hυ).trans (le_mul_of_one_le_right (by positivity) (hpr z))).trans
        (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans (hpr z))) (hpr z'))
    · exact hmd _ (fun w => A (Function.update z j w) z') M
        ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
        (fun p => (hdiff z z' j p).1.differentiableOn) fun w hw => hAb _ (update_mem_rg_of_mem_strip hz hw j) _ hz'
    · exact hmd _ (fun w => A z (Function.update z' j w)) M
        ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
        (fun p => (hdiff z z' j p).2.differentiableOn) fun w hw => hAb _ hz _ (update_mem_rg_of_mem_strip hz' hw j)
  · intro z z'
    rw [(hP _).2.2.1]
    refine congrArg (fun G : W.K → ℂ => W.placewiseMean i G (A z z')) ?_
    funext g
    simp only [F, fS, eb₁, eb₂, PowerWeightedFunction, CoefficientwiseIntegralClaims.bb, CoefficientwiseIntegralClaims.lυ, tz, tz', Pi.mul_apply, Pi.pow_apply, Pi.star_apply]

def blockDatumOfMean (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form) (s s' : Bool) (y' : ℝ) (u u' : ℂ)
    (cf : List (Ptc B)) (υ₁ α₁ υ₂ α₂ : ℝ) (z z' : Fin h → ℂ) : B.P → ℂ :=
  W.J cf + ((if s then aE W i ψ y' u υ₁ α₁ z else 0) + (if s' then aE' W i ψ y' u' υ₂ α₂ z' else 0))

theorem goodP_of_eq_mean (hH : Hyps) (Pc : Piece) (s s' : Bool)
    (heq : ∀ {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)
      (e₂ e₃ y' : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (cf : List (Ptc B)) (k k' : ℕ) (υ₁ α₁ υ₂ α₂ : ℝ)
      (z z' : Fin h → ℂ), (∀ a, (z a).re = 2 * y' + 2 * W.ι i) → (∀ a, (z' a).re = 2 * y' + 2 * W.ι i) →
      Pc W c i ψ e₂ e₃ y' u u' f cf k k' υ₁ α₁ υ₂ α₂ z z' =
        W.mean i (PowerWeightedFunction W c i y' e₂ u u' f k k' υ₁ α₁ υ₂ α₂ z z') (blockDatumOfMean W i ψ s s' y' u u' cf υ₁ α₁ υ₂ α₂ z z')) :
    ContinuesWithoutClearing Pc := by
  intro B c Y p _ hY _ h e₂ e₃ he₂ he₃
  obtain ⟨C, hC, hcore⟩ := core hH.1.1 hH.2.1 B c Y h e₂ e₃ he₂ he₃
  refine ⟨C, hC, fun W hW => ?_⟩
  obtain ⟨Kb, hKb⟩ := exists_isUniformDataBound hW
  have hbar : ∀ q : B.P, nm (bar q) = nm q := fun q => ((hH.1.1.1 B.toPlaces hW.pl).1 q).2.1
  obtain ⟨K, T₀, hK, hk⟩ := hcore W hW ((2 * c.R + (2 * (h + 1) + 2 * (h + 1))) * Kb)
  refine ⟨K, T₀, hK, fun i hi ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ hstd => ?_⟩
  have hstd' := hstd
  obtain ⟨hψ, -, -, -, -, hy0, hy, -, -, -, -, hlen, hcf⟩ := hstd
  have hι : 0 ≤ W.ι i := by
    have := Real.log_nonneg (by linarith [hW.T1 i] : 1 ≤ W.T i); unfold TowerWithFamilies.ι TowerWithFamilies.𝓛; positivity
  have hAok : IsAdmissibleMeanData W c i y' ((2 * c.R + (2 * (h + 1) + 2 * (h + 1))) * Kb)
      (blockDatumOfMean W i ψ s s' y' u u' cf υ₁ α₁ υ₂ α₂) := by
    refine ⟨fun q => ?_, fun z hz z' hz' q => ?_, fun z z' j q => ⟨?_, ?_⟩⟩
    · have h1 := ((differentiable_aE (W := W) (i := i) hW.pl ψ y' u υ₁ α₁ q).continuous).comp
        (continuous_fst (X := Fin h → ℂ) (Y := Fin h → ℂ))
      have h2 := (aE'_cont (W := W) (i := i) hW.pl ψ y' u' υ₂ α₂ q).comp
        (continuous_snd (X := Fin h → ℂ) (Y := Fin h → ℂ))
      cases s <;> cases s' <;> simp [blockDatumOfMean] <;>
        first
          | exact continuous_const
          | exact continuous_const.add (h1.add h2)
          | exact continuous_const.add h1
          | exact continuous_const.add h2
    · have hz1 : ∀ a, 2 * W.ι i ≤ (z a).re := fun a => by have := hz a; simp at this; exact this.1
      have hz2 : ∀ a, 2 * W.ι i ≤ (z' a).re := fun a => by have := hz' a; simp at this; exact this.1
      have hK0 := hKb.1
      have g0 : ‖W.J cf q‖ ≤ 2 * (c.R : ℝ) * Kb * (nm q : ℝ) ^ (-c.ϑ / 2) :=
        (J_bd hW hKb hy0 hy cf (fun ξ hξ => ⟨(hcf ξ hξ).1, (hcf ξ hξ).2.1⟩) q).trans
          (by gcongr)
      have g1 : ‖(if s then aE W i ψ y' u υ₁ α₁ z else 0) q‖ ≤ 2 * (h + 1) * Kb * (nm q : ℝ) ^ (-c.ϑ / 2) := by
        cases s
        · simp; positivity
        · simpa using norm_aE_le hW.pl hbar hKb hY (fun a => (hψ a).1) hy0 hy hι u υ₁ α₁ hz1 q
      have g2 : ‖(if s' then aE' W i ψ y' u' υ₂ α₂ z' else 0) q‖ ≤ 2 * (h + 1) * Kb * (nm q : ℝ) ^ (-c.ϑ / 2) := by
        cases s'
        · simp; positivity
        · simpa using aE'_bd hW.pl hbar hKb hY (fun a => (hψ a).1) hy0 hy hι u' υ₂ α₂ hz2 q
      refine (norm_add_le _ _).trans ((add_le_add g0 ((norm_add_le _ _).trans (add_le_add g1 g2))).trans (le_of_eq ?_))
      ring
    · have h1 := differentiable_aE_update (W := W) (i := i) hW.pl ψ y' u υ₁ α₁ q z j
      cases s <;> simp [blockDatumOfMean, h1]
    · have h2 := differentiable_aE_prime_update (W := W) (i := i) hW.pl ψ y' u' υ₂ α₂ q z' j
      cases s' <;> simp [blockDatumOfMean, h2]
  obtain ⟨H, hg, he⟩ := hk i hi ψ u u' y' f cf k k' υ₁ α₁ υ₂ α₂ hstd' _ hAok
  exact ⟨H, hg, fun z z' hz hz' =>
    (he z z').trans (heq W c i ψ e₂ e₃ y' u u' f cf k k' υ₁ α₁ υ₂ α₂ z z' hz hz').symm⟩

theorem aZ_eq_aE (ψ : Fin h → Option B.Form) {y' : ℝ} (u : ℂ) (υ α : ℝ) {z : Fin h → ℂ}
    (hz : ∀ a, (z a).re = 2 * y' + 2 * W.ι i) : aZ W i ψ y' u υ α z = aE W i ψ y' u υ α z := by
  have e : CoefficientwiseIntegralClaims.lz W i y' (tz υ α z) = z := by
    funext a
    apply Complex.ext <;> simp [CoefficientwiseIntegralClaims.lz, tz, hz a]
  simp only [aZ, CoefficientwiseIntegralClaims.Θ, CoefficientwiseIntegralClaims.Θψ, e]
  rfl

theorem aZ'_eq (ψ : Fin h → Option B.Form) {y' : ℝ} (u : ℂ) (υ α : ℝ) {z : Fin h → ℂ}
    (hz : ∀ a, (z a).re = 2 * y' + 2 * W.ι i) : starThetaCoefficients W i ψ y' u υ α z = aE' W i ψ y' u υ α z := by
  have e : CoefficientwiseIntegralClaims.lz W i y' (tz' υ α z) = fun a => conj (z a) := by
    funext a
    apply Complex.ext <;> simp [CoefficientwiseIntegralClaims.lz, tz', hz a]
  simp only [starThetaCoefficients, CoefficientwiseIntegralClaims.Θ, CoefficientwiseIntegralClaims.Θψ, e]
  rfl

end ArtinGaloisProofs.GroupMeanBound

namespace ArtinGalois.BlockClearingSplit
open ArtinGaloisProofs.GroupMeanBound

theorem gMeanN_holds : GMeanN := fun hH =>
  ⟨goodP_of_eq_mean hH _ true true (by intros; simp [fourMeansPiece, blockDatumOfMean, aZ_eq_aE, aZ'_eq, *]),
   goodP_of_eq_mean hH _ true false (by intros; simp [pM1, blockDatumOfMean, aZ_eq_aE, *]),
   goodP_of_eq_mean hH _ false true (by intros; simp [powerWeightedMeanPiece, blockDatumOfMean, aZ'_eq, *]),
   goodP_of_eq_mean hH _ false false (by intros; simp [pM0, blockDatumOfMean])⟩

end ArtinGalois.BlockClearingSplit
end
