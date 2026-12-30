import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.FamilyEstimate
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section tower
variable {k : Fld} [NumberField k] [IsCMField k]

theorem q_two (w : RamanujanSelberg.Pl k) : (2 : ℝ) ≤ RamanujanSelberg.q w := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  show ((2 : ℕ) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
  exact_mod_cast (show 2 ≤ Ideal.absNorm w.asIdeal by omega)

theorem T_ge (Tw : Tower2 k) (e : ℕ) : (2 : ℝ) ^ e ≤ Tw.T e := by
  obtain ⟨w₀, hw₀⟩ := Tw.ne
  show (2 : ℝ) ^ e ≤ ∏ w ∈ Tw.Sd, (RamanujanSelberg.q w : ℝ) ^ e
  refine le_trans (pow_le_pow_left₀ (by norm_num) (q_two w₀) e) ?_
  rw [← Finset.mul_prod_erase _ _ hw₀]
  have h1 : (1 : ℝ) ≤ ∏ w ∈ Tw.Sd.erase w₀, (RamanujanSelberg.q w : ℝ) ^ e :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (by linarith [q_two w])
  have h2 : (0 : ℝ) ≤ (RamanujanSelberg.q w₀ : ℝ) ^ e := by have := q_two w₀; positivity
  nlinarith

theorem T_one (Tw : Tower2 k) (e : ℕ) : 1 ≤ Tw.T e := (one_le_pow₀ (by norm_num)).trans (T_ge Tw e)

theorem T_tendsto (Tw : Tower2 k) : Tendsto (fun i : Fam Tw => Tw.T i.1) (ArtinGalois.AutomorphicHeckeAnalysis.GrowingLevelFilter Tw) atTop :=
  (tendsto_atTop_mono (T_ge Tw) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp tendsto_comap

end tower

theorem compactNorm_two_le_of_norm_le {B : Base} (W : TowerWithFamilies B) [IsProbabilityMeasure W.μK] (f : W.K → ℂ) (b : ℝ)
    (hb : ∀ g, ‖f g‖ ≤ b) : W.integralLpNorm 2 f ≤ b := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 1)
  unfold TowerWithFamilies.integralLpNorm
  have h1 : ∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK ≤ b ^ (2 : ℝ) := by
    calc ∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK ≤ ∫ _g, b ^ (2 : ℝ) ∂W.μK :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => by positivity) (integrable_const _)
            (Filter.Eventually.of_forall fun g => Real.rpow_le_rpow (norm_nonneg _) (hb g) (by norm_num))
      _ = b ^ (2 : ℝ) := by simp
  calc (∫ g, ‖f g‖ ^ (2 : ℝ) ∂W.μK) ^ (1 / (2 : ℝ)) ≤ (b ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun g => by positivity) h1 (by norm_num)
    _ = b := by rw [← Real.rpow_mul hb0]; norm_num


section psi
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem psi_bound {Tw : Tower2 k} {n : ℕ} (G : GeometricSideData Tw n) {O M₀ : ℝ} (hs : Split T gc G O M₀) (M' : ℝ)
    (h1 : M₀ < M') (h2 : M' < 2 * M₀) (hM' : 0 ≤ M') :
    ∃ C, 0 ≤ C ∧ ∀ (i : (W0 T Tw n gc).Fam), IsProbabilityMeasure (W0 T Tw n gc).μK →
      ∀ l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l, ∀ b, (∀ g, ‖f g‖ ≤ b) →
      ‖(∑ τ : (W0 T Tw n gc).Mem i, G.m i τ * f ((W0 T Tw n gc).ev i τ).2) - ∫ g, f g ∂(W0 T Tw n gc).μK‖ ≤
        (n * C * (W0 T Tw n gc).X i ^ O * (W0 T Tw n gc).T i ^ (-(((W0 T Tw n gc).N : ℝ) - 1) * M')) *
          l ^ (|O| + M') * b := by
  obtain ⟨C, hC⟩ := hs.2 M' h1 h2
  refine ⟨max C 0, le_max_right _ _, fun i hprob l hl f hf b hb => ?_⟩
  have e := hs.1 i l f hf
  rw [e, add_sub_cancel_left]
  have hT1 : 1 ≤ (W0 T Tw n gc).T i := T_one Tw i.1
  have hX1 : 1 ≤ (W0 T Tw n gc).X i := by unfold TowerWithFamilies.X; exact one_le_pow₀ hT1
  have hnb := compactNorm_two_le_of_norm_le (W0 T Tw n gc) f b hb
  have hnb0 : 0 ≤ (W0 T Tw n gc).integralLpNorm 2 f := by unfold TowerWithFamilies.integralLpNorm; exact Real.rpow_nonneg (integral_nonneg fun g => by positivity) _
  have hb0 : 0 ≤ b := hnb0.trans hnb
  have hl0 : 0 < l := by linarith
  have hWN : ((W0 T Tw n gc).N : ℝ) = 2 * n + 1 := by
    have : (W0 T Tw n gc).n = n := rfl
    simp [TowerWithFamilies.N, this]
  set Bd : ℝ := max C 0 * (W0 T Tw n gc).X i ^ O * (W0 T Tw n gc).T i ^ (-(((W0 T Tw n gc).N : ℝ) - 1) * M') * l ^ (|O| + M') * b
  have key : ∀ r ∈ Finset.Icc 1 n, ‖G.E i r f‖ ≤ Bd := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hr2' : (r : ℝ) ≤ n := by exact_mod_cast hr2
    have hexp : ((W0 T Tw n gc).N : ℝ) - 1 ≤ r * (((W0 T Tw n gc).N : ℝ) - r) := by rw [hWN]; nlinarith
    have ha : ((W0 T Tw n gc).X i * l) ^ O ≤ (W0 T Tw n gc).X i ^ O * l ^ |O| := by
      rw [Real.mul_rpow (by linarith) hl0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (le_abs_self O)) (by positivity)
    have hbb : (l * (W0 T Tw n gc).T i ^ (-((r : ℝ) * (((W0 T Tw n gc).N : ℝ) - r)))) ^ M' ≤ l ^ M' * (W0 T Tw n gc).T i ^ (-(((W0 T Tw n gc).N : ℝ) - 1) * M') := by
      rw [Real.mul_rpow hl0.le (by positivity), ← Real.rpow_mul (by linarith)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (by positivity)
      nlinarith
    refine (hC i l hl f hf r hr).trans ?_
    calc C * ((W0 T Tw n gc).X i * l) ^ O * (l * (W0 T Tw n gc).T i ^ (-((r : ℝ) * (((W0 T Tw n gc).N : ℝ) - r)))) ^ M' * (W0 T Tw n gc).integralLpNorm 2 f
        ≤ max C 0 * ((W0 T Tw n gc).X i * l) ^ O * (l * (W0 T Tw n gc).T i ^ (-((r : ℝ) * (((W0 T Tw n gc).N : ℝ) - r)))) ^ M' * (W0 T Tw n gc).integralLpNorm 2 f := by
          gcongr; exact le_max_left _ _
      _ ≤ max C 0 * ((W0 T Tw n gc).X i ^ O * l ^ |O|) * (l ^ M' * (W0 T Tw n gc).T i ^ (-(((W0 T Tw n gc).N : ℝ) - 1) * M')) * b := by
          gcongr
      _ = Bd := by
          simp only [Bd]; rw [Real.rpow_add hl0]; ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ key).trans (le_of_eq ?_))
  simp only [Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, Bd]; ring

end psi

end ArtinGaloisProofs.SpectralSideMean
