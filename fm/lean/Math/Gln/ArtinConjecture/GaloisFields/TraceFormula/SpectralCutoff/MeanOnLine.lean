import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.FiniteSum
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.GaussianCutoff
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.Fz ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def MeanOnVerticalLine (y : ℝ) (i : ArtinGalois.PW.Fam Tw) (f : (W0 T Tw n gc).K → ℂ) {m : ℕ} (π : Fin m → (ArtinGalois.PW.base T).Form)
    (t : Fin m → ℝ) : ℂ :=
  (W0 T Tw n gc).placewiseMean i f ((W0 T Tw n gc).J (List.ofFn fun a => (π a, line y t a)))
def CutoffProductOnLine (c : Consts) (i : ArtinGalois.PW.Fam Tw) {m : ℕ} (t : Fin m → ℝ) : ℂ := ∏ a, (W0 T Tw n gc).χ c i (line c.y t a)
end
def bx (H : ℝ) (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-3 * H) (3 * H)
def wt (m : ℕ) : ℂ := ((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹

theorem wt_le (m : ℕ) : ‖wt m‖ₑ ≤ 1 := by
  unfold wt
  rw [← ofReal_norm, ENNReal.ofReal_le_one, norm_inv, norm_mul, norm_pow]
  apply inv_le_one_of_one_le₀
  have h1 : (1 : ℝ) ≤ ‖(m.factorial : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
  have h2 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
    have : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]; linarith [Real.pi_gt_three]
  calc (1 : ℝ) = 1 * 1 ^ m := by simp
    _ ≤ _ := mul_le_mul h1 (pow_le_pow_left₀ zero_le_one h2 m) (by positivity) (by positivity)

theorem Cc_ge {B : Base} (hrk : ∀ π, 1 ≤ B.rank π ∧ 1 ≤ B.cond π) {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ)
    (a : Fin m) : B.cond (π a) * (1 + |t a|) ≤ Cc π t := by
  unfold Cc
  have hpos : ∀ b, 1 ≤ B.cond (π b) * (1 + |t b|) := fun b => by
    have := (hrk (π b)).2; nlinarith [abs_nonneg (t b)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have h1 : 1 ≤ ∏ b ∈ Finset.univ.erase a, B.cond (π b) * (1 + |t b|) := by
    calc (1 : ℝ) = ∏ _b ∈ Finset.univ.erase a, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun b _ => hpos b
  exact le_mul_of_one_le_right (by linarith [hpos a]) h1

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def truncatedConfigurationIntegral (c : Consts) (i : ArtinGalois.PW.Fam Tw) (f : (W0 T Tw n gc).K → ℂ) (m : ℕ) (π : Fin m → (ArtinGalois.PW.base T).Form) : ℂ :=
  wt m * ∫ t in bx ((W0 T Tw n gc).H c i) m,
    dn T Tw n gc c.y i π t * CutoffProductOnLine T Tw n gc c i t * MeanOnVerticalLine T Tw n gc c.y i f π t

theorem continuous_cutoffProductOnLine (c : Consts) (i : ArtinGalois.PW.Fam Tw) (m : ℕ) : Continuous (fun t : Fin m → ℝ => CutoffProductOnLine T Tw n gc c i t) := by
  unfold CutoffProductOnLine
  refine continuous_finsetProd _ fun a _ => ?_
  have hχ : Continuous fun s : ℂ => (W0 T Tw n gc).χ c i s := by
    unfold TowerWithFamilies.χ
    refine continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) _ _
  refine hχ.comp ?_
  unfold line
  fun_prop

theorem perR (c : Consts) (i : ArtinGalois.PW.Fam Tw) (f : (W0 T Tw n gc).K → ℂ) (r : ℕ) (E : ℂ) (S : ℝ)
    (hr : r ≤ c.R) (hrk : ∀ π, 1 ≤ (ArtinGalois.PW.base T).rank π ∧ 1 ≤ (ArtinGalois.PW.base T).cond π)
    (hH : 0 ≤ (W0 T Tw n gc).H c i)
    (hPc : HasSum (fun c' : Cf (ArtinGalois.PW.base T) r =>
      wt c'.1 * ∫ t, dn T Tw n gc c.y i c'.2.1 t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) E)
    (hd : ∀ c' : Cf (ArtinGalois.PW.base T) r, Continuous (dn T Tw n gc c.y i c'.2.1))
    (hFc : ∀ c' : Cf (ArtinGalois.PW.base T) r, Continuous (MeanOnVerticalLine T Tw n gc c.y i f c'.2.1))
    (hFb : ∀ (c' : Cf (ArtinGalois.PW.base T) r) t, ‖MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t‖ ≤ S)
    (hfin : ∀ c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖ ≠ ⊤)
    (P : Finset (ArtinGalois.PW.base T).Form) (hP : ∀ x, (W0 T Tw n gc).Pool c i x ↔ x ∈ P) :
    ‖E - ∑' c' : Cf (ArtinGalois.PW.base T) r,
        (if ∀ a, (W0 T Tw n gc).Pool c i (c'.2.1 a) then truncatedConfigurationIntegral T Tw n gc c i f c'.1 c'.2.1 else 0)‖ₑ ≤
      ENNReal.ofReal S * (ENNReal.ofReal (c.R * Real.exp (c.y ^ 2) ^ c.R *
          (Real.exp (c.y ^ 2) * Real.sqrt 2 * Real.exp (-((W0 T Tw n gc).H c i ^ 2 / 2)))) *
          (∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) +
        ENNReal.ofReal (1 + Real.exp (c.y ^ 2) ^ c.R) *
          ∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, {t | (W0 T Tw n gc).H c i ≤ Cc c'.2.1 t}.indicator
            (fun t => ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) t) := by
  set H := (W0 T Tw n gc).H c i with hHdef
  set B₀ := Real.exp (c.y ^ 2) with hB₀
  set ε := B₀ * Real.sqrt 2 * Real.exp (-(H ^ 2 / 2)) with hε
  have hB1 : 1 ≤ B₀ := Real.one_le_exp (by positivity)
  have hε0 : 0 ≤ ε := by positivity
  set cut : Cf (ArtinGalois.PW.base T) r → ℂ := fun c' =>
    if ∀ a, (W0 T Tw n gc).Pool c i (c'.2.1 a) then truncatedConfigurationIntegral T Tw n gc c i f c'.1 c'.2.1 else 0 with hcutdef
  have hsum : Summable cut := by
    refine summable_of_ne_finset_zero (s := Finset.univ.sigma fun m : Fin (r + 1) =>
      (Fintype.piFinset fun _ : Fin m => P).subtype fun π => ∑ a, (ArtinGalois.PW.base T).rank (π a) = r) ?_
    intro c' hc'
    show (if _ then _ else _) = _
    rw [if_neg]
    intro hpool; apply hc'
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_subtype, Fintype.mem_piFinset]
    exact fun a => (hP _).1 (hpool a)
  have hdiff := hPc.sub hsum.hasSum
  rw [← hdiff.tsum_eq]
  set G : Cf (ArtinGalois.PW.base T) r → ENNReal := fun c' => ENNReal.ofReal S * (ENNReal.ofReal (c.R * B₀ ^ c.R * ε) *
          (∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) +
        ENNReal.ofReal (1 + B₀ ^ c.R) * ∫⁻ t, {t | H ≤ Cc c'.2.1 t}.indicator
            (fun t => ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) t) with hG
  have hGs : ∑' c', G c' = ENNReal.ofReal S * (ENNReal.ofReal (c.R * B₀ ^ c.R * ε) *
          (∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) +
        ENNReal.ofReal (1 + B₀ ^ c.R) *
          ∑' c' : Cf (ArtinGalois.PW.base T) r, ∫⁻ t, {t | H ≤ Cc c'.2.1 t}.indicator
            (fun t => ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) t) := by
    rw [hG, ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  rw [← hGs]
  refine tsum_of_enorm_bounded ENNReal.summable.hasSum (fun c' => ?_)
  have hm : (c'.1 : ℕ) ≤ c.R := le_trans (Nat.lt_succ_iff.1 c'.1.2) hr
  have hre : ∀ (t : Fin c'.1 → ℝ) a, (line c.y t a).re = c.y := by intro t a; simp [line]
  have him : ∀ (t : Fin c'.1 → ℝ) a, (line c.y t a).im = t a := by intro t a; simp [line]
  have hχn : ∀ s : ℂ, ‖(W0 T Tw n gc).χ c i s‖ ≤ Real.exp (s.re ^ 2) := fun s =>
    chi_norm (-2 * H) (2 * H) (by linarith) s
  have hχe : ∀ s : ℂ, |s.im| ≤ H → ‖(W0 T Tw n gc).χ c i s - 1‖ ≤
      Real.exp (s.re ^ 2) * Real.sqrt 2 * Real.exp (-(H ^ 2 / 2)) := fun s hs => chi_near H hH s hs
  have hχb : ∀ t : Fin c'.1 → ℝ, ‖CutoffProductOnLine T Tw n gc c i t‖ ≤ B₀ ^ c.R := by
    intro t
    refine (prod_norm_le _ B₀ fun a => ?_).trans (pow_le_pow_right₀ hB1 hm)
    have := hχn (line c.y t a)
    rwa [hre] at this
  have hdelta : 0 ≤ (c.R : ℝ) * B₀ ^ c.R * ε := by positivity
  have key : ∀ box : Set (Fin c'.1 → ℝ), MeasurableSet box →
      (∀ t, t ∉ {t | H ≤ Cc c'.2.1 t} → t ∈ box ∧ ‖CutoffProductOnLine T Tw n gc c i t - 1‖ ≤ c.R * B₀ ^ c.R * ε) →
      ‖wt c'.1 * ((∫ t, dn T Tw n gc c.y i c'.2.1 t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) -
        ∫ t in box, dn T Tw n gc c.y i c'.2.1 t * CutoffProductOnLine T Tw n gc c i t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t)‖ₑ ≤
      ENNReal.ofReal S * (ENNReal.ofReal (c.R * B₀ ^ c.R * ε) *
          (∫⁻ t, ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) +
        ENNReal.ofReal (1 + B₀ ^ c.R) * ∫⁻ t, {t | H ≤ Cc c'.2.1 t}.indicator
            (fun t => ENNReal.ofReal ‖dn T Tw n gc c.y i c'.2.1 t‖) t) := by
    intro box hbox hgood
    rw [enorm_mul]
    refine (mul_le_mul' (wt_le _) le_rfl).trans ?_
    rw [one_mul]
    exact cfg_bd _ _ _ box _ S _ _ (hd c') (hFc c') (continuous_cutoffProductOnLine T Tw n gc c i _) hbox (hFb c') hχb hdelta
      (by positivity) hgood (hfin c')
  by_cases hpool : ∀ a, (W0 T Tw n gc).Pool c i (c'.2.1 a)
  · have e : wt c'.1 * (∫ t, dn T Tw n gc c.y i c'.2.1 t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) - cut c' =
        wt c'.1 * ((∫ t, dn T Tw n gc c.y i c'.2.1 t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) -
          ∫ t in bx H c'.1, dn T Tw n gc c.y i c'.2.1 t * CutoffProductOnLine T Tw n gc c i t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) := by
      rw [hcutdef]; simp only [if_pos hpool, truncatedConfigurationIntegral]; ring
    rw [e]
    refine key _ (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun t ht => ?_
    simp only [Set.mem_ofPred_eq, not_le] at ht
    have hta : ∀ a, |t a| ≤ H := fun a => by
      have h1 := Cc_ge hrk c'.2.1 t a
      have h2 := (hrk (c'.2.1 a)).2
      have : 1 + |t a| ≤ (ArtinGalois.PW.base T).cond (c'.2.1 a) * (1 + |t a|) :=
        le_mul_of_one_le_left (by positivity) h2
      linarith
    refine ⟨fun a _ => ?_, ?_⟩
    · have := abs_le.1 (hta a); constructor <;> linarith
    · refine (prod_sub_one_le _ _ B₀ ε hB1 (fun a => ?_) (fun a => ?_)).trans ?_
      · have := hχn (line c.y t a)
        rwa [hre] at this
      · have := hχe (line c.y t a) (by rw [him]; exact hta a)
        rwa [hre] at this
      · have : ((c'.1 : ℕ) : ℝ) ≤ c.R := by exact_mod_cast hm
        gcongr
  · have e : wt c'.1 * (∫ t, dn T Tw n gc c.y i c'.2.1 t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) - cut c' =
        wt c'.1 * ((∫ t, dn T Tw n gc c.y i c'.2.1 t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) -
          ∫ t in (∅ : Set (Fin c'.1 → ℝ)),
            dn T Tw n gc c.y i c'.2.1 t * CutoffProductOnLine T Tw n gc c i t * MeanOnVerticalLine T Tw n gc c.y i f c'.2.1 t) := by
      rw [hcutdef]; simp only [if_neg hpool, setIntegral_empty, sub_zero]
    rw [e]
    refine key _ MeasurableSet.empty fun t ht => ?_
    exfalso; apply ht
    push_neg at hpool
    obtain ⟨a, ha⟩ := hpool
    have hrka : (ArtinGalois.PW.base T).rank (c'.2.1 a) ≤ c.R := by
      have := Finset.single_le_sum (f := fun b => (ArtinGalois.PW.base T).rank (c'.2.1 b)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)
      rw [c'.2.2] at this; omega
    have hca : H < (ArtinGalois.PW.base T).cond (c'.2.1 a) := by
      by_contra hh; push_neg at hh; exact ha ⟨hrka, hh⟩
    have h1 := Cc_ge hrk c'.2.1 t a
    show H ≤ Cc c'.2.1 t
    have : (ArtinGalois.PW.base T).cond (c'.2.1 a) ≤ (ArtinGalois.PW.base T).cond (c'.2.1 a) * (1 + |t a|) :=
      le_mul_of_one_le_right (by linarith [(hrk (c'.2.1 a)).2]) (by linarith [abs_nonneg (t a)])
    linarith
end
end ArtinGaloisProofs.a12_fin5z
