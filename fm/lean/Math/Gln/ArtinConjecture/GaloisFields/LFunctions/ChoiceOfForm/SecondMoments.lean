import Gln.ArtinConjecture.GaloisFields.LFunctions.ChoiceOfForm.BoundedRandomVariables
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CutoffOperators
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.SeriesProperties
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Pick
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem Er_le_Er_of_le (hW : W.Ax c) {f g : W.Pt i → ℝ} (h : ∀ z, f z ≤ g z) : ArtinGalois.A9.MassWeightedMean W i f ≤ ArtinGalois.A9.MassWeightedMean W i g :=
  Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h _) (hW.a5.pos i τ)

theorem Er_nonneg_of_nonneg (hW : W.Ax c) {f : W.Pt i → ℝ} (h : ∀ z, 0 ≤ f z) : 0 ≤ ArtinGalois.A9.MassWeightedMean W i f :=
  Finset.sum_nonneg fun τ _ => mul_nonneg (hW.a5.pos i τ) (h _)

theorem Er_add_eq_add (f g : W.Pt i → ℝ) : ArtinGalois.A9.MassWeightedMean W i (fun z => f z + g z) = ArtinGalois.A9.MassWeightedMean W i f + ArtinGalois.A9.MassWeightedMean W i g := by
  simp [ArtinGalois.A9.MassWeightedMean, mul_add, Finset.sum_add_distrib]

theorem Er_div_const (f : W.Pt i → ℝ) (a : ℝ) : ArtinGalois.A9.MassWeightedMean W i (fun z => f z / a) = ArtinGalois.A9.MassWeightedMean W i f / a := by
  simp [ArtinGalois.A9.MassWeightedMean, Finset.sum_div, mul_div_assoc]

theorem Er_finset_sum {ι : Type} (J : Finset ι) (f : ι → W.Pt i → ℝ) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, f t z) = ∑ t ∈ J, ArtinGalois.A9.MassWeightedMean W i (f t) := by
  simp only [ArtinGalois.A9.MassWeightedMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem E_ofReal (f : W.Pt i → ℝ) : W.E i (fun z => (f z : ℂ)) = (ArtinGalois.A9.MassWeightedMean W i f : ℂ) := by
  simp [TowerWithFamilies.E, ArtinGalois.A9.MassWeightedMean]

theorem E_sum {ι : Type} (J : Finset ι) (f : ι → W.Pt i → ℂ) :
    W.E i (fun z => ∑ t ∈ J, f t z) = ∑ t ∈ J, W.E i (f t) := by
  simp only [TowerWithFamilies.E, Finset.mul_sum]
  exact Finset.sum_comm

theorem E_mul (a : ℂ) (f : W.Pt i → ℂ) : W.E i (fun z => a * f z) = a * W.E i f := by
  simp [TowerWithFamilies.E, Finset.mul_sum, mul_left_comm]

theorem exists_good (hW : W.Ax c) (Φ : W.Pt i → ℝ) (h0 : ∀ z, 0 ≤ Φ z) (h : ArtinGalois.A9.MassWeightedMean W i Φ < W.TotalGoodMass i) :
    ∃ τ ∈ W.good i, Φ (W.ev i τ) ≤ 1 := by
  by_contra hc
  push_neg at hc
  refine absurd h (not_lt.2 ?_)
  refine Finset.sum_le_sum fun τ _ => ?_
  have hp := hW.a5.pos i τ
  split_ifs with hg
  · nlinarith [hc τ hg]
  · exact mul_nonneg hp (h0 _)

theorem BM_slice_of_mem_Len (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hW : W.Ax c) {l : ℝ} {f : W.Pt i → ℂ} (hf : f ∈ W.Len i l) (o : W.Ω i) :
    IsBoundedMeasurable₂ fun g => f (o, g) := by
  obtain ⟨_, hPi⟩ := hP B c W hW.pl hW.a3
  obtain ⟨-, -, -, hK, hL, -⟩ := hPi i
  obtain ⟨a, b, -⟩ := hK l _ ((hL l f hf).2.2.2.1 o)
  exact ⟨a, b⟩

theorem nrm2 (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (hW : W.Ax c) (o₀ : W.Ω i) (f : W.Pt i → ℂ) :
    W.nrm i 2 f = Real.sqrt (∫ g, ‖f (o₀, g)‖ ^ 2 ∂W.μK) := by
  obtain ⟨o, -, -, h⟩ := hPt B c W hW i
  rw [(h f).1 2, (hW.pt i).1 o o₀, Real.sqrt_eq_rpow]
  simp only [TowerWithFamilies.integralLpNorm, Real.rpow_two]

theorem mean_eq_integral_compact (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (hW : W.Ax c) (o₀ : W.Ω i) (f : W.Pt i → ℂ) :
    W.E₀ i f = ∫ g, f (o₀, g) ∂W.μK := by
  obtain ⟨o, -, -, h⟩ := hPt B c W hW i
  rw [(h f).2.2.2, (hW.pt i).1 o o₀]

theorem second (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (hW : W.Ax c) (o₀ : W.Ω i) {KE δ L l K₁ : ℝ} (hKE : 0 ≤ KE) (hδ : 0 ≤ δ)
    (hE : ∀ f ∈ W.Len i L, ‖W.E i f - W.E₀ i f‖ ≤ KE * δ * W.nrm i 2 f)
    (hl : 1 ≤ l) (hL : l * l ≤ L) (hK₁ : 0 ≤ K₁) (hsup : ∀ f ∈ W.LenK i l, ∀ g, ‖f g‖ ≤ K₁ * l * W.integralLpNorm 2 f)
    (hs : KE * δ * (K₁ * l) ≤ 1) {ι : Type} (J : Finset ι) (v : ι → W.Pt i → ℂ) (hv : ∀ t ∈ J, v t ∈ W.Len i l) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, ‖v t z‖ ^ 2) ≤ 2 * ∫ g, ∑ t ∈ J, ‖v t (o₀, g)‖ ^ 2 ∂W.μK := by
  obtain ⟨hpr, hPi⟩ := hP B c W hW.pl hW.a3
  haveI := hpr
  obtain ⟨-, hmono, -, -, hLen, -⟩ := hPi i
  set F : W.Pt i → ℝ := fun z => ∑ t ∈ J, ‖v t z‖ ^ 2 with hF
  have hFL : (fun z => (F z : ℂ)) ∈ W.Len i L := by
    have h1 : ∑ t ∈ J, star (v t) * v t ∈ W.Len i L := Submodule.sum_mem _ fun t ht =>
      hmono hL ((hLen l _ (hLen l _ (hv t ht)).2.2.1).2.2.2.2.2 l (v t) (hv t ht)).1
    convert h1 using 1
    funext z
    simp [hF, Finset.sum_apply, ← Complex.conj_mul']
  set I := ∫ g, F (o₀, g) ∂W.μK with hI
  have hI0 : 0 ≤ I := integral_nonneg fun g => by positivity
  have hint : ∀ t ∈ J, Integrable (fun g => ‖v t (o₀, g)‖ ^ 2) W.μK := fun t ht =>
    (BM_slice_of_mem_Len hP hW (hv t ht) o₀).int_pow 2
  have hsupF : ∀ g, F (o₀, g) ≤ (K₁ * l) ^ 2 * I := by
    intro g
    rw [hI]; simp only [hF]
    rw [integral_finset_sum J hint, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have h1 := hsup _ ((hLen l _ (hv t ht)).2.2.2.1 o₀) g
    have h2 : W.integralLpNorm 2 (fun g => v t (o₀, g)) = Real.sqrt (∫ g, ‖v t (o₀, g)‖ ^ 2 ∂W.μK) := by
      rw [Real.sqrt_eq_rpow]; simp only [TowerWithFamilies.integralLpNorm, Real.rpow_two]
    rw [h2] at h1
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun g => by positivity)] at h3
  have hn : W.nrm i 2 (fun z => (F z : ℂ)) ≤ K₁ * l * I := by
    rw [nrm2 hPt hW o₀, Real.sqrt_le_left (by positivity)]
    have hF0 : ∀ g, 0 ≤ F (o₀, g) := fun g => by positivity
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ∫ g, F (o₀, g) ^ 2 ∂W.μK ≤ ∫ g, (K₁ * l) ^ 2 * I * F (o₀, g) ∂W.μK := by
          refine integral_mono_of_nonneg (ae_of_all _ fun g => by positivity)
            ((integrable_finset_sum J hint).const_mul _) (ae_of_all _ fun g => ?_)
          have := hsupF g
          show F (o₀, g) ^ 2 ≤ _
          nlinarith [hF0 g]
      _ = (K₁ * l * I) ^ 2 := by rw [integral_const_mul, ← hI]; ring
  have h := hE _ hFL
  rw [mean_eq_integral_compact hPt hW o₀, E_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← hI] at h
  have h' : KE * δ * W.nrm i 2 (fun z => (F z : ℂ)) ≤ I := by
    calc _ ≤ KE * δ * (K₁ * l * I) := mul_le_mul_of_nonneg_left hn (mul_nonneg hKE hδ)
      _ = KE * δ * (K₁ * l) * I := by ring
      _ ≤ 1 * I := mul_le_mul_of_nonneg_right hs hI0
      _ = I := one_mul I
  show ArtinGalois.A9.MassWeightedMean W i F ≤ 2 * I
  linarith [le_abs_self (ArtinGalois.A9.MassWeightedMean W i F - I)]

theorem sqrt_int_le_iSup (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hW : W.Ax c) (o₀ : W.Ω i) {l : ℝ} {ι : Type} (J : Finset ι)
    (v : ι → W.Pt i → ℂ) (hv : ∀ t ∈ J, v t ∈ W.Len i l) :
    Real.sqrt (∫ g, ∑ t ∈ J, ‖v t (o₀, g)‖ ^ 2 ∂W.μK) ≤ ⨆ z, Real.sqrt (∑ t ∈ J, ‖v t z‖ ^ 2) := by
  obtain ⟨hpr, hPi⟩ := hP B c W hW.pl hW.a3
  haveI := hpr
  obtain ⟨-, -, -, -, hLen, -⟩ := hPi i
  have hb : BddAbove (Set.range fun z : W.Pt i => Real.sqrt (∑ t ∈ J, ‖v t z‖ ^ 2)) := by
    have : ∀ t, ∃ M, t ∈ J → ∀ z, ‖v t z‖ ≤ M := by
      intro t
      by_cases ht : t ∈ J
      · obtain ⟨M, hM⟩ := (hLen l _ (hv t ht)).2.1
        exact ⟨M, fun _ => hM⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose M hM using this
    refine ⟨Real.sqrt (∑ t ∈ J, M t ^ 2), ?_⟩
    rintro x ⟨z, rfl⟩
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hM t ht z) 2)
  have h0 : 0 ≤ ⨆ z, Real.sqrt (∑ t ∈ J, ‖v t z‖ ^ 2) := Real.iSup_nonneg fun z => Real.sqrt_nonneg _
  rw [Real.sqrt_le_left h0]
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => by positivity) (integrable_const ((⨆ z, Real.sqrt (∑ t ∈ J, ‖v t z‖ ^ 2)) ^ 2))
    (ae_of_all _ fun g => ?_)).trans (le_of_eq ?_)
  · exact ((Real.sqrt_le_left h0).1 (le_ciSup hb (o₀, g)))
  · simp [integral_const]

theorem pick_step_three (hW : W.Ax c) (J : Finset ℤ) (P : ℤ → ℤ → W.K → ℂ) (Q : ℤ → W.Pt i → ℂ)
    (hsym : ∀ t t', ∀ g, P t' t g = conj (P t t' g)) {ν R : ℝ} (hν : 0 < ν)
    (hQ : ∑ s ∈ J, ∑ s' ∈ J, ‖W.E i fun z => (conj (∑ t ∈ J, P s t z.2 * conj (P s' t z.2)) *
        (∑ t ∈ J, P s t z.2 * conj (P s' t z.2)) / (ν : ℂ)) * Q s z * conj (Q s' z)‖ ≤ R) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, ∑ t' ∈ J, ‖∑ s ∈ J, P t s z.2 * Q s z * P s t' z.2‖ ^ 2) ≤ ν * R := by
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have e : (ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, ∑ t' ∈ J, ‖∑ s ∈ J, P t s z.2 * Q s z * P s t' z.2‖ ^ 2) : ℂ) =
      (ν : ℂ) * ∑ s ∈ J, ∑ s' ∈ J, W.E i fun z => (conj (∑ t ∈ J, P s t z.2 * conj (P s' t z.2)) *
        (∑ t ∈ J, P s t z.2 * conj (P s' t z.2)) / (ν : ℂ)) * Q s z * conj (Q s' z) := by
    rw [← E_ofReal]
    simp only [← E_sum, ← E_mul]
    congr 1
    funext z
    rw [hs J (fun t t' => P t t' z.2) (fun s => Q s z) (fun t _ t' _ => hsym t t' z.2)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    field_simp
  have h := congrArg norm e
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hν] at h
  refine (le_abs_self _).trans (h.le.trans (mul_le_mul_of_nonneg_left ?_ hν.le))
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => norm_sum_le _ _).trans hQ)

end ArtinGaloisProofs.A6Pick
