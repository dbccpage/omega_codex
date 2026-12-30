import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem k_fin (C : Set (RamanujanSelberg.Ad k)) (hC : IsCompact C) : {x : k | algebraMap k (RamanujanSelberg.Ad k) x ∈ C}.Finite := by
  have h := AutomorphicRepresentationsGL.K_discrete (K := k) (hC.image GT.San.Xi.continuous)
  refine h.subset fun x hx => ⟨algebraMap k (RamanujanSelberg.Ad k) x, hx, ?_⟩
  refine Prod.ext ?_ ?_
  · rw [GT.San.Xi_alg]; rfl
  · rfl

theorem entry_cont (i j : Fin r) : Continuous fun g : RamanujanSelberg.G k r => g.val i j :=
  SymplecticTransfer.gl_entry_cont i j

theorem finite_rationalPoints_mem_of_isCompact (K' : Set (RamanujanSelberg.G k r)) (hK : IsCompact K') : {γ : RationalGeneralLinear k r | γ.1 ∈ K'}.Finite := by
  have h (i j : Fin r) := k_fin _ (hK.image (entry_cont (k := k) i j))
  have hf : {γ0 : GL (Fin r) k | Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ0 ∈ K'}.Finite := by
    refine Set.Finite.of_finite_image (f := fun γ : GL (Fin r) k => γ.val) ?_ Units.val_injective.injOn
    refine (Set.Finite.pi' fun i => Set.Finite.pi' fun j => h i j).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩ i j
    exact ⟨_, hγ, rfl⟩
  refine (hf.image fun γ0 => (⟨_, ⟨γ0, rfl⟩⟩ : RationalGeneralLinear k r)).subset ?_
  rintro ⟨γ, γ0, rfl⟩ hγ
  exact ⟨γ0, hγ, rfl⟩

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem der_inv [IsTotallyComplex k] (w : RamanujanSelberg.G k r → ℂ) (hw : ∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) :
    ∀ (l : List (LieAlgebraBasisIndex k r)) (a : RationalGeneralLinear k r) g, der l w (a.1 * g) = der l w g
  | [] => hw
  | b :: l => fun a g => by
      show RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X (der l w) (a.1 * g) = RamanujanSelberg.lie (complexPlaceInclusion₂ b.1) b.X (der l w) g
      unfold RamanujanSelberg.lie
      simp only [mul_assoc, der_inv w hw l a]

instance gBorel : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

instance countable_rational_GL : Countable (RationalGeneralLinear k r) := by
  show Countable ((RationalGeneralLinear k r : Set (RamanujanSelberg.G k r)))
  rw [RationalGeneralLinear, MonoidHom.coe_range]
  exact (Set.countable_range _).to_subtype

instance measurableConstSMul_rational_GL : MeasurableConstSMul (RationalGeneralLinear k r) (RamanujanSelberg.G k r) :=
  ⟨fun γ => (continuous_const_mul (γ.1 : RamanujanSelberg.G k r)).measurable⟩

theorem lint_bound (Z : Fix k r) (Ω : Set (RamanujanSelberg.G k r)) (hΩ : IsCompact Ω) : ∃ N : ℕ,
    ∀ g : RamanujanSelberg.G k r → ℝ≥0∞, Measurable g → (∀ (a : RationalGeneralLinear k r) x, g (a.1 * x) = g x) →
      ∫⁻ x in Ω, g x ∂Z.μ ≤ N * ∫⁻ x in Z.D, g x ∂Z.μ := by
  have := Z.h
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun γ s _ => measure_preimage_mul Z.μ γ.1 s⟩
  have hK' : IsCompact ((fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => p.1 * p.2⁻¹) '' (Ω ×ˢ Ω)) :=
    (hΩ.prod hΩ).image (continuous_fst.mul continuous_snd.inv)
  set S := (finite_rationalPoints_mem_of_isCompact _ hK').toFinset
  refine ⟨S.card, fun g hg hgi => ?_⟩
  have hΩm : MeasurableSet Ω := hΩ.isClosed.measurableSet
  have pt : ∀ x, ∑' γ : RationalGeneralLinear k r, Ω.indicator g (γ • x) ≤ S.card * g x := by
    intro x
    by_cases hx : ∃ γ0 : RationalGeneralLinear k r, γ0.1 * x ∈ Ω
    · obtain ⟨γ0, h0⟩ := hx
      have hsupp : ∀ γ ∉ S.image (· * γ0), Ω.indicator g (γ • x) = 0 := by
        intro γ hγ
        refine Set.indicator_of_notMem (fun hm => hγ ?_) _
        refine Finset.mem_image.2 ⟨γ * γ0⁻¹, ?_, by simp⟩
        rw [Set.Finite.mem_toFinset]
        refine ⟨(γ.1 * x, γ0.1 * x), ⟨hm, h0⟩, ?_⟩
        simp [mul_assoc]
      rw [tsum_eq_sum hsupp]
      calc ∑ γ ∈ S.image (· * γ0), Ω.indicator g (γ • x) ≤ ∑ γ ∈ S.image (· * γ0), g x :=
            Finset.sum_le_sum fun γ _ => (Set.indicator_le_self Ω g _).trans (le_of_eq (hgi γ x))
        _ = (S.image (· * γ0)).card * g x := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S.card * g x := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le) zero_le
    · push_neg at hx
      have h0 : ∀ γ : RationalGeneralLinear k r, Ω.indicator g (γ • x) = 0 := fun γ => Set.indicator_of_notMem (hx γ) _
      simp only [h0, tsum_zero, zero_le]
  have hm : ∀ γ : RationalGeneralLinear k r, Measurable fun x => Ω.indicator g (γ • x) :=
    fun γ => (hg.indicator hΩm).comp (measurable_const_smul γ)
  calc ∫⁻ x in Ω, g x ∂Z.μ = ∫⁻ x, Ω.indicator g x ∂Z.μ := (lintegral_indicator hΩm g).symm
    _ = ∑' γ : RationalGeneralLinear k r, ∫⁻ x in Z.D, Ω.indicator g (γ • x) ∂Z.μ := Z.fd.lintegral_eq_tsum'' _
    _ = ∫⁻ x in Z.D, ∑' γ : RationalGeneralLinear k r, Ω.indicator g (γ • x) ∂Z.μ :=
        (lintegral_tsum fun γ => (hm γ).aemeasurable).symm
    _ ≤ ∫⁻ x in Z.D, (S.card : ℝ≥0∞) * g x ∂Z.μ := lintegral_mono fun x => pt x
    _ = S.card * ∫⁻ x in Z.D, g x ∂Z.μ := lintegral_const_mul _ hg

theorem pc : ArtinGalois.AutomorphicHeckeAnalysis.CompactSetDerivativeBound := by
  intro k _ _ _ r Z _ Ω hΩ
  obtain ⟨N, hN⟩ := lint_bound Z Ω hΩ
  refine ⟨N + 1, fun w l hc hw => ?_⟩
  have hi := der_inv w hw l
  have key := hN (fun x => ‖der l w x‖ₑ ^ (2 : ℝ)) (hc.measurable.enorm.pow_const _)
    (fun a x => by simp only [hi])
  rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  have hN2 : (N : ℝ≥0∞) ≤ ((N : ℝ≥0∞) + 1) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    calc (N : ℝ≥0∞) ≤ N + 1 := le_self_add
      _ = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ 2 := pow_le_pow_right₀ le_add_self (by norm_num)
  have hofr : ENNReal.ofReal ((N : ℝ) + 1) = (N : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hofr]
  calc (∫⁻ x in Ω, ‖der l w x‖ₑ ^ (2 : ℝ) ∂Z.μ) ^ (1 / 2 : ℝ)
      ≤ (((N : ℝ≥0∞) + 1) ^ (2 : ℝ) * ∫⁻ x in Z.D, ‖der l w x‖ₑ ^ (2 : ℝ) ∂Z.μ) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (key.trans (mul_le_mul_of_nonneg_right hN2 (zero_le))) (by norm_num)
    _ = ((N : ℝ≥0∞) + 1) * (∫⁻ x in Z.D, ‖der l w x‖ₑ ^ (2 : ℝ) ∂Z.μ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)

end ArtinGaloisProofs.WhittakerSobolevBound
