import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.HeckeWordsLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.UnipotentBoundedness
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureMeasurability
open ArtinGalois.AdelicMeasuresSpectralDensities

theorem meas_tsum {α β : Type} [MeasurableSpace α] [Countable β] (f : β → α → ℂ) (hf : ∀ b, Measurable (f b))
    (hs : ∀ x, Summable fun b => f b x) : Measurable fun x => ∑' b, f b x := by
  obtain ⟨e, he⟩ := exists_injective_nat β
  let g : ℕ → α → ℂ := fun n x => Function.extend e (fun b => f b x) 0 n
  have hg : ∀ n, Measurable (g n) := fun n => by
    by_cases h : ∃ b, e b = n
    · obtain ⟨b, rfl⟩ := h; simp only [g, he.extend_apply]; exact hf b
    · simp only [g, Function.extend_apply' _ _ _ h, Pi.zero_apply]; exact measurable_const
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ Finset.range N, g n x)
    (fun N => Finset.measurable_sum _ fun n _ => hg n) ?_
  rw [tendsto_pi_nhds]; intro x
  have e1 : ∑' b, f b x = ∑' n, g n x := (tsum_extend_zero he _).symm
  rw [e1]
  have : Summable fun n => g n x := (summable_extend_zero he).2 (hs x)
  exact this.hasSum.tendsto_sum_nat

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance bsG : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
instance bsU : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩

theorem countable_GQ₂ : Countable (RationalGeneralLinear k r) := by
  have : Countable (GL (Fin r) k) := Function.Injective.countable
    (f := fun g : GL (Fin r) k => (fun i j => g.val i j : Fin r → Fin r → k))
    fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  exact (Set.countable_range (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype

theorem chi_cont (Z : Fix k r) : Continuous fun v : AdelicUpperUnipotent k r => (Z.χ v.1 : ℂ) := by
  unfold Fix.χ
  refine continuous_subtype_val.comp (Z.cont.comp ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  · exact continuous_const

theorem chi_norm (Z : Fix k r) (g : RamanujanSelberg.G k r) : ‖(Z.χ g : ℂ)‖ = 1 := by
  unfold Fix.χ; exact Circle.norm_coe _

theorem P_lin (Z : Fix k r) {ι : Type} (u : Finset ι) (a : ι → ℂ) (f : ι → RamanujanSelberg.G k r → ℂ)
    (hmeas : ∀ i ∈ u, Measurable (f i))
    (hsum : ∀ i ∈ u, ∀ g (v : AdelicUpperUnipotent k r), Summable fun b : RationalGeneralLinear k r => ‖f i (v.1⁻¹ * b.1 * g)‖)
    (hint : ∀ i ∈ u, ∀ g, IntegrableOn (fun v : AdelicUpperUnipotent k r => ∑' b : RationalGeneralLinear k r, ‖f i (v.1⁻¹ * b.1 * g)‖) Z.DU Z.μU) :
    Z.P (fun g => ∑ i ∈ u, a i * f i g) = fun g => ∑ i ∈ u, a i * Z.P (f i) g := by
  have : Countable (RationalGeneralLinear k r) := countable_GQ₂
  funext g
  unfold Fix.P
  have hpt : ∀ v : AdelicUpperUnipotent k r, (∑' b : RationalGeneralLinear k r, ∑ i ∈ u, a i * f i (v.1⁻¹ * b.1 * g)) * (Z.χ v.1 : ℂ) =
      ∑ i ∈ u, a i * ((∑' b : RationalGeneralLinear k r, f i (v.1⁻¹ * b.1 * g)) * (Z.χ v.1 : ℂ)) := fun v => by
    rw [Summable.tsum_finsetSum fun i hi => ((hsum i hi g v).of_norm).mul_left (a i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left]; ring
  simp_rw [hpt]
  have hI : ∀ i ∈ u, IntegrableOn (fun v : AdelicUpperUnipotent k r => (∑' b : RationalGeneralLinear k r, f i (v.1⁻¹ * b.1 * g)) * (Z.χ v.1 : ℂ))
      Z.DU Z.μU := fun i hi => by
    refine Integrable.mono' (hint i hi g) ?_ (Filter.Eventually.of_forall fun v => ?_)
    · refine (Measurable.mul ?_ (chi_cont Z).measurable).aestronglyMeasurable
      refine meas_tsum _ (fun b => (hmeas i hi).comp ?_) (fun v => (hsum i hi g v).of_norm)
      exact ((continuous_subtype_val.inv.mul continuous_const).mul continuous_const).measurable
    · rw [norm_mul, chi_norm, mul_one]; exact norm_tsum_le_tsum_norm (hsum i hi g v)
  rw [integral_finsetSum _ fun i hi => (hI i hi).const_mul (a i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem whittakerCoefficient_one_sum_mul (Z : Fix k r) {ι : Type} (u : Finset ι) (a : ι → ℂ) (φ : ι → RamanujanSelberg.G k r → ℂ)
    (hφ : ∀ i ∈ u, Good (φ i)) :
    Z.WhittakerCoefficientAt (fun g => ∑ i ∈ u, a i * φ i g) 1 = ∑ i ∈ u, a i * Z.WhittakerCoefficientAt (φ i) 1 := by
  unfold Fix.WhittakerCoefficientAt
  have hI : ∀ i ∈ u, IntegrableOn (fun v : AdelicUpperUnipotent k r => φ i (v.1 * 1) * (Z.χ v.1 : ℂ)⁻¹) Z.DU Z.μU := fun i hi => by
    obtain ⟨C, hC⟩ := exists_bound_on_adelicUnipotent (φ i) (hφ i hi).1 (hφ i hi).2
    refine Measure.integrableOn_of_bounded (M := C) (by rw [Z.one]; exact ENNReal.one_ne_top) ?_ ?_
    · refine (Continuous.mul ((hφ i hi).1.comp (continuous_subtype_val.mul continuous_const)) ?_).aestronglyMeasurable
      exact (chi_cont Z).inv₀ fun v => by
        intro h; have := chi_norm Z v.1; rw [h, norm_zero] at this; exact zero_ne_one this
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_mul, norm_inv, chi_norm, inv_one, mul_one, mul_one]; exact hC v
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i hi => ?_]
  · exact Finset.sum_congr rfl fun i _ => by simp_rw [mul_assoc]; exact integral_const_mul _ _
  · exact ((hI i hi).const_mul (a i)).congr (Filter.Eventually.of_forall fun v => by simp only; ring)

end ArtinGaloisProofs.SpectralMeasureMeasurability
