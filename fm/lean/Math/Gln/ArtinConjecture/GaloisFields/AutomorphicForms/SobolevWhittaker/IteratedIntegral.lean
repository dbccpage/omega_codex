import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.SobolevInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.LevelBound
import Mathlib.MeasureTheory.Integral.Marginal
set_option autoImplicit false
open NumberField MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def μI : LieAlgebraBasisIndex k r → Measure ℝ := fun _ => volume.restrict (Icc (0 : ℝ) 1)
instance μI_fin (a : LieAlgebraBasisIndex k r) : IsFiniteMeasure (μI (k := k) (r := r) a) := by
  unfold μI; infer_instance

def OneParameterProduct₂ (δ : ℝ) (l : List (LieAlgebraBasisIndex k r)) (t : LieAlgebraBasisIndex k r → ℝ) : RamanujanSelberg.G k r := (l.map fun a => ArtinGalois.AutomorphicHeckeAnalysis.e δ a (t a)).prod

def IteratedLowerIntegral (δ : ℝ) : List (LieAlgebraBasisIndex k r) → (RamanujanSelberg.G k r → ℝ≥0∞) → RamanujanSelberg.G k r → ℝ≥0∞
  | [], h, g => h g
  | a :: l, h, g => ∫⁻ s in Icc (0 : ℝ) 1, IteratedLowerIntegral δ l h (g * ArtinGalois.AutomorphicHeckeAnalysis.e δ a s)

theorem continuous_Pw (δ : ℝ) (l : List (LieAlgebraBasisIndex k r)) : Continuous (OneParameterProduct₂ δ l) :=
  continuous_list_prod _ fun a _ => (e_cont δ a).comp (continuous_apply a)

theorem marginal_comp_mul_Pw_eq_JL (δ : ℝ) : ∀ (l : List (LieAlgebraBasisIndex k r)), l.Nodup → ∀ (h : RamanujanSelberg.G k r → ℝ≥0∞), Measurable h →
    ∀ g x, (∫⋯∫⁻_l.toFinset, (fun t => h (g * OneParameterProduct₂ δ l t)) ∂μI) x = IteratedLowerIntegral δ l h g
  | [], _, h, _, g, x => by simp [IteratedLowerIntegral, OneParameterProduct₂]
  | a :: l, hn, h, hh, g, x => by
      have ha : a ∉ l := (List.nodup_cons.1 hn).1
      have hl : l.Nodup := (List.nodup_cons.1 hn).2
      have hm : Measurable fun t : LieAlgebraBasisIndex k r → ℝ => h (g * OneParameterProduct₂ δ (a :: l) t) :=
        hh.comp (continuous_const.mul (continuous_Pw δ (a :: l))).measurable
      rw [List.toFinset_cons, lmarginal_insert _ hm (by simpa using ha)]
      show _ = ∫⁻ s, IteratedLowerIntegral δ l h (g * ArtinGalois.AutomorphicHeckeAnalysis.e δ a s) ∂μI a
      refine lintegral_congr fun s => ?_
      rw [← marginal_comp_mul_Pw_eq_JL δ l hl h hh (g * ArtinGalois.AutomorphicHeckeAnalysis.e δ a s) (Function.update x a s)]
      unfold lmarginal
      refine lintegral_congr fun y => ?_
      have hz : Function.updateFinset (Function.update x a s) l.toFinset y a = s := by
        simp [Function.updateFinset_def, ha]
      simp only [OneParameterProduct₂, List.map_cons, List.prod_cons, hz, mul_assoc]

theorem ofReal_intervalIntegral_eq_lintegral_Icc (f : ℝ → ℝ) (hf : Continuous f) (h0 : ∀ s, 0 ≤ f s) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..1, f s) = ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (f s) := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal ((hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun s => h0 s)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

theorem ofReal_iteratedIntegral_eq_lintegral (δ : ℝ) : ∀ (l : List (LieAlgebraBasisIndex k r)) (φ : RamanujanSelberg.G k r → ℝ), Continuous φ → (∀ x, 0 ≤ φ x) → ∀ g,
    ENNReal.ofReal (J δ l φ g) = IteratedLowerIntegral δ l (fun x => ENNReal.ofReal (φ x)) g
  | [], φ, _, _, g => rfl
  | a :: l, φ, hφ, h0, g => by
      show ENNReal.ofReal (∫ s in (0 : ℝ)..1, J δ l φ (g * ArtinGalois.AutomorphicHeckeAnalysis.e δ a s)) = _
      have := ofReal_intervalIntegral_eq_lintegral_Icc (fun s => J δ l φ (g * ArtinGalois.AutomorphicHeckeAnalysis.e δ a s))
        ((J_cont δ l φ hφ).comp (continuous_const.mul (e_cont δ a))) (fun s => J_nonneg δ l φ h0 _)
      rw [this]
      show _ = ∫⁻ s in Icc (0 : ℝ) 1, IteratedLowerIntegral δ l (fun x => ENNReal.ofReal (φ x)) (g * ArtinGalois.AutomorphicHeckeAnalysis.e δ a s)
      exact lintegral_congr fun s => ofReal_iteratedIntegral_eq_lintegral δ l φ hφ h0 _

theorem J_cube (δ : ℝ) (φ : RamanujanSelberg.G k r → ℝ) (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) (g : RamanujanSelberg.G k r) :
    ENNReal.ofReal (J δ lets φ g) = ∫⁻ t in Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1, ENNReal.ofReal (φ (g * P δ t)) := by
  rw [ofReal_iteratedIntegral_eq_lintegral δ lets φ hφ h0 g,
    ← marginal_comp_mul_Pw_eq_JL δ lets (Finset.nodup_toList _) (fun x => ENNReal.ofReal (φ x))
      (ENNReal.measurable_ofReal.comp hφ.measurable) g 0]
  have hu : (lets (k := k) (r := r)).toFinset = Finset.univ := by simp [lets]
  rw [hu, lmarginal_univ]
  have hpi : Measure.pi (μI (k := k) (r := r)) = (volume : Measure (LieAlgebraBasisIndex k r → ℝ)).restrict (Icc 0 1) := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  rw [hpi]
  rfl

end ArtinGaloisProofs.WhittakerSobolevBound
