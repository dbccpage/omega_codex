import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftWhittakerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.AngularPart
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

def WeightedWhittakerNorm (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin r) 𝕜) : ℝ := ‖W (up hr h)‖ * md h.val.det ^ (-((n : ℝ) - r) / 2)

lemma norm_addChar₃ (x : 𝕜) : ‖ek x‖ = 1 := by unfold ek; rw [Complex.norm_exp]; simp

lemma Ar_nonneg (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin r) 𝕜) : 0 ≤ WeightedWhittakerNorm hr W h :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _)

lemma measurable_Ar (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) : Measurable (WeightedWhittakerNorm hr W) := by
  unfold WeightedWhittakerNorm
  refine (hW.comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 hr)).norm.measurable.mul (Measurable.pow_const ?_ _)
  exact (continuous_modulus₆.comp (Continuous.matrix_det Units.continuous_val)).measurable

lemma Ar_unipotent_mul (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (hW : ∀ y g : GL (Fin n) 𝕜, Uni y → W (y * g) = ek (1 * sup 0 y) * W g) (y h : GL (Fin r) 𝕜) (hy : Uni y) :
    WeightedWhittakerNorm hr W (y * h) = WeightedWhittakerNorm hr W h := by
  unfold WeightedWhittakerNorm
  rw [map_mul, hW _ _ (GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable.uni_up hr y hy), norm_mul, norm_addChar₃, one_mul, Units.val_mul, det_mul, GeneralLinearForms.Proofs₂.CellParametrisation.det_uni y hy, one_mul]

lemma modulus_prod₄ {ι : Type} (s : Finset ι) (x : ι → 𝕜) : md (∏ a ∈ s, x a) = ∏ a ∈ s, md (x a) := by
  simp [md, norm_prod, Finset.prod_pow]

lemma modulus_det_of_unitary (o : GL (Fin r) 𝕜) (h : IsUnitaryGL o) : md o.val.det = 1 := by
  unfold md; rw [GeneralLinearForms.Proofs₂.LeftMajorant.norm_det_eq_one_of_unitary o h, one_pow]

lemma mp_norm {t : 𝕜} (ht : t ≠ 0) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := GeneralLinearForms.Proofs₂.LeftMajorant.mp_nrm ht s

lemma diagUnit_val₅ (b : Tri r → 𝕜) (a : Fin r) (h : b (dgT a) ≠ 0) : (ArchimedeanRankinSelberg.du b a).val = b (dgT a) := by
  unfold ArchimedeanRankinSelberg.du; rw [dif_neg h]; rfl

lemma step1 (hflw : PrincipalSeriesLowerTriangularValues) (hcn : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ‖ch x t‖ = md t.val ^ x.2.re) (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (X X' : List CharacterEntry) (f F : GL (Fin r) 𝕜 → ℂ) (σ : Fin r → ℝ) (hF : F ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X')
    (hX : ∀ a, (xr r X' a).2.re = (xr r X a).2.re + σ a) (o : GL (Fin r) 𝕜) (b : Tri r → 𝕜) (ho : IsUnitaryGL o) (hb : ∀ a, b (dgT a) ≠ 0) (hFf : ‖F (wl r * o)‖ = ‖f (wl r * o)‖) :
    ‖UnfoldedZetaIntegrand hr W X f (o, b) * ∏ a, ((md (b (dgT a)) ^ σ a : ℝ) : ℂ)‖ = ‖F (wl r * (ArchimedeanWhittakerIntegrals.lw b * o))‖ * WeightedWhittakerNorm hr W (ArchimedeanWhittakerIntegrals.lw b * o) * ∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1) := by
  obtain ⟨e1, e2⟩ := hflw 𝕜 r X' F hF b o hb
  have hβ : ∀ a, 0 < md (b (dgT a)) := fun a => md_pos (hb a)
  have hdet : md (ArchimedeanWhittakerIntegrals.lw b * o).val.det = ∏ a, md (b (dgT a)) := by
    have : (ArchimedeanWhittakerIntegrals.lw b).val.det = ∏ a, b (dgT a) := by
      have q := congrArg Units.val e2
      rw [Units.coe_prod] at q
      rw [← Finset.prod_congr rfl fun a _ => diagUnit_val₅ b a (hb a), ← q]; rfl
    rw [Units.val_mul, det_mul, modulus_map_mul, modulus_det_of_unitary o ho, mul_one, this, modulus_prod₄]
  unfold WeightedWhittakerNorm UnfoldedZetaIntegrand
  dsimp only
  rw [e1, hdet, ← Real.finset_prod_rpow _ _ (fun a _ => (hβ a).le)]
  simp only [norm_mul, norm_prod, Complex.norm_real, map_mul]
  rw [hFf]
  have n1 : ∀ (a : Fin r) (s : ℝ), ‖md (b (dgT a)) ^ s‖ = md (b (dgT a)) ^ s := fun a s => Real.norm_of_nonneg (Real.rpow_nonneg (hβ a).le _)
  have q : ∀ (Y : List CharacterEntry) (x : Fin r), ‖ArchimedeanWhittaker.ch (xr r Y x) (ArchimedeanRankinSelberg.du b x)‖ = md (b (dgT x)) ^ (xr r Y x).2.re := fun Y x => by rw [hcn, diagUnit_val₅ b x (hb x)]
  simp only [n1, mp_norm (hb _), diagUnit_val₅ b _ (hb _), q]
  have key : (∏ a : Fin r, md (b (dgT a)) ^ (xr r X a).2.re * md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1)) * ∏ a : Fin r, md (b (dgT a)) ^ σ a =
      (∏ a : Fin r, md (b (dgT a)) ^ (xr r X' a).2.re * md (b (dgT a)) ^ (((a.val : ℂ) - ((r : ℂ) - 1) / 2).re)) * (∏ a : Fin r, md (b (dgT a)) ^ (-((n : ℝ) - r) / 2)) *
        ∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_add (hβ a), ← Real.rpow_add (hβ a), ← Real.rpow_add (hβ a), ← Real.rpow_add (hβ a), ← Real.rpow_add (hβ a), hX a]
    congr 1
    simp
    ring
  calc _ = ‖f (wl r * o)‖ * ‖W (up hr (ArchimedeanWhittakerIntegrals.lw b) * up hr o)‖ * ((∏ a : Fin r, md (b (dgT a)) ^ (xr r X a).2.re * md (b (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1)) * ∏ a : Fin r, md (b (dgT a)) ^ σ a) := by ring
    _ = _ := by rw [key]; ring

end GeneralLinearForms.Proofs₂.LeftTriangularIntegral
