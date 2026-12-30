import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.QuotientIntegral
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem wt_real (a : Fin n → ℤ) : (∏ i : Fin n, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)) =
    (δnh x.v a ^ 2)⁻¹ := by
  have e := LocalFunctionalEquation.wt (x := x) a
  apply Complex.ofReal_injective
  rw [← e]; push_cast; rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem lintegral_maximalCompact_eq_mul_haar (D : Ms x) : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ φ : x.G n → ℝ≥0∞,
    ∫⁻ k, φ k.1 ∂D.dk n = c * ∫⁻ k : IntegralGLSubgroup x.v (Fin n), φ k.1 ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ := by
  have := D.haarK n
  have : BorelSpace (RamanujanSelberg.KO x.v n) := ⟨rfl⟩
  have : CompactSpace (RamanujanSelberg.KO x.v n) := (LocalFunctionalEquation.integralGLContinuousMulEquiv x n).symm.toHomeomorph.compactSpace
  have := LocalFunctionalEquation.sc2 x.v n
  have : CompactSpace (IntegralGLSubgroup x.v (Fin n)) := (LocalFunctionalEquation.integralGLContinuousMulEquiv x n).toHomeomorph.compactSpace
  have := (LocalFunctionalEquation.integralGLContinuousMulEquiv x n).isHaarMeasure_map (D.dk n)
  obtain ⟨c, c0, h⟩ := haar_eq_smul ((D.dk n).map (LocalFunctionalEquation.integralGLContinuousMulEquiv x n)) (normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ)
  refine ⟨c, c0, fun φ => ?_⟩
  have e1 : ∫⁻ k, φ k.1 ∂D.dk n = ∫⁻ k, φ k.1 ∂(D.dk n).map (LocalFunctionalEquation.integralGLContinuousMulEquiv x n) :=
    (lintegral_map_equiv (fun k : IntegralGLSubgroup x.v (Fin n) => φ k.1) (LocalFunctionalEquation.integralGLContinuousMulEquiv x n).toHomeomorph.toMeasurableEquiv).symm
  rw [e1, h, lintegral_smul_measure]; rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem lintegral_eq_mul_unipotentQuotientIntegral (D : Ms x) : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞,
    ArtinGalois.LocalZetaUnfolding.iwasawaLintegral D f = c * UnipotentQuotientIntegral₃ x n (fun g => f g.val) := by
  obtain ⟨c, c0, hc⟩ := lintegral_maximalCompact_eq_mul_haar (n := n) D
  have := LocalFunctionalEquation.sc2 x.v n
  have : CompactSpace (IntegralGLSubgroup x.v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  refine ⟨c, c0, fun f => ?_⟩
  unfold ArtinGalois.LocalZetaUnfolding.iwasawaLintegral UnipotentQuotientIntegral₃
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  obtain ⟨u, hu, d⟩ := LocalFunctionalEquation.exists_unit_diagonal_uniformizer_pow D a
  have hK := LocalLanglandsCorrespondence.psi.dg_mem_integralGL_of_norm_eq_one u hu
  have e : ∫⁻ k, f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk n =
      c * ∫⁻ k : IntegralGLSubgroup x.v (Fin n), f (tμ n x.v a * k.1).val ∂normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ := by
    have e2 : (fun k : RamanujanSelberg.KO x.v n => f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)) =
        fun k => (fun g : x.G n => f (tμ n x.v a * (dg u * g)).val) k.1 := funext fun k => by
      rw [d, ← Units.val_mul, mul_assoc]
    rw [e2, hc (fun g : x.G n => f (tμ n x.v a * (dg u * g)).val)]
    congr 1
    exact lintegral_mul_left_eq_self (μ := normalizedHaar (IntegralGLSubgroup x.v (Fin n)) Set.univ)
      (fun k : IntegralGLSubgroup x.v (Fin n) => f (tμ n x.v a * k.1).val) ⟨dg u, hK⟩
  rw [e, wt_real]; ring

theorem meas_val : Measurable (fun g : x.G n => (fun i j => g.val i j : Fin n → Fin n → x.K)) := by
  have : OpensMeasurableSpace (Fin n → Fin n → x.K) := ⟨le_rfl⟩
  exact (continuous_pi fun i => continuous_pi fun j => gl_entry_cont i j).measurable

theorem meas_comp {F : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞}
    (hF : Measurable (fun M : Fin n → Fin n → x.K => F (Matrix.of M))) {f : x.G n → x.G n} (hf : Continuous f) :
    Measurable (fun g => F (f g).val) :=
  hF.comp (meas_val.comp hf.measurable)

theorem val_eq_unipotent_coords (u : WhittakerFunctionals.UpperUnipotentGroup n x.v) : u.1.val = ArtinGalois.LocalZetaUnfolding.unip (co u.1.val) := by
  rw [← ArtinGalois.LocalZetaUnfolding.val_unipotentGL, ← ArtinGaloisProofs.IwasawaHaarMeasure.uM_eq_unipG, unipotentChart_coords u.2]

theorem part2 (D : Ms x) {F : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞}
    (hF : Measurable (fun M : Fin n → Fin n → x.K => F (Matrix.of M)))
    (hN : ∀ v M, F (ArtinGalois.LocalZetaUnfolding.unip v * M) = F M) (h : x.G n) :
    ArtinGalois.LocalZetaUnfolding.iwasawaLintegral D (fun M => F (M * h.val)) = ArtinGalois.LocalZetaUnfolding.iwasawaLintegral D F := by
  obtain ⟨c, -, hc⟩ := lintegral_eq_mul_unipotentQuotientIntegral (n := n) D
  rw [hc, hc]
  congr 1
  have e : (fun g : x.G n => F (g.val * h.val)) = fun g => (fun g : x.G n => F g.val) (g * h) :=
    funext fun g => by show F (g.val * h.val) = F (g * h).val; rw [Units.val_mul]
  rw [e]
  exact lq_right (meas_comp hF continuous_id) (fun u g => by
    show F (u.1 * g).val = F g.val
    rw [Units.val_mul, val_eq_unipotent_coords u, hN]) h

end ArtinGaloisProofs.z6swap
