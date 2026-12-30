import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {r : ℕ}

abbrev mu (D : LocalCorrespondence.Ms x) (ι : Type) [Fintype ι] : Measure (ι → x.K) := Measure.pi fun _ => D.dx

instance borel₂ : BorelSpace x.K := ⟨rfl⟩

theorem hat_hat (D : LocalCorrespondence.Ms x) {φ : (Fin r → x.K) → ℂ} (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ)
    (y : Fin r → x.K) : LocalCorrespondence.hat D (LocalCorrespondence.hat D φ) y = φ (-y) := by
  obtain ⟨c, hc⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  have h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) D.ψ c := hc
  have e : ∀ f : (Fin r → x.K) → ℂ, LocalCorrespondence.hat D f = AutomorphicRepresentationsGL.hat D.ψ f := (LocalCorrespondence.jacquet_piatetskiShapiro_first_statement x D).2 r
  have e1 : AutomorphicRepresentationsGL.hat D.ψ φ =
      (((AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ r : ℝ) : ℂ) • h.W ⟨φ, h1, h2⟩).1 := rfl
  rw [e, e, e1]
  show (((AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ r : ℝ) : ℂ) •
    h.W (((AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ r : ℝ) : ℂ) • h.W ⟨φ, h1, h2⟩)).1 y = φ (-y)
  rw [map_smul, smul_smul, ← Module.End.mul_apply, h.WW, LinearMap.smul_apply, smul_smul]
  have s := LocalHarmonicAnalysis.RankinSelbergGammaFactors.selfDualVolume_sq_mul_zpow h
  have p : ((AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ r : ℝ) : ℂ) * ((AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ r : ℝ) : ℂ) *
      ((SymplecticTransfer.qv x.v ^ ((r : ℤ) * c) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_eq_one, ← mul_pow, ← pow_two, mul_comm (r : ℤ) c,
      _root_.zpow_mul, zpow_natCast, ← mul_pow, s, one_pow]
  rw [p, one_smul, LocalHarmonicAnalysis.WeilRepresentationPresentation.leviOperator_apply]
  show φ _ = φ (-y)
  congr 1
  funext i
  simp [SymplecticTransfer.dg, vecMul_diagonal]

theorem inversion (D : LocalCorrespondence.Ms x) {η : (Fin r → x.K) → ℂ} (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η)
    (u : Fin r → x.K) :
    (∫ z, (∫ v, η v * (D.ψ (-(∑ i, v i * z i)) : ℂ) ∂mu D (Fin r)) * (D.ψ (u ⬝ᵥ z) : ℂ) ∂mu D (Fin r)) = η u := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have e : ∀ z, (∫ v, η v * (D.ψ (-(∑ i, v i * z i)) : ℂ) ∂mu D (Fin r)) = LocalCorrespondence.hat D η (-z) := fun z => by
    simp only [LocalCorrespondence.hat, dotProduct_neg]; rfl
  simp only [e]
  rw [← integral_neg_eq_self]
  have := hat_hat D h1 h2 (-u)
  rw [neg_neg] at this
  rw [← this]
  show _ = ∫ z, LocalCorrespondence.hat D η z * (D.ψ (z ⬝ᵥ -u) : ℂ) ∂mu D (Fin r)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [neg_neg, dotProduct_neg]
  rw [dotProduct_comm]

theorem subst_vecMul (D : LocalCorrespondence.Ms x) (a : x.G r) (f g : (Fin r → x.K) → ℂ) :
    (∫ v, f v * g (v ᵥ* (a⁻¹).val) ∂mu D (Fin r)) =
      (‖a.val.det‖ : ℂ) * ∫ w, f (w ᵥ* a.val) * g w ∂mu D (Fin r) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have e := SymplecticTransfer.vec_integral_vecMul (mu D (Fin r)) a fun v => f v * g (v ᵥ* (a⁻¹).val)
  have d : ‖a.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero a)
  simp only [vecMul_vecMul, Units.mul_inv, vecMul_one] at e
  rw [e, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast d), one_mul]

end ArtinGaloisProofs.WhittakerUnipotentIntegral₂
