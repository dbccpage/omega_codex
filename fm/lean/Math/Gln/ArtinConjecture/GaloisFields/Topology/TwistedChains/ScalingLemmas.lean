import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.SmallCoveringReduction
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FundamentalDomains.SlabUnfolding
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.FundamentalChainIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormGrowth.ConeBounds
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.SlabPairingWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}

theorem inv_smul_all (r : ℝ) (hr : r ≠ 0) (M : Matrix (Fin N) (Fin N) ℂ) :
    ((r : ℂ) • M)⁻¹ = ((r⁻¹ : ℝ) : ℂ) • M⁻¹ := by
  by_cases h : IsUnit M.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ h, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hr, Complex.ofReal_one, one_smul]
  · have h' : ¬ IsUnit ((r : ℂ) • M).det := by
      rw [Matrix.det_smul]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, smul_zero]

theorem vector_length_smul_point {r : ℝ} (hr : 0 < r) (x : X.H) (v : Fin N → K) : X.columnLength (r • x) v = r⁻¹ * X.columnLength x v := by
  rw [Setup.columnLength, Setup.columnLength, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hh : hm ((r • x) σ) = (r : ℂ) • hm (x σ) := ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅ r (x σ)
  rw [hh, inv_smul_all r hr.ne', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem dete_smul_eq_pow_mul (r : ℝ) (x : X.H) : X.detProduct₂ (r • x) = r ^ (N * Fintype.card X.Φ) * X.detProduct₂ x := by
  rw [Setup.detProduct₂, Setup.detProduct₂, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [show hm ((r • x) σ) = (r : ℂ) • hm (x σ) from ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅ r (x σ), Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem scaleFreeLength_smul {r : ℝ} (hr : 0 < r) (z : X.Z) (v : Fin N → K) : X.scaleFreeLength (r • z.1, z.2) v = X.scaleFreeLength z v := by
  have hne : N * Fintype.card X.Φ ≠ 0 := (Nat.mul_pos X.pos (ArtinGaloisProofs.z4trunc.card_pos X)).ne'
  have hm' : X.m (r • z.1, z.2) = X.m z * r ^ (N * Fintype.card X.Φ) := by
    unfold Setup.m
    rw [dete_smul_eq_pow_mul]
    ring
  rw [Setup.scaleFreeLength, Setup.scaleFreeLength, vector_length_smul_point hr, hm', mul_rpow_pos _ (pow_pos hr _), one_div, ← Nat.cast_mul,
    Real.pow_rpow_inv_natCast hr.le hne]
  field_simp

theorem twistedNormalizedLength_smul {r : ℝ} (hr : 0 < r) (b : FiniteAdelicGeneralLinear₂ K N) (z : X.Z) (v : Fin N → K) :
    twistedNormalizedLength X b (r • z.1, z.2) v = twistedNormalizedLength X b z v := by
  rw [twistedNormalizedLength_eq', twistedNormalizedLength_eq', scaleFreeLength_smul hr]

theorem smul_mem_openSimplexCone_iff {r : ℝ} (hr : 0 < r) {d : ℕ} (σ : Fin d → X.Z) (y : X.H) :
    r • y ∈ X.openSimplexCone σ ↔ y ∈ X.openSimplexCone σ := by
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨fun i => r⁻¹ * t i, fun i => mul_pos (inv_pos.2 hr) (ht i), ?_⟩
    have e : y = r⁻¹ • (r • y) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [e, he, Finset.smul_sum]
    simp only [smul_smul]
  · rintro ⟨t, ht, he⟩
    refine ⟨fun i => r * t i, fun i => mul_pos hr (ht i), ?_⟩
    rw [he, Finset.smul_sum]
    simp only [smul_smul]

theorem kap_pow (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) :
    (Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ))) ^ (N * Fintype.card X.Φ) = Setup.adet b := by
  have hne : N * Fintype.card X.Φ ≠ 0 := (Nat.mul_pos X.pos (ArtinGaloisProofs.z4trunc.card_pos X)).ne'
  rw [one_div, ← Nat.cast_mul, Real.rpow_inv_natCast_pow (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b).le hne]

end ArtinGaloisProofs.TwistedSlabComparison
