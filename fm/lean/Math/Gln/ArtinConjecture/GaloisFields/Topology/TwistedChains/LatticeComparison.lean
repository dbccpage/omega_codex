import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.StandardTransport
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.LatticeVectorStabilizer
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

theorem latCmp_holds : LatCmp := by
  intro K _ _ N b
  choose n hn0 hn using fun p : Fin N × Fin N => ArtinGaloisProofs.z4trunc.denom1 (b.val p.1 p.2)
  refine ⟨∏ p, n p, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => hn0 p), fun a v hv w i => ?_⟩
  have hv' : (fun j => algebraMap K (w.adicCompletion K) ((((∏ p, n p : ℕ) : K) • v) j)) =
      ((∏ p, n p : ℕ) : w.adicCompletion K) • fun j => algebraMap K (w.adicCompletion K) (v j) := by
    funext j
    simp
  have e : (((cpt w a)⁻¹).val *ᵥ fun j => algebraMap K (w.adicCompletion K) ((((∏ p, n p : ℕ) : K) • v) j)) =
      (((∏ p, n p : ℕ) : w.adicCompletion K) • (cpt w b).val) *ᵥ
        (((cpt w (a * b))⁻¹).val *ᵥ fun j => algebraMap K (w.adicCompletion K) (v j)) := by
    rw [hv', Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, map_mul,
      _root_.mul_inv_rev, mul_inv_cancel_left]
  rw [e]
  refine ArtinGaloisProofs.z4trunc.mulVec_int (fun i j => ?_) (hv w) i
  show ‖((∏ p, n p : ℕ) : w.adicCompletion K) * (b.val i j) w‖ ≤ 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j)), Nat.cast_mul,
    mul_comm ((n (i, j) : ℕ) : w.adicCompletion K), mul_assoc, norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hn (i, j) w)
  simpa using ArtinGaloisProofs.z4trunc.norm_int_alg w (isIntegral_algebraMap (R := ℤ) (A := K)
    (x := ((∏ p ∈ Finset.univ.erase (i, j), n p : ℕ) : ℤ)))

theorem mul_rpow_pos (x : ℝ) {y : ℝ} (hy : 0 < y) (r : ℝ) : (x * y) ^ r = x ^ r * y ^ r := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.mul_rpow hx hy.le
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    rw [Real.rpow_def_of_neg hxy, Real.rpow_def_of_neg hx, Real.rpow_def_of_pos hy,
      Real.log_mul hx.ne hy.ne', add_mul, Real.exp_add]
    ring

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem twistedNormalizedLength_eq' (X : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (z : X.Z) (v : Fin N → K) :
    twistedNormalizedLength X b z v = X.scaleFreeLength z v * Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) := by
  unfold twistedNormalizedLength Setup.scaleFreeLength Setup.m
  rw [ArtinGaloisProofs.z6quo.adelicDet_mul₄, ← mul_assoc, mul_rpow_pos _ (ArtinGaloisProofs.z6quo.adelicDet_pos₃ b)]
  ring

end ArtinGaloisProofs.TwistedSlabComparison
