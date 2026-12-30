import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.SphericallyCompleteFrames.WittCoefficientStep

namespace AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
noncomputable section
open AbsoluteGrothendieck.WittFrames.IntegralWittVectors WittVector

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p] {h : ℕ}

theorem map_cc_one :
    (1 : Matrix (Fin h) (Fin h) (WittVector p K)).map (constantCoeff : WittVector p K →+* K) = 1 := by
  rw [← RingHom.mapMatrix_apply, map_one]

theorem map_cc_teich (y : Matrix (Fin h) (Fin h) K) :
    (y.map (teichmuller p)).map (constantCoeff : WittVector p K →+* K) = y :=
  Matrix.ext fun a b => by simp only [Matrix.map_apply, cc_apply, teichmuller_coeff_zero]

theorem map_cc_smul (c : WittVector p K) (M : Matrix (Fin h) (Fin h) (WittVector p K)) :
    (c • M).map (constantCoeff : WittVector p K →+* K) =
      c.coeff 0 • M.map (constantCoeff : WittVector p K →+* K) :=
  Matrix.ext fun a b => by simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, cc_apply]

theorem isIntegralMatrix_of_isIntegralWittMatrix {M : Matrix (Fin h) (Fin h) (WittVector p K)} (hM : IsIntegralWittMatrix p M) :
    IsIntegralMatrix (M.map (constantCoeff : WittVector p K →+* K)) := fun a b => hM a b 0

theorem map_constantCoeff_mul_mul_eq_one {f0 fi0 : Matrix (Fin h) (Fin h) K} {g gi : Matrix (Fin h) (Fin h) (WittVector p K)}
    (hinv0 : f0 * fi0 = 1) (hinv : g * gi = 1) :
    gi.map (constantCoeff : WittVector p K →+* K) * f0 *
      (fi0 * g.map (constantCoeff : WittVector p K →+* K)) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc f0, hinv0, Matrix.one_mul, ← Matrix.map_mul,
    mul_eq_one_comm.1 hinv, map_cc_one]

theorem entryM (L : ℕ) {X : Matrix (Fin h) (Fin h) (WittVector p K)} (hX : MatrixEntriesInSubring (WittSubringOfLowCoeffs p (OO K) L) X) :
    ∃ Z : Matrix (Fin h) (Fin h) K, ∀ U : Matrix (Fin h) (Fin h) (WittVector p K),
      MatrixEntriesInSubring (WittSubringOfLowCoeffs p (OO K) (L + 1)) (X + (p : WittVector p K) ^ L • U) ↔
        IsIntegralMatrix (Z + U.map (constantCoeff : WittVector p K →+* K)) := by
  choose w hw using fun a b => entry L (hX a b)
  refine ⟨Matrix.of fun a b => (w a b).coeff 0, fun U => ?_⟩
  have hp : p ^ L ≠ 0 := pow_ne_zero L (Fact.out : p.Prime).ne_zero
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hw, pow_mem_integers_iff hp, mem_integers_iff_norm_le_one₄, add_coeff_zero]
  rfl

theorem step (hS : IsSphericallyCompleteSeq K) (gi g : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)) (μ : ℕ → WittVector p K)
    (f0 fi0 : Matrix (Fin h) (Fin h) K)
    (hm0 : ∀ j : ℕ, (μ j).coeff 0 ≠ 0) (hm1 : ∀ j : ℕ, ‖(μ j).coeff 0‖ ≤ ‖(μ (j + 1)).coeff 0‖)
    (hlim : Filter.Tendsto (fun j : ℕ => ‖(μ j).coeff 0‖) Filter.atTop (nhds 1))
    (hgg : ∀ j : ℕ, IsIntegralWittMatrix p (gi j * g (j + 1))) (hinv : ∀ j : ℕ, g j * gi j = 1) (hinv0 : f0 * fi0 = 1)
    (hc : ∀ j : ℕ, IsIntegralMatrix ((gi j).map (constantCoeff : WittVector p K →+* K) * f0))
    (hci : ∀ j : ℕ, IsIntegralMatrix ((μ j).coeff 0 • (fi0 * (g j).map (constantCoeff : WittVector p K →+* K))))
    (L : ℕ) (f : Matrix (Fin h) (Fin h) (WittVector p K))
    (hf0 : f.map (constantCoeff : WittVector p K →+* K) = f0)
    (hf : ∀ j : ℕ, MatrixEntriesInSubring (WittSubringOfLowCoeffs p (OO K) L) (gi j * f)) :
    ∃ y : Matrix (Fin h) (Fin h) K, ∀ j : ℕ,
      MatrixEntriesInSubring (WittSubringOfLowCoeffs p (OO K) (L + 1)) (gi j * (f + (p : WittVector p K) ^ L • (f * y.map (teichmuller p)))) := by
  choose Z hZ using fun j => entryM L (hf j)
  have hiff : ∀ (j : ℕ) (y : Matrix (Fin h) (Fin h) K),
      MatrixEntriesInSubring (WittSubringOfLowCoeffs p (OO K) (L + 1)) (gi j * (f + (p : WittVector p K) ^ L • (f * y.map (teichmuller p)))) ↔
        IsIntegralMatrix (Z j + (gi j).map (constantCoeff : WittVector p K →+* K) * f0 * y) := by
    intro j y
    rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hZ, Matrix.map_mul, Matrix.map_mul, hf0,
      map_cc_teich]
  obtain ⟨y, hy⟩ := common_point hS (fun j => (gi j).map (constantCoeff : WittVector p K →+* K) * f0)
    (fun j => fi0 * (g j).map (constantCoeff : WittVector p K →+* K)) Z (fun j => (μ j).coeff 0)
    hm0 hm1 hlim (fun j => map_constantCoeff_mul_mul_eq_one hinv0 (hinv j)) hc hci (fun j y hy1 => by
      refine (hiff j y).1 ?_
      have e : gi j * (f + (p : WittVector p K) ^ L • (f * y.map (teichmuller p))) =
          (gi j * g (j + 1)) * (gi (j + 1) * (f + (p : WittVector p K) ^ L • (f * y.map (teichmuller p)))) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (gi j), hinv (j + 1), Matrix.mul_one]
      rw [e]
      exact (MatrixEntriesInSubring.mono (wittSubring_le_truncatedWittSubring _ _) (isIntegralWittMatrix_iff.1 (hgg j))).mul ((hiff (j + 1) y).2 hy1))
  exact ⟨y, fun j => (hiff j y).2 (hy j)⟩

end
end AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
