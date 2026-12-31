import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.FrameGramMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.TwistedAction

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {D : PlaneClassDataAtEveryPrime p h R} {n : ℕ}

theorem InF_A_atEveryPrime {f : IteratedPowerSeries D.K} (hf : D.A n D.F f) : InF D.F f := by
  obtain ⟨S, hS⟩ := exists_subring_coeffs_mem_subfield D.F
  obtain ⟨T, g, rfl, hg⟩ := hf
  exact (hS _).1 (S.sum_mem fun a ha => S.mul_mem ((hS _).2 (planeExp_coeffs_mem_subfield (D.β_F a) (D.γ_F a))) ((hS _).2 (hg a ha).2))

theorem bP_eq_sum₃_atEveryPrime (v w : Fin R → IteratedPowerSeries D.K) : bP D.Bm v w = ∑ r, v r * ∑ s, D.Bm r s * io2 (w s) := rfl

theorem levelRing_sum_mul_involution_atEveryPrime {w : Fin R → IteratedPowerSeries D.K} (hw : ∀ r, D.A n D.F (w r)) (r : Fin R) :
    D.A n D.F (∑ s, D.Bm r s * io2 (w s)) :=
  levelRing_sum_atEveryPrime _ _ fun s _ => levelRing_mul_atEveryPrime (D.B_A n r s).1 (D.A_io2 (hw s)).1

theorem bP_sum_smul_right₂_atEveryPrime {m : ℕ} (v : Fin R → IteratedPowerSeries D.K) (μ : Fin m → IteratedPowerSeries D.K) (e : Fin m → Fin R → IteratedPowerSeries D.K) :
    bP D.Bm v (∑ k, μ k • e k) = ∑ k, io2 (μ k) * bP D.Bm v (e k) := by
  simp only [bP_eq_sum₃_atEveryPrime, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring

theorem io2_X_atEveryPrime : io2 (PowerSeries.X : IteratedPowerSeries D.K) = -PowerSeries.X := by
  simp [io2]

theorem bP_X_smul_right₂_atEveryPrime (v η : Fin R → IteratedPowerSeries D.K) :
    bP D.Bm v ((PowerSeries.X : IteratedPowerSeries D.K) • η) = -PowerSeries.X * bP D.Bm v η := by
  simp only [bP_eq_sum₃_atEveryPrime, Pi.smul_apply, smul_eq_mul, map_mul, io2_X_atEveryPrime, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem convergent_X_atEveryPrime : D.IsConvergentOverSubfield n (PowerSeries.X : IteratedPowerSeries D.K) := by
  refine ⟨(T2_X (D.r_pos n) (D.ρ_pos n)).1, fun i j => ?_⟩
  simp only [co, PowerSeries.coeff_X]
  split_ifs
  · rw [PowerSeries.coeff_one]
    split_ifs
    exacts [D.F.one_mem, D.F.zero_mem]
  · rw [map_zero]
    exact D.F.zero_mem

def planeGramMatrixAtEveryPrime {m : ℕ} (g : Matrix (Fin m) (Fin m) (TT D.K (D.ρ n))) : Matrix (Fin m) (Fin m) (IteratedPowerSeries D.K) :=
  g.map (fun f => (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K))
variable {n' : ℕ} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))}

theorem gram_entry_convergent_atEveryPrime (hF : D.Frame n n' D.F CE e g) (i k : Fin D.m) : D.IsConvergentOverSubfield n (planeGramMatrixAtEveryPrime g i k) := by
  constructor
  · refine (T2_C (D.r_pos n) (D.ρ_pos n) _).1.2 ?_
    have := (mem_TT _).1 (g i k).2
    rwa [abs_of_pos (D.ρ_pos n)] at this
  · intro a b
    have h1 : D.A n D.F (bP D.Bm (e i) (e k)) := by
      rw [bP_eq_sum₃_atEveryPrime]
      exact levelRing_sum_atEveryPrime _ _ fun r _ => levelRing_mul_atEveryPrime ((hF.1 i).1.1 r) (levelRing_sum_mul_involution_atEveryPrime (hF.1 k).1.1 r)
    have h2 := InF_A_atEveryPrime h1 (a + 1) b
    rw [hF.2.2.2.1 i k] at h2
    simp only [co, PowerSeries.coeff_succ_X_mul] at h2
    exact h2

theorem det_planeGramMatrix_ne_zero_atEveryPrime (hF : D.Frame n n' D.F CE e g) : (planeGramMatrixAtEveryPrime g).det ≠ 0 := by
  have := (hF.2.2.1.map ((PowerSeries.C (R := PowerSeries D.K)).comp (TT D.K (D.ρ n)).subtype)).ne_zero
  rwa [RingHom.map_det] at this
variable (hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n)

theorem det_map_planeGramMatrix_ne_zero_atEveryPrime (hF : D.Frame n n' D.F CE e g) : ((planeGramMatrixAtEveryPrime g).map (toLevelFractionFieldAtEveryPrime hG)).det ≠ 0 := by
  have hA : ∀ i k, D.A n D.F (planeGramMatrixAtEveryPrime g i k) := fun i k => levelRing_of_convergent_atEveryPrime (gram_entry_convergent_atEveryPrime hF i k)
  obtain ⟨M', -, h2, -⟩ := exists_subring_matrix_det_adjugate (bkSAtEveryPrime D.toPBAtEveryPrime n) (planeGramMatrixAtEveryPrime g) (fun i k => (mem_levelSubring_iff_atEveryPrime _ n).2 (hA i k))
  rw [← (toLevelFractionField_det_and_adjugate_atEveryPrime hG _ hA).1]
  exact toLevelFractionField_ne_zero_atEveryPrime hG (h2 ▸ (mem_levelSubring_iff_atEveryPrime _ n).1 M'.det.2) (det_planeGramMatrix_ne_zero_atEveryPrime hF)

theorem linearIndependent_frame_fractionField₂_atEveryPrime (hF : D.Frame n n' D.F CE e g) :
    LinearIndependent (bkΦAtEveryPrime hG) (fun i => fun r => toLevelFractionFieldAtEveryPrime hG (e i r)) := by
  refine Fintype.linearIndependent_iff.2 fun la hla => ?_
  have hX := toLevelFractionField_ne_zero_atEveryPrime hG (levelRing_of_convergent_atEveryPrime (convergent_X_atEveryPrime (D := D) (n := n))) PowerSeries.X_ne_zero
  have h0 : la ᵥ* (planeGramMatrixAtEveryPrime g).map (toLevelFractionFieldAtEveryPrime hG) = 0 := by
    ext k
    refine mul_left_cancel₀ hX ?_
    have e1 : ∀ i, toLevelFractionFieldAtEveryPrime hG PowerSeries.X * toLevelFractionFieldAtEveryPrime hG (planeGramMatrixAtEveryPrime g i k) =
        ∑ r, toLevelFractionFieldAtEveryPrime hG (e i r) * toLevelFractionFieldAtEveryPrime hG (∑ s, D.Bm r s * io2 (e k s)) := by
      intro i
      rw [← toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime convergent_X_atEveryPrime) (levelRing_of_convergent_atEveryPrime (gram_entry_convergent_atEveryPrime hF i k))]
      have := hF.2.2.2.1 i k
      rw [bP_eq_sum₃_atEveryPrime] at this
      rw [show (PowerSeries.X : IteratedPowerSeries D.K) * planeGramMatrixAtEveryPrime g i k = _ from this.symm,
        toLevelFractionField_sum_atEveryPrime hG _ _ fun r _ => levelRing_mul_atEveryPrime ((hF.1 i).1.1 r) (levelRing_sum_mul_involution_atEveryPrime (hF.1 k).1.1 r)]
      exact Finset.sum_congr rfl fun r _ => toLevelFractionField_mul_atEveryPrime hG ((hF.1 i).1.1 r) (levelRing_sum_mul_involution_atEveryPrime (hF.1 k).1.1 r)
    have e2 : ∀ r, ∑ i, la i * toLevelFractionFieldAtEveryPrime hG (e i r) = 0 := fun r => by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hla r
    simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, mul_zero, Finset.mul_sum, mul_left_comm _ (la _), e1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul, e2, zero_mul]
  exact fun i => congrFun (eq_zero_of_vecMul_eq_zero (det_map_planeGramMatrix_ne_zero_atEveryPrime hG hF) h0) i

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
