import Gln.AbelianVarieties.UniformBounds.Part01
import Gln.AbelianVarieties.UniformBounds.MumfordTate.HodgeBound
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Projection
set_option autoImplicit false

open Matrix AbelianUniformBounds AbelianUniformBounds.P.MumfordTateHodgeBound AbelianUniformBounds.P.MarkedBlockSum SiegelZilberPink Fintype in
theorem AndrePinkZannierTheory.P.isf (prj : AbelianUniformBounds.HomProjectionBound) (sml : AbelianUniformBounds.SmallHomomorphismSpan) (gen : AbelianUniformBounds.InjectiveElementOfSpan) (num : AbelianUniformBounds.NumericalBounds₂) : AndrePinkZannierTheory.ISF := by
  intro g R X n τ s ⟨big, sc⟩ rτ rs core ⟨α, hα, α0, _⟩
  obtain ⟨-, rR, hR⟩ := sc (g + g) le_rfl
  have c2 : card (SymplecticIndex g) = g + g := by simp
  have hj : fromBlocks (-cx s) 0 0 (-cx τ) = bl (Equiv.sumComm _ _) (Equiv.sumComm _ _) (-cx τ) (-cx s) :=
    (fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _).symm
  have hb : -cx (AndrePinkZannierTheory.blk τ s) = bl (ee finSumFinEquiv) (ee finSumFinEquiv) (-cx τ) (-cx s) := by
    rw [AndrePinkZannierTheory.blk, cxb _ rτ.1 rs.1, neg_blockSum]
  have z : ∀ {μ μ' : Type} (e : SymplecticIndex g ⊕ SymplecticIndex g ≃ μ) (e' : SymplecticIndex g ⊕ SymplecticIndex g ≃ μ'), zc ℝ (bl e e' (1 : Mat g ℤ) 1) = bl e e' 1 1 :=
    fun e e' => (blockSum_map _ _ _ _ Int.cast_zero).trans (congrArg₂ (bl e e') AbelianUniformBounds.P.Prj.zc_one AbelianUniformBounds.P.Prj.zc_one)
  obtain ⟨N, hN, pr, -⟩ := (prj (SymplecticIndex g ⊕ SymplecticIndex g) (g + g) R X (AndrePinkZannierTheory.blk τ s) (fromBlocks (-cx s) 0 0 (-cx τ)) big hR
    ⟨bl (ee finSumFinEquiv) (Equiv.sumComm _ _) 1 1, bl (Equiv.sumComm _ _) (ee finSumFinEquiv) 1 1,
      by rw [blockSum_mul, Matrix.mul_one, blockSum_one],
      by simp only [hj, hb, z, blockSum_mul, Matrix.mul_one, Matrix.one_mul],
      by simp only [hj, hb, z, blockSum_mul, Matrix.mul_one, Matrix.one_mul]⟩ core.1.1).2 core
  have r0 : (0 : ℝ) < SiegelZilberPink.N.red (g + g) := Nat.cast_pos.2 (SiegelZilberPink.N.red_pos _)
  obtain ⟨c', cE, c0, s4⟩ := SiegelZilberPink.siegel_quadratic_form_comparable_of_reduced g (1 / SiegelZilberPink.N.red (g + g)) (one_div_pos.2 r0) R big (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have s5 := (s4 τ rτ).1
  have s6 := (s4 s rs).1
  rw [← neg_transpose_mul_neg_J_eq_quadraticForm rτ.1] at s5
  rw [← neg_transpose_mul_neg_J_eq_quadraticForm rs.1] at s6
  have sm := sml Unit (SymplecticIndex g) (SymplecticIndex g) (.bare (-cx s)) (.bare (-cx τ)) (SiegelEffective.E 2 R) N c' 1 _ _ _ _ ⊥ (big.E 2)
    (SiegelEffective.up0 2 (by omega)) c0 cE (inv0 rs.1) (inv0 rτ.1) s6 s5
    ((AbelianUniformBounds.P.Prj.proj_unit _ N).2 ((AbelianUniformBounds.P.Prj.proj_unit (.bare (fromBlocks (-cx s) 0 0 (-cx τ))) N).1 pr))
  obtain ⟨a, u, δ, dl, a', δ0, e, -⟩ := gen (SymplecticIndex g) (SymplecticIndex g) R _ _ big (by omega) sm
    ⟨α, ⟨(Matrix.mul_neg _ _).trans ((congrArg Neg.neg hα.symm).trans (Matrix.neg_mul _ _).symm), fun s _ => by simp [Sys.bare]⟩,
      α.det.natAbs * α.det.natAbs, Nat.mul_pos (Int.natAbs_pos.2 α0) (Int.natAbs_pos.2 α0), α.det • α.adjugate, by
        rw [Matrix.smul_mul, adjugate_mul, smul_smul, ← natCast_zsmul, Int.natAbs_mul_self]⟩
  have y0 : δ ≤ pw 16 R X := dl.trans (num.1 1 15 16 R _ X big (by omega) (by omega) (by
    rw [pw, SiegelEffective.E_E]
    exact num.1 14 4 15 R N X big (by omega) (by omega) hN))
  have y1 : δ ^ card (SymplecticIndex g) ≤ pw 30 R X :=
    ((num.2.1 0 R δ big).2.2 _ (by omega)).2.1.trans (num.1 1 16 30 R δ X big (by omega) (by omega) y0)
  have d : a'.det.natAbs * a.det.natAbs = δ ^ card (SymplecticIndex g) := by
    rw [← Int.natAbs_mul, ← det_mul, e, ← natCast_zsmul, det_smul, det_one, mul_one, Int.natAbs_pow, Int.natAbs_natCast]
  have p := pow_pos δ0 (card (SymplecticIndex g))
  refine ⟨a, neg_injective ((Matrix.neg_mul _ _).symm.trans (u.1.symm.trans (Matrix.mul_neg _ _))), fun h => ?_,
    (Nat.le_of_dvd p (Dvd.intro_left _ d)).trans y1⟩
  rw [h, Int.natAbs_zero, mul_zero] at d
  exact p.ne d
