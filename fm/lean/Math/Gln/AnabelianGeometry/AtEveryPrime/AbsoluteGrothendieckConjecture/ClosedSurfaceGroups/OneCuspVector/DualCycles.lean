import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.DualCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNormOperations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ActionInvolution

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem exists_br_nsmul_sub_one_eq_mul_atEveryPrime (D : PBAtEveryPrime p h) (a : Fin h → ℤ_[p]) (N : ℕ) : ∃ c : IteratedPowerSeries D.K, (∀ n, D.A n ⊤ c ∧ D.gn n c ≤ 1) ∧
    D.br (N • a) - 1 = c * (D.br a - 1) := by
  induction N with
  | zero => exact ⟨0, fun n => ⟨D.lp_A_zero, by rw [(D.componentNorm_eq_zero_iff D.lp_A_zero).2 rfl]; exact zero_le_one⟩,
      by rw [zero_smul, D.bracket_zero₂]; ring⟩
  | succ N ih =>
    obtain ⟨c, h1, h2⟩ := ih
    refine ⟨D.br a * c + 1, fun n => ?_, by rw [succ_nsmul, D.bracket_add₃]; linear_combination D.br a * h2⟩
    have h3 := D.lp_A_mul le_top (D.bracket_mem_levelRing n ⊤ a) (h1 n).1
    refine ⟨D.lp_A_add le_top h3 D.lp_A_one, (D.componentNorm_add_le_max h3 D.lp_A_one).trans (max_le ?_ ?_)⟩
    · rw [D.componentNorm_bracket_mul a (h1 n).1]; exact (h1 n).2
    · have h4 := D.br_OP_and_ga_eq_one n (D.Tn_zero_add_neg_act n).1
      rw [← D.bracket_zero₂, D.componentNorm_eq_gaussNorm_of_twoVarTate h4.1.1, h4.2.1]

theorem exists_dual_cycles_atEveryPrime (D : PDcAtEveryPrime p h R) : D.ca ≠ 0 ∧
    (∃ la : Fin R → IteratedPowerSeries D.K, (∀ n r, D.A n D.F (la r)) ∧ ∑ r, la r * D.cu r = D.br D.ca - 1) ∧
    ∀ kk : ℕ, ∃ η : Fin R → Fin R → IteratedPowerSeries D.K, (∀ n k r, D.A n ⊤ (η k r) ∧ D.gn n (η k r) ≤ 1) ∧
      (∀ k, D.d (η k) = 0) ∧ ∀ v, D.d v = 0 → ∃ t : IteratedPowerSeries D.K, ∀ k,
        bP D.Bm v (η k) = (D.br ((p : ℤ_[p]) ^ kk • D.ca) - 1) * v k - t * D.cu k := by
  obtain ⟨la, η, h0, h1, h2, h3, h4, h5⟩ := D.D2.choose_spec
  refine ⟨h0, ⟨la, h1, h2⟩, fun kk => ?_⟩
  obtain ⟨c, c1, c2⟩ := exists_br_nsmul_sub_one_eq_mul_atEveryPrime D.toPBAtEveryPrime D.ca (p ^ kk)
  have e : (p : ℤ_[p]) ^ kk • D.ca = p ^ kk • D.ca := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  refine ⟨fun k => io2 c • η k, fun n k r => ?_, fun k => ?_, fun v hv => ?_⟩
  · have a1 := D.A_io2 (c1 n).1
    have a2 := D.levelRing_mono_subfield n le_top (h3 n k r).1
    refine ⟨D.lp_A_mul le_top a1.1 a2, (D.componentNorm_mul_le a1.1 a2).trans ?_⟩
    rw [a1.2.1]
    exact mul_le_one₀ (c1 n).2 (D.componentNorm_nonneg_and_spectralNorm_nonneg n _).1 (h3 n k r).2
  · unfold PDcAtEveryPrime.d
    rw [fr_d_smul, h4, mul_zero]
  · obtain ⟨t, ht⟩ := h5 v hv
    refine ⟨c * t, fun k => ?_⟩
    rw [fr_b_smul, planeInvolution_planeInvolution, ht, e, c2]
    unfold PDcAtEveryPrime.ca
    ring

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
