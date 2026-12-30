import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponentialNonPower

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

lemma w_lin_mem (a : padicRationalSpace p S.h) (i : Fin S.g) : S.lin a i ∈ S.F' := by
  induction i using Fin.cases with
  | zero =>
    show S.be a ∈ S.F'
    exact sum_mem fun j _ => mul_mem (S.C_le_F' (S.c_mem j a)) (S.H'_le_F' (S.pointCoordMem j))
  | succ l =>
    show S.up l a ∈ S.F'
    exact S.C_le_F' (S.up_mem l a)

lemma w_lin_nsmul (a : padicRationalSpace p S.h) (n : ℕ) : S.lin (n • a) = n • S.lin a := by
  induction n with
  | zero => rw [zero_smul, zero_smul, aedeca_lin_zero]
  | succ n ih => rw [succ_nsmul, aedeca_lin_add, ih, succ_nsmul]

theorem kummer_hypothesis_polydisc_exp (hN : W4Norm S) {F : Subfield Cp} (hF : S.F' ≤ F) (a : padicRationalSpace p S.h)
    (ha : a ∉ aedeca_small S) (hpa : p • a ∈ aedeca_small S) (z : FractionRing (S.PolydiscTateAlgebra F)) :
    z ^ p ≠ algebraMap (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F))
      ⟨S.expLin (S.lin (p • a)), w_exp_mem (S.lin (p • a))
        (fun j => hF (w_lin_mem S _ j)) ((aedeca_mem_small S).mp hpa)⟩ := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
    (fun i => S.rad i * ‖S.lin a i‖) Finset.univ_nonempty
  have hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := S.norm_p
  have hlinp : ∀ j, S.rad j * ‖S.lin (p • a) j‖ = (p : ℝ)⁻¹ * (S.rad j * ‖S.lin a j‖) := by
    intro j
    rw [w_lin_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul, hpC]
    ring
  have hmax : ∀ j, S.rad j * ‖S.lin (p • a) j‖ ≤ S.rad i0 * ‖S.lin (p • a) i0‖ := by
    intro j
    rw [hlinp, hlinp]
    exact mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j)) (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hg : S.gnorm a = S.rad i0 * ‖S.lin a i0‖ := by
    show (⨆ i, S.rad i * ‖S.lin a i‖) = _
    apply le_antisymm
    · exact ciSup_le fun j => hi0 j (Finset.mem_univ j)
    · exact le_ciSup (f := fun i => S.rad i * ‖S.lin a i‖) (Set.finite_range _).bddAbove i0
  have hge : expConvergenceRadius p ≤ S.gnorm a := by
    rw [aedeca_mem_small] at ha
    push Not at ha
    obtain ⟨j, hj⟩ := ha
    rw [hg]; exact hj.trans (hi0 j (Finset.mem_univ j))
  have hgt : expConvergenceRadius p < S.gnorm a := lt_of_le_of_ne hge (Ne.symm (hN.ne_expConvergenceRadius a))
  have hlo : expConvergenceRadius p / p < S.rad i0 * ‖S.lin (p • a) i0‖ := by
    rw [hlinp, ← hg, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr (by exact_mod_cast hp.out.pos))
  exact w_notPow S (S.lin (p • a)) (fun j => hF (w_lin_mem S _ j))
    ((aedeca_mem_small S).mp hpa) i0 hmax hlo z

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
