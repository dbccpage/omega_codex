import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.Averaging

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutAuxiliaryIdele
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts
open GeneralLinearForms.Proofs₂.CompactAveragingTheorem (fin_idx near_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestMeasureAveraging (mean)

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → GeneralLinearForms.LevelCuts.CharacterMeanOperatorExists := by
  intro hb _ k _ _ _ _ m S M X χ M₁ μc M' U hX hc
  have h1 : χ 1 = 1 := by
    have h := hX.mul 1 X.one_mem 1 X.one_mem
    rw [mul_one] at h
    have h0 : χ 1 ≠ 0 := fun e => by
      have := hX.abs 1 X.one_mem
      rw [e] at this; simp at this
    exact (mul_right_cancel₀ h0 (by rw [one_mul]; exact h)).symm
  let N : Subgroup (G k m) :=
    { carrier := {y | y ∈ X ∧ χ y = 1 ∧ ∀ F : G k (m + 1) → ℂ, Lev S M' F → ∀ g, F (g * uh y) = F g}
      one_mem' := ⟨X.one_mem, h1, fun F _ g => by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨X.mul_mem ha.1 hb.1, by rw [hX.mul a ha.1 b hb.1, ha.2.1, hb.2.1, one_mul],
        fun F hF g => by rw [map_mul, ← mul_assoc, hb.2.2 F hF, ha.2.2 F hF]⟩
      inv_mem' := fun {a} ha => ⟨X.inv_mem ha.1, by
        have := hX.mul a ha.1 a⁻¹ (X.inv_mem ha.1)
        rw [mul_inv_cancel, h1, ha.2.1, one_mul] at this
        exact this.symm, fun F hF g => by
        have := ha.2.2 F hF (g * uh a⁻¹)
        rw [← this, mul_assoc, ← map_mul]; simp⟩ }
  have c := hb.cmp k m
  have dn : ∀ (M₂ : (Ad k)ˣ) (x : G k m), x ∈ X → Near Set.univ 1 M₂ x → Near S 0 M₂ x := fun M₂ x hx h =>
    ⟨by rw [(hX.on x hx).1]; simp, (hX.on x hx).2, h.2.2⟩
  have hfin : Finite (X ⧸ N.subgroupOf X) := fin_idx X N hX.cpt (fun x h => h)
    (inter_mem (c.opn 1 M' one_pos) (c.opn 1 M₁ one_pos)) fun x hx hV =>
      ⟨hx, (hX.lev x (dn M₁ x hx hV.2)).2, fun F hF g => hF _ g (near_adelicBlockEmbed hb.mat hb.cmp (dn M' x hx hV.1))⟩
  exact mean uh GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum.uh_injective X N χ hX.mul hX.abs (fun n hn => hn.1) (fun n hn => hn.2.1) (Lev S M')
    fun F hF n hn g => hn.2.2 F hF g

end GeneralLinearForms.Proofs₂.LevelCutAuxiliaryIdele
