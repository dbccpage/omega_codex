import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingSphericalExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem main : WhittakerRays.St_o0 → WhittakerRays.St_o1 → WhittakerRays.St_o4 → WhittakerRays.St_sph → WhittakerExponentBound.St_full := by
  intro h0 h1 h4 hsph k _ _ _ _ v τ b hE hS hnd
  obtain ⟨o, ho⟩ := h0 k v τ hE
  obtain ⟨α, p, _, _, hlen, hex, hform⟩ := h4 k v τ o ho hE
  have hsub : b ⊆ (α : Multiset ℂ) := by
    intro z hz
    have hR := hsph k v τ b hE hS z hz
    have hz0 : z ≠ 0 := hR.1
    have hpos := ((h1 k v τ o hE ho z hz0).1).2 hR
    rw [hform z hz0] at hpos
    have : 0 < α.count z := by
      by_contra h
      have h' : α.count z = 0 := by omega
      rw [h'] at hpos
      have a1 : (0 : ℤ) ≤ (α.count (z / q v) : ℤ) := Int.natCast_nonneg _
      have a2 : (0 : ℤ) ≤ (p.count z : ℤ) := Int.natCast_nonneg _
      simp only [Nat.cast_zero] at hpos
      omega
    exact Multiset.mem_coe.2 (List.count_pos_iff.1 this)
  have hle : b ≤ (α : Multiset ℂ) := (Multiset.le_iff_subset hnd).2 hsub
  have hcard : (α : Multiset ℂ).card ≤ b.card := by rw [hS.1]; exact hlen
  have heq : b = (α : Multiset ℂ) := Multiset.eq_of_le_of_card_le hle hcard
  refine ⟨α, heq.symm, hex ?_⟩
  have := congrArg Multiset.card heq
  rw [hS.1] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.DoublingSphericalExponents
