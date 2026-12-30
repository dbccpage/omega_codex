import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.VanishingRiemannRochSpace

namespace PadicSections
namespace G

open B

theorem nonprincipalTranslateSeparates_holds : NonprincipalTranslateSeparates := by
  intro k F _ _ _ _ hF BB hC t ht0 htP
  obtain ⟨g, hRR⟩ := hC
  have iB := PadicSections.V.CBaseT_base k F hF
  have h1 := iB.2.2.2.2.2.1
  have hfin : ∀ D : HDiv k F, FiniteDimensional k (LSp D) := fun D => (hRR D).1
  have h2 : (2 • BB : HDiv k F) = BB + BB := two_smul _ _
  have hd2 : HDiv.deg (2 • BB) = 2 * HDiv.deg BB := by rw [h2, divisor_deg_add₃]; ring
  have hdBB : HDiv.deg BB = g - 1 := by
    have a := (hRR 0).2
    have b := (hRR (2 • BB)).2
    rw [sub_zero] at a
    rw [sub_self] at b
    rw [divisor_deg_zero₂] at a
    rw [hd2] at b
    omega
  have hnt : LSp (-t) = ⊥ := by
    by_contra hne
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hne
    obtain ⟨Df, hDf⟩ := iB.2.2.1 f hf0
    have hle := PadicSections.V.le_of_InL iB.2.1 hDf (PadicSections.V.inL_of_mem_LSp₂ hf)
    have hd : HDiv.deg Df = 0 := principalDivisorDegreeZeroAlgClosed_holds k F hF Df ⟨f, hf0, hDf⟩
    have hz := eq_zero_of_effective_of_deg_eq_zero h1 hle (by rw [divisor_deg_add₃, divisor_deg_neg₃, hd, ht0]; rfl)
    apply htP
    have : Df = t := by
      have := congrArg (· + t) hz
      simpa using this
    exact this ▸ ⟨f, hf0, hDf⟩
  have hE0 : (Module.finrank k (LSp (2 • BB + t)) : ℤ) = g - 1 := by
    have a := (hRR (2 • BB + t)).2
    have e : (2 • BB - (2 • BB + t) : HDiv k F) = -t := by abel
    rw [e, hnt, finrank_bot, divisor_deg_add₃, hd2, ht0] at a
    push_cast at a
    omega
  obtain ⟨D0, hD0, hdD0, hL⟩ := exists_effective_riemannRochSpace_sub_eq_bot hF hfin _ (2 • BB + t) le_rfl
  have hDt : LSp (D0 - t) = ⊥ := by
    have a := (hRR (D0 - t)).2
    have e : (2 • BB - (D0 - t) : HDiv k F) = 2 • BB + t - D0 := by abel
    rw [e, hL, finrank_bot, divisor_deg_sub₃, hdD0, hE0, ht0] at a
    push_cast at a
    have := hfin (D0 - t)
    exact Submodule.finrank_eq_zero.1 (by omega)
  refine ⟨D0 - BB - t, ?_, ?_, ?_⟩
  · rw [divisor_deg_sub₃, divisor_deg_sub₃, hdD0, hE0, hdBB, ht0]; ring
  · unfold HasNonzeroRiemannRochSpace
    have e : (BB + (D0 - BB - t) : HDiv k F) = D0 - t := by abel
    rw [e]; exact not_not.2 hDt
  · unfold HasNonzeroRiemannRochSpace
    have e : (BB + (D0 - BB - t + t) : HDiv k F) = D0 := by abel
    rw [e]
    intro hb
    have h1m : (1 : F) ∈ LSp D0 := PadicSections.V.mem_of_InL (PadicSections.V.one_InL hD0)
    rw [hb, Submodule.mem_bot] at h1m
    exact one_ne_zero h1m

end G
end PadicSections
