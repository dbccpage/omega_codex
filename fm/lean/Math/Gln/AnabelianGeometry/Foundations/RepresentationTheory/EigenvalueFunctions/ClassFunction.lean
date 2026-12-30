import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.AdamsOperations

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial

theorem virtualEigenvalueFunction_classFunction {H : Type} [Group H] [TopologicalSpace H] (l : ℕ) [Fact l.Prime] :
    PadicSections.G.VirtualEigenvalueFunctions₂.R0c l (H := H) := by
  intro Dat io PP Hs f hf
  obtain ⟨⟨n, m, ρp, ρm, -, -, hρ⟩, -, -⟩ := hf
  constructor
  · intro h h' j hj hh'
    obtain ⟨Ap, Am, hf1, hp, hm⟩ := hρ h
    obtain ⟨Bp, Bm, hf2, hp', hm'⟩ := hρ h'
    have e : ∀ {k : ℕ} (ρ : Hs →* Matrix.GeneralLinearGroup (Fin k) (PadicAlgCl l)),
        (ρ h'.1⁻¹ : Matrix (Fin k) (Fin k) (PadicAlgCl l)) =
          (ρ h.1⁻¹ : Matrix (Fin k) (Fin k) (PadicAlgCl l)) ^ j := by
      intro k ρ
      rw [hh', ← inv_pow, map_pow, Units.val_pow_eq_pow_val]
    rw [e] at hp' hm'
    have ep := eigAt_unique io _ _ _ hp' (eigAt_pow io _ Ap j hj hp)
    have em := eigAt_unique io _ _ _ hm' (eigAt_pow io _ Am j hj hm)
    rw [hf2, hf1, map_sub, ← ofUnitsMultiset_map_pow, ← ofUnitsMultiset_map_pow, ep, em]
  · intro h h' x hx
    obtain ⟨Ap, Am, hf1, hp, hm⟩ := hρ h
    obtain ⟨Bp, Bm, hf2, hp', hm'⟩ := hρ h'
    have hi : h'.1⁻¹ = x * h.1⁻¹ * x⁻¹ := by rw [hx]; group
    have e : ∀ {k : ℕ} (ρ : Hs →* Matrix.GeneralLinearGroup (Fin k) (PadicAlgCl l)),
        (ρ h'.1⁻¹ : Matrix (Fin k) (Fin k) (PadicAlgCl l)) =
          (ρ x : Matrix (Fin k) (Fin k) (PadicAlgCl l)) *
            (ρ h.1⁻¹ : Matrix (Fin k) (Fin k) (PadicAlgCl l)) *
            (((ρ x)⁻¹ : Matrix.GeneralLinearGroup (Fin k) (PadicAlgCl l)) :
              Matrix (Fin k) (Fin k) (PadicAlgCl l)) := by
      intro k ρ
      rw [hi, map_mul, map_mul, Units.val_mul, Units.val_mul, map_inv ρ x]
    rw [e] at hp' hm'
    have ep := eigAt_unique io _ _ _ hp' (eigAt_conj io (ρp x) _ Ap hp)
    have em := eigAt_unique io _ _ _ hm' (eigAt_conj io (ρm x) _ Am hm)
    rw [hf2, hf1, ep, em]

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
