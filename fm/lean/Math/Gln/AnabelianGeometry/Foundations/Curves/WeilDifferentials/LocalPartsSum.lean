import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem wDat_apply_eq_zero_of_mem_RrA {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (a : B.HPlace k L → L) (ha : a ∈ PadicSections.K.RrA K0) : om a = 0 :=
  ((hW.2.2.2.2.2.1 K0).2 le_rfl) a ha

theorem pi_single_mem_RrA_of_valuation_le (K0 : B.HDiv k L) (x : B.HPlace k L) (f : L)
    (hf : ∀ t, B.IsUnif x t → x.1.valuation f ≤ x.1.valuation t ^ (-(K0 x))) :
    (Pi.single x f : B.HPlace k L → L) ∈ PadicSections.K.RrA K0 := by
  intro V t ht
  by_cases hV : V = x
  · subst hV; simpa using hf t ht
  · simp [Pi.single_apply, hV]

theorem single_kill {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (x : B.HPlace k L) (f : L)
    (hf : ∀ t, B.IsUnif x t → x.1.valuation f ≤ x.1.valuation t ^ (-(K0 x))) :
    om (Pi.single x f) = 0 :=
  wDat_apply_eq_zero_of_mem_RrA hW _ (pi_single_mem_RrA_of_valuation_le K0 x f hf)

theorem sum_weilDifferential_single_eq_zero {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (f : L) (S : Finset (B.HPlace k L))
    (hS : ∀ x ∉ S, ∀ t, B.IsUnif x t → x.1.valuation f ≤ x.1.valuation t ^ (-(K0 x))) :
    ∑ x ∈ S, om (Pi.single x f) = 0 := by
  have hsplit : PadicSections.K.PrincipalRepartition k f = (∑ x ∈ S, (Pi.single x f : B.HPlace k L → L)) +
      fun V => if V ∈ S then 0 else f := by
    funext V
    simp only [PadicSections.K.PrincipalRepartition, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
    by_cases hV : V ∈ S
    · rw [Finset.sum_eq_single V (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd hV h)]
      simp [hV]
    · rw [Finset.sum_eq_zero (fun b hb => by
        have : V ≠ b := fun h => hV (h ▸ hb)
        simp [this])]
      simp [hV]
  have hrest : (fun V => if V ∈ S then (0 : L) else f) ∈ PadicSections.K.RrA K0 := by
    intro V t ht
    by_cases hV : V ∈ S
    · simp [hV]
    · simpa [hV] using hS V hV t ht
  have h0 := hW.2.2.2.2.1 f
  rw [hsplit, map_add, wDat_apply_eq_zero_of_mem_RrA hW _ hrest, add_zero, map_sum] at h0
  exact h0

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
