import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.CartierCoefficients

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem liftKillsFunctions_holds : LiftKillsRationalFunctions := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ hkL hLf hδt f hf
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hD2 := derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hCa := cartierOperatorStatement_of_derivation derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have ht : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  have htL : Δ.t₀ ∈ C.FunctionSubfieldOver L := FL_monotone_of_le C hkL ht
  obtain ⟨a, ha, -⟩ := hD2.2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f
  have hai : ∀ i, a i ∈ C.FunctionSubfieldOver L := by
    intro i
    rw [← cartier_sum_mul_coordinate_pow_eq_coeff Δ p hCa.1 hCa.2.1.1 hCa.2.1.2.1 a i, ← ha]
    exact FL_monotone_of_le C hkL (cartierPreservesFunctions_holds p K k Ω hp hU C hC Δ (k0 K k Ω) hCl _
      (Subfield.mul_mem _ hf (Subfield.pow_mem _ ht _)))
  have hd := hLf.1
  rw [ha]
  refine (derOn_sum_mem_and_eq_zero hd Finset.univ _ (fun i _ => Subfield.mul_mem _
    (Subfield.pow_mem _ (hai i) _) (Subfield.pow_mem _ htL _)) (fun i _ => ?_)).2
  rw [(hd _ (Subfield.pow_mem _ (hai i) _) _ (Subfield.pow_mem _ htL _)).2.2,
    derOn_pow hd (hai i), derOn_pow hd htL, hδt, CharP.cast_eq_zero C.F p]
  ring

end PadicSections.G.Mv
