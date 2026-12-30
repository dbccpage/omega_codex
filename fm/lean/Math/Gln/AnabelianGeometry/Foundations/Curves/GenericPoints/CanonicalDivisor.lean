import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.NoBasePointStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Degree
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionOfSections

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₂ (hdeg : ∀ V : B.HPlace ka K, V.deg = 1) {D : B.HDiv ka K} (h0 : 0 ≤ D)
    (hd : D.deg = 0) : D = 0 := by
  rw [deg_eq_sum_of_forall_deg_eq_one hdeg, Finsupp.sum] at hd
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => (by simpa using h0 v))).1 hd
  ext v
  by_cases hv : v ∈ D.support
  · simpa using hz v hv
  · simpa using hv

theorem exists_functionDivisor_eq_sub_canonical [IsAlgClosed ka] (hF : B.IsFunField ka K) {g : ℕ} (hg : B.IsGenus ka K (g : ℤ))
    (KK : B.HDiv ka K)
    (hRR : ∀ D : B.HDiv ka K, (Module.finrank ka (B.LSp D) : ℤ) - Module.finrank ka (B.LSp (KK - D)) =
      B.HDiv.deg D + 1 - g)
    (E : B.HDiv ka K) (hE : Module.finrank ka (B.LSp E) = g) (hEd : E.deg = 2 * (g : ℤ) - 2) :
    ∃ h : K, h ≠ 0 ∧ dvF ka h = E - KK := by
  obtain ⟨-, hu, hd, h00, -, hdeg, -⟩ := PadicSections.V.CBaseT_base ka K hF
  have r0 := hRR 0
  have rK := hRR KK
  have rE := hRR E
  rw [sub_zero] at r0
  rw [sub_self] at rK
  rw [h00] at r0 rK
  have hd0 : (0 : B.HDiv ka K).deg = 0 := by simp [deg_eq_sum_of_forall_deg_eq_one hdeg]
  rw [hd0] at r0
  rw [hE, hEd] at rE
  have hKd : KK.deg = 2 * (g : ℤ) - 2 := by push_cast at r0 rK ⊢; linarith
  have hpos : 0 < Module.finrank ka (B.LSp (KK - E)) := by
    have : (Module.finrank ka (B.LSp (KK - E)) : ℤ) = 1 := by push_cast at rE ⊢; linarith
    omega
  haveI := (hg.1 (KK - E)).1
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hh0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  have hmem := (mem_riemannRochSpace_iff_functionDivisor_add_nonneg hu hd hh0 _).1 x.2
  have hprin : dvF ka (x : K) ∈ B.Prin ka K := ⟨x, hh0, isDivOf_principalDivisor hd hh0⟩
  have hdp := deg_eq_zero_of_principal hF hprin
  have hsplit : (KK - E).deg + E.deg = KK.deg := by
    rw [← deg_add_of_forall_deg_eq_one hdeg, sub_add_cancel]
  have hz := divisor_eq_zero_of_nonneg_of_deg_eq_zero₂ hdeg hmem (by rw [deg_add_of_forall_deg_eq_one hdeg, hdp]; linarith)
  refine ⟨x, hh0, ?_⟩
  calc dvF ka (x : K) = (dvF ka (x : K) + (KK - E)) - (KK - E) := by abel
    _ = E - KK := by rw [hz]; abel

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
