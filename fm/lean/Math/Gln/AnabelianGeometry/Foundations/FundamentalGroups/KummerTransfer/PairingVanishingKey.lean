import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.CharacterUniquenessKey
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PerfectnessCharZeroFiniteField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PushforwardDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma

noncomputable section

namespace PadicSections
namespace G

open B

namespace KummerWeilPairingTransfer

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_nsmul_eq_of_forall_dvd (l : ℕ) (D : HDiv K F) (h : ∀ V, (l : ℤ) ∣ D V) : ∃ D' : HDiv K F, l • D' = D := by
  refine ⟨D.mapRange (fun n => n / (l : ℤ)) (by simp), ?_⟩
  ext V
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (h V)

theorem smul_inj {l : ℕ} (hl : l ≠ 0) {D D' : HDiv K F} (h : l • D = l • D') : D = D' := by
  ext V
  have := congrArg (fun X : HDiv K F => X V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hl) this

theorem deg0 [IsAlgClosed K] (hF : IsFunField K F) {l : ℕ} (hl : l ≠ 0) (D : HDiv K F) (f : F)
    (hf : f ≠ 0) (hD : IsDivOf K F f (l • D)) : D ∈ DegreeZeroDivisors K F := by
  have h1 := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed K F hF (l • D) ⟨f, hf, hD⟩
  have h2 : degHom K F (l • D) = 0 := h1
  rw [map_nsmul, nsmul_eq_mul] at h2
  exact (AddMonoidHom.mem_ker).2 ((mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hl))

theorem cl_zero (D : DegreeZeroDivisors K F) : PadicSections.V.DegreeZeroClass D = 0 ↔ (D : HDiv K F) ∈ Prin K F := by
  show (QuotientAddGroup.mk D : PicardZero K F) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

theorem cl_tors (l : ℕ) (D : DegreeZeroDivisors K F) (h : l • (D : HDiv K F) ∈ Prin K F) :
    l • PadicSections.V.DegreeZeroClass D = 0 := by
  show l • (QuotientAddGroup.mk D : PicardZero K F) = 0
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    AddSubgroup.coe_nsmul]
  exact h

theorem cl_eq (D E : DegreeZeroDivisors K F) (h : (E : HDiv K F) - D ∈ Prin K F) :
    PadicSections.V.DegreeZeroClass D = PadicSections.V.DegreeZeroClass E := by
  show (QuotientAddGroup.mk D : PicardZero K F) = QuotientAddGroup.mk E
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  simpa [sub_eq_neg_add] using h

theorem pair_zero {l : ℕ} (e : PicardZero K F → PicardZero K F → K) (hP : PadicSections.V.WeilPairingProperties₂ l e)
    (x : PicardZero K F) (hx : l • x = 0) (hl : l ≠ 0) : e x 0 = 1 := by
  have h := hP.2.1 0 0 x (smul_zero _) (smul_zero _) hx
  rw [add_zero] at h
  have hne : e 0 x ≠ 0 := by
    intro h0
    have := hP.1 0 x (smul_zero _) hx
    rw [h0, zero_pow hl] at this
    exact zero_ne_one this
  have h1 : e 0 x = 1 := mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)
  rw [hP.2.2.1 0 x (smul_zero _) hx, h1, inv_one]

end KummerWeilPairingTransfer

end G
end PadicSections

end
