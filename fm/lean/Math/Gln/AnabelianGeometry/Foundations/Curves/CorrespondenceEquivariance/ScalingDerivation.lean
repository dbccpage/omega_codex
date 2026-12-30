import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.GenericPointPushforward
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem residue_smul₂ {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) (w : Ω) (x : C.F) : Δ.rs V (w • x) = w * Δ.rs V x := by
  have h0 := residue_smul_add hp hU hC Δ V 1 0 0
  simp only [smul_zero, add_zero, one_mul] at h0
  have h00 : Δ.rs V 0 = 0 := by
    have := congrArg (fun z => z - Δ.rs V 0) h0
    simpa using this.symm
  have h := residue_smul_add hp hU hC Δ V w x 0
  rwa [add_zero, h00, add_zero] at h

theorem lf_const_mul {C : Cv K Ω} {E : IntermediateField K Ω} {D : Ω → Ω} {δ : C.F → C.F}
    (hL : IsDerivationLiftToFunctions C E D δ) {w : Ω} (hw : w ∈ E) :
    IsDerivationLiftToFunctions C E (fun a => w * D a) (fun f => algebraMap Ω C.F w * δ f) := by
  have hwF : algebraMap Ω C.F w ∈ C.FunctionSubfieldOver E := Subfield.subset_closure (Or.inr ⟨w, hw, rfl⟩)
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hL.1 a ha b hb
    refine ⟨Subfield.mul_mem _ hwF h1, by simp only [h2, mul_add], by simp only [h3]; ring⟩
  · simp only [hL.2 a ha, map_mul]

theorem av_algebraMap_mul {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (δ : C.F → C.F) (w : Ω) (X : C.Dv) (g : C.CurvePlace₂ → C.F) (h : C.F) :
    Δ.av (fun f => algebraMap Ω C.F w * δ f) 0 X g h = w * Δ.av δ 0 X g h := by
  unfold CoordinateDerivation₂.av
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← residue_smul₂ hp hU hC Δ V w]
  congr 1
  simp only [Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero,
    Algebra.smul_def]
  ring

end PadicSections.G.Mv
