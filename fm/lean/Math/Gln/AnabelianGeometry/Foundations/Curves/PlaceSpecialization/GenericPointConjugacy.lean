import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Main02
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Part01

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_automorphism_generic_point {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P)
    (σ₀ : Ω ≃ₐ[K] Ω) (Q : C.CurvePlace₂) (hL : Algebra.trdeg K L < Cardinal.aleph0)
    (hQ : C.IsGenericPointOver (L.map σ₀.toAlgHom) Q) :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ L, σ a = σ₀ a) ∧ C.gp σ P = Q := by
  have hF := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hGv := genericValuesStatement_holds p K k Ω hp hU C hC L
  have hPin : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P.1 := (C.generic_place_iff_forall_mem hF hΩ L P).1 hP
  have hQin : ∀ f ∈ C.FunctionSubfieldOver (L.map σ₀.toAlgHom), f ∈ Q.1 :=
    (C.generic_place_iff_forall_mem hF hΩ _ Q).1 hQ
  have hσ₀ := hC.2.2.2.2.2.2.1 σ₀
  have hmap : ∀ a ∈ L, σ₀ a ∈ L.map σ₀.toAlgHom := fun a ha => ⟨a, ha, rfl⟩
  have hLQ : ∀ f ∈ C.FunctionSubfieldOver L, (C.lift σ₀).σ f ∈ Q.1 := fun f hf =>
    hQin _ (lift_apply_mem_FL C σ₀ hσ₀ hmap hf)
  let M := C.ptF L P
  have hu : ∀ a : M, ∃! f : C.F, f ∈ C.FunctionSubfieldOver L ∧ C.vl P f = a := fun a =>
    ((hGv.2 P).2.1 hP a a.2).1
  let fa : M → C.F := fun a => Classical.choose (hu a).exists
  have hfa : ∀ a : M, fa a ∈ C.FunctionSubfieldOver L ∧ C.vl P (fa a) = a := fun a =>
    Classical.choose_spec (hu a).exists
  let ψ : M → Ω := fun a => C.vl Q ((C.lift σ₀).σ (fa a))
  have key : ∀ (a : M) (f : C.F), f ∈ C.FunctionSubfieldOver L → C.vl P f = a →
      ψ a = C.vl Q ((C.lift σ₀).σ f) := by
    intro a f hf hfv
    have : fa a = f := (hu a).unique (hfa a) ⟨hf, hfv⟩
    simp only [ψ, this]
  have hadd : ∀ a b : M, ψ (a + b) = ψ a + ψ b := by
    intro a b
    have ha := hfa a
    have hb := hfa b
    rw [key (a + b) (fa a + fa b) (add_mem ha.1 hb.1)
      (by rw [C.placeValue_add₂ hF hΩ P (hPin _ ha.1) (hPin _ hb.1), ha.2, hb.2]; try rfl),
      map_add, C.placeValue_add₂ hF hΩ Q (hLQ _ ha.1) (hLQ _ hb.1)]
  have hmul : ∀ a b : M, ψ (a * b) = ψ a * ψ b := by
    intro a b
    have ha := hfa a
    have hb := hfa b
    rw [key (a * b) (fa a * fa b) (mul_mem ha.1 hb.1)
      (by rw [C.placeValue_mul₃ hF hΩ P (hPin _ ha.1) (hPin _ hb.1), ha.2, hb.2]; try rfl),
      map_mul, C.placeValue_mul₃ hF hΩ Q (hLQ _ ha.1) (hLQ _ hb.1)]
  have hc : ∀ x : Ω, x ∈ L → ∀ hx : x ∈ M, ψ ⟨x, hx⟩ = σ₀ x := by
    intro x hxL hx
    rw [key ⟨x, hx⟩ (algebraMap Ω C.F x) (C.const_mem_functionSubfieldOver L hxL) (C.placeValue_algebraMap₂ hF hΩ P x),
      hσ₀.1 x, C.placeValue_algebraMap₂ hF hΩ Q]
  have hLM : ∀ x ∈ L, x ∈ M := fun x hx =>
    IntermediateField.subset_adjoin K _ (Or.inl hx)
  let ψh : M →ₐ[K] Ω :=
    { toFun := ψ
      map_one' := by
        have := hc 1 (one_mem L) (hLM 1 (one_mem L))
        rw [map_one] at this
        exact this
      map_mul' := hmul
      map_zero' := by
        have := hc 0 (zero_mem L) (hLM 0 (zero_mem L))
        rw [map_zero] at this
        exact this
      map_add' := hadd
      commutes' := fun c => by
        have hcL : algebraMap K Ω c ∈ L := L.algebraMap_mem c
        have := hc _ hcL (hLM _ hcL)
        rw [AlgEquiv.commutes] at this
        exact this }
  obtain ⟨σ, hσ⟩ := placeDivisorTenthStatement_holds p K k Ω hp hU M (trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C hC L hL P) ψh
  refine ⟨σ, fun a ha => ?_, ?_⟩
  · have := hσ ⟨a, hLM a ha⟩
    rw [this]
    exact hc a ha _
  · have hsep := (gn_holds₃ p K k Ω hp hU C hC).2.1
    refine (hsep Q (C.gp σ P) fun f hf _ => ?_).symm
    have hfL : f ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl hf)
    have hfQ : f ∈ C.FunctionSubfieldOver (L.map σ₀.toAlgHom) := Subfield.subset_closure (Or.inl hf)
    refine ⟨hQin f hfQ, ?_⟩
    have hσl := hC.2.2.2.2.2.2.1 σ
    have h1 := placeValue_gp_lift C σ hσl P f
    rw [hσl.2 f hf] at h1
    rw [h1]
    have hvM : C.vl P f ∈ M :=
      IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hfL, hPin f hfL, rfl⟩)
    have h2 := hσ ⟨C.vl P f, hvM⟩
    simp only at h2
    rw [h2]
    show C.vl Q f = ψ ⟨C.vl P f, hvM⟩
    rw [key _ f hfL rfl, hσ₀.2 f hf]

end PadicSections.G.ThetaVarieties
