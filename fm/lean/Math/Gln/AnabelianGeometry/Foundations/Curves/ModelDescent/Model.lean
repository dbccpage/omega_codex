import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LiftFixesFunctions
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RationalPointSpanModel

def SpanAtRationalPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∀ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsRationalPointOver ⊥ v → ∀ N : ℕ,
    B.LSp ((Cv.dn K C F₁ v).nInf N) =
      Submodule.span Ω ((B.LSp ((Cv.dn K C F₁ v).nInf N) : Set (Cv.dn K C F₁ v).F) ∩ (Cv.dn K C F₁ v).F₀)

theorem algEquiv_fixes_algebraMap {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (hK : IsSepClosed K)
    (σ : Ω ≃ₐ[K] Ω) (c : k) : σ (algebraMap k Ω c) = algebraMap k Ω c := by
  have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have := Subsingleton.elim ((σ : Ω →ₐ[K] Ω).comp (IsScalarTower.toAlgHom K k Ω))
    (IsScalarTower.toAlgHom K k Ω)
  exact congrArg (fun f => f c) this

theorem curveModelAtRationalPoint_of (hSp : SpanAtRationalPoint) : CurveDescentToBase.CurveModelAtRationalPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF v hv
  have hsub : ∀ f ∈ F₁, f ∈ C.FunctionSubfieldOver (k0 k k Ω) := fun f hf => by
    rw [← hF.2.1]; exact Subfield.subset_closure (Or.inr hf)
  have hdeg1 : B.HDiv.deg (C.pnt v) = 1 := PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU' hC v
  refine ⟨hC.1, hC.2.1, hC.2.2.1, ?_, ?_, ?_, ?_, hv, ?_, ?_, hSp p K k Ω hp hU hU' hK C hC F₁ hF v hv⟩
  · intro c
    have h1 : algebraMap k C.F (algebraMap K k c) ∈ F₁ := hF.1 ⟨algebraMap K k c, ⟨c, rfl⟩, rfl⟩
    have h2 : algebraMap k C.F (algebraMap K k c) = algebraMap Ω C.F (algebraMap K Ω c) := by
      rw [IsScalarTower.algebraMap_apply k Ω C.F, ← IsScalarTower.algebraMap_apply K k Ω]
    rw [h2] at h1
    exact h1
  · show Subfield.closure ((F₁ : Set C.F) ∪ algebraMap Ω C.F '' ((⊤ : IntermediateField K Ω) : Set Ω)) = ⊤
    rw [IntermediateField.coe_top, ConstantFieldComparison.cl_eq C F₁ hF.2.1 _ (Set.subset_univ _)]
    have := hC.2.2.2.2.1
    rw [← this]
    show _ = Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' ((⊤ : IntermediateField k Ω) : Set Ω))
    rw [IntermediateField.coe_top]
  · intro n x hx hli
    refine hF.2.2.1 n x hx fun c hc hsum i => ?_
    choose d hd using hc
    have h0 : ∑ i, d i • x i = 0 := by
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
      rw [← hd j]
      have key : ∀ (a : K) (y : C.F), (algebraMap K k a) • y = algebraMap Ω C.F (algebraMap K Ω a) * y :=
        fun a y => by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k Ω C.F, ← IsScalarTower.algebraMap_apply K k Ω]
      exact (key (d j) (x j)).symm
    have := Fintype.linearIndependent_iff.1 hli d h0 i
    rw [← hd i, this, map_zero]
  · intro σ
    have h := algEquiv_fixes_algebraMap hU hK σ
    have e : (Cv.dn K C F₁ v).lift σ = C.lift { σ.toRingEquiv with commutes' := h } := by
      show (if h : ∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω c then
        C.lift { σ.toRingEquiv with commutes' := h } else _) = _
      rw [dif_pos h]
    rw [e]
    refine ⟨fun a => (hC.2.2.2.2.2.2.1 _).1 a, fun f hf => ?_⟩
    exact PadicSections.G.ConstantModelTransport.lift_fix C hC _ f (hsub f hf)
  · intro V hV
    have hs : V ∈ (C.pnt v).support := Finsupp.support_smul hV
    have : V = v := by
      have h2 := Finsupp.support_single_subset hs
      exact Finset.mem_singleton.1 h2
    rw [this]; exact hv
  · show B.HDiv.deg (((C.g : ℤ) - 1) • C.pnt v) = (C.g : ℤ) - 1
    have hs : ((C.g : ℤ) - 1) • C.pnt v = Finsupp.single v ((C.g : ℤ) - 1) := by
      simp [Cv.pnt, Finsupp.smul_single]
    rw [hs]
    rw [Cv.pnt, B.HDiv.deg, Finsupp.sum_single_index (by simp)] at hdeg1
    rw [B.HDiv.deg, Finsupp.sum_single_index (by simp)]
    simp at hdeg1
    rw [hdeg1]; simp

end RationalPointSpanModel

end PadicSections.G.Mv
