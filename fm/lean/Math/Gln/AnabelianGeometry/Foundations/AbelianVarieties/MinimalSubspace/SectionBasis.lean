import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SectionBasisStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.NonzeroDeterminant
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SectionValues
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.ProductSlices
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.TwistedPullbacks
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaSectionBasis

theorem sectionBasis_of_productSectionSlices (hSn : JacobianBaseChangeAuxiliary) (hSb0 : TensorDifferentialAuxiliaryD) (hLp : ProductSectionSlices.NonzeroSectionNonzeroAtFixedPoint) : ThetaSectionForm.ExistsSpanningSectionFamily := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT N A₀ hN hA
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  set S := T.Sec (k0 K k Ω) N A₀ with hSdef
  obtain ⟨hfin, -⟩ := Classical.choose_spec hT.o13 (k0 K k Ω) N A₀ hk hA hN
  have hSn' := hSn p K k Ω hp hU h T hT (k0 K k Ω) N A₀ hk hN hA
  obtain ⟨b, hbS, hbsp, hbli⟩ := exists_linearIndependent (k0 K k Ω) S
  let Bb := Module.Basis.span hbli
  have hrange : Set.range ((↑) : b → T.M → Ω) = b := Subtype.range_coe
  have hspb : Submodule.span (k0 K k Ω) (Set.range ((↑) : b → T.M → Ω)) = Submodule.span (k0 K k Ω) S := by
    rw [hrange, hbsp]
  have : Module.Finite (k0 K k Ω) (Submodule.span (k0 K k Ω) (Set.range ((↑) : b → T.M → Ω))) := by
    rw [hspb]; exact hfin
  haveI : Finite b := Module.Finite.finite_basis Bb
  letI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ N ^ h := by
    have e1 := Module.finrank_eq_card_basis Bb
    rw [← e1]
    have e2 : Module.finrank (k0 K k Ω) (Submodule.span (k0 K k Ω) (Set.range ((↑) : b → T.M → Ω))) =
        Module.finrank (k0 K k Ω) (Submodule.span (k0 K k Ω) S) := by rw [hspb]
    rw [e2]; exact hSn'
  let d := Fintype.card b
  let e : Fin d ≃ b := (Fintype.equivFin b).symm
  let φ : Fin d → T.M → Ω := fun i => ((e i : b) : T.M → Ω)
  have hφS : ∀ i, φ i ∈ S := fun i => hbS (e i).2
  have hφli : LinearIndependent (k0 K k Ω) φ := hbli.comp e e.injective
  have hrφ : Set.range φ = b := by
    rw [← hrange]
    exact e.surjective.range_comp _
  have hval : ∀ (L : IntermediateField K Ω) (a : T.M), IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L a → ∀ i, φ i a ∈ L := by
    intro L a hL ha i
    have hkL := ((Products₂.c0 p K k Ω hp hU).2.1 L hL).1
    have hAL : T.IsFixedOverSubfield L A₀ := fun σ hσ => hA σ fun c hc => hσ c (hkL hc)
    have hmem : φ i ∈ T.Sec L N A₀ :=
      (Products₂.s0b p K k Ω hp hU h T hT (k0 K k Ω) hk N A₀ (φ i) hN hA (hφS i)).2.1 L hL hkL
    exact PointFieldValueMembership.val_mem hp hU hT L hL N A₀ hN hAL (φ i) hmem a ha
  let ψ : Fin d → {X : T.M // T.IsFixedOverSubfield (k0 K k Ω) X} → k0 K k Ω := fun i v => ⟨φ i v.1, hval _ v.1 hk v.2 i⟩
  have hψli : LinearIndependent (k0 K k Ω) ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hf : (∑ i, c i • φ i) ∈ S := mem_sections_of_mem_span T Products₂.s0d hp hU hT (k0 K k Ω) hk N A₀ hN hA _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hφS i)))
    have hz : ∑ i, c i • φ i = 0 := by
      by_contra hne
      obtain ⟨X, hX, hX0⟩ := hLp p K k Ω hp hU h T hT (k0 K k Ω) N A₀ _ hk hN hA hf hne
      apply hX0
      have h1 := congrArg Subtype.val (congrFun hc ⟨X, hX⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      push_cast at h1
      simpa [Finset.sum_apply, Pi.smul_apply, IntermediateField.smul_def, ψ] using h1
    exact (Fintype.linearIndependent_iff.1 hφli) c hz
  obtain ⟨α', hdet'⟩ := NonvanishingDeterminant.exists_det_ne_zero ψ hψli
  refine ⟨d, φ, fun j => (α' j).1, hcard, fun j => (α' j).2, ?_, fun i j => hval _ _ hk (α' j).2 i,
    hval, ?_⟩
  · have hmap : (Matrix.of fun i j => φ i ((α' j).1)) =
        (Matrix.of fun i j => ψ i (α' j)).map (algebraMap (k0 K k Ω) Ω) := by
      ext i j; rfl
    rw [hmap]
    intro h0
    apply hdet'
    have e0 := RingHom.map_det (algebraMap (k0 K k Ω) Ω) (Matrix.of fun i j => ψ i (α' j))
    rw [RingHom.mapMatrix_apply, h0] at e0
    exact (map_eq_zero_iff _ (algebraMap (k0 K k Ω) Ω).injective).1 e0
  · intro L' hL' g hg
    have hkL' := ((Products₂.c0 p K k Ω hp hU).2.1 L' hL').1
    have hsub : S ⊆ (Submodule.span Ω (Set.range φ) : Set (T.M → Ω)) := by
      intro s hs
      have h1 : s ∈ Submodule.span (k0 K k Ω) (Set.range φ) := by
        rw [hrφ, hbsp]; exact Submodule.subset_span hs
      exact Submodule.span_le_restrictScalars (k0 K k Ω) Ω (Set.range φ) h1
    have hg' := hSb0 p K k Ω hp hU h T hT L' N A₀ hL' hkL' hN hA hg
    exact (Submodule.span_le (p := (Submodule.span Ω (Set.range φ)).restrictScalars L')).2 hsub hg'

end ThetaSectionBasis

end PadicSections.G.Mv
