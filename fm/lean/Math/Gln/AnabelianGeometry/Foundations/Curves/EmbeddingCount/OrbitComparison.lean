import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.ExtensionToAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.OrbitComparisonCore
import Gln.AnabelianGeometry.Foundations.Curves.PointPairField.Evaluation
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.GenericPointInfiniteOrbit

noncomputable section

open Classical

namespace PadicSections.G.OrbitComparison

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.Statements₇

theorem coX_of : CoX := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e
    j' e' hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E _ _ a b ι hE w W
  have hjP : ∀ f, C.vl P (j f) ∈ C.ptF (k0 K k Ω) P := fun f =>
    IntermediateField.subset_adjoin K _ (Or.inr ⟨j f, by rw [hL.2.2.1]; exact ⟨f, rfl⟩,
      (hE.2.2.1 f).1, rfl⟩)
  refine PadicSections.G.OrbitComparisonCore.core hp hU C' hMd'.1 j' Q
    ((IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : IntermediateField k Ω) : Set Ω)
    (fun c => IntermediateField.algebraMap_mem _ c)
    (fun c hc => IntermediateField.subset_adjoin k _ (PadicSections.G.GenericPointInfiniteOrbit.le_pointField₆ C _ P hc))
    (fun f => by rw [hL'.2.2.1]; exact ⟨f, rfl⟩)
    (fun x hx => by
      have hx' : x ∈ C'.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hx)
      rw [hL'.2.2.1] at hx'
      exact hx')
    (fun f => PadicSections.G.EvaluationAtPoint.mem_of_not_pt C' j' e' hL' Q hQ f)
    a b ι
    (fun f => by
      rw [(hE.2.2.1 f).2]
      exact IntermediateField.subset_adjoin k _ (hjP f))
    (fun f => (hE.2.2.2.1 f).2) hE.2.2.2.2 ?_
    (fun τ => PadicSections.G.ExtensionToAutomorphism.ext_of hp hU hE.1.1 ι τ) w W
  intro σ hσa hσk
  have hpt : ∀ x ∈ C.ptF (k0 K k Ω) P, (σ : Ω →+* Ω) x = (RingHom.id Ω) x := by
    refine PadicSections.G.TranscendenceDegreeRange.eqOn_adjoin (F := K) _ _ (fun c => by simp) _ ?_
    rintro y (hy | ⟨f', hf', hfP, rfl⟩)
    · obtain ⟨c, rfl⟩ := (AlgHom.mem_fieldRange).1 hy
      simpa using hσk c
    · rw [hL.2.2.1] at hf'
      obtain ⟨g, rfl⟩ := hf'
      simp only [RingHom.coe_coe, RingHom.id_apply]
      rw [← (hE.2.2.1 g).2]
      exact hσa g
  intro c hc
  have := PadicSections.G.TranscendenceDegreeRange.eqOn_adjoin (F := k) (σ : Ω →+* Ω) (RingHom.id Ω)
    (fun c => by simp only [RingHom.coe_coe, RingHom.id_apply]; exact hσk c) _
    (fun x hx => hpt x hx) c hc
  simpa using this

end PadicSections.G.OrbitComparison
