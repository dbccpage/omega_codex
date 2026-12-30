import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.GaloisStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuesInBaseField
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.FixingSubgroupIndex

noncomputable section

open Classical

namespace PadicSections.G.FiniteIndexStabiliser

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.DegreeBoundStatements PadicSections.G.GaloisStatements

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem finiteDimensional_fieldOfDefinition_of_galoisFixed {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (X : T.M) (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : FiniteDimensional K (T.fl X) := by
  have hle := PadicSections.G.ValuesInBaseField.fl_le_k0_of_Fx hp hU T hT X hX
  have hint : ∀ a ∈ T.fl X, IsIntegral K a := by
    intro a ha
    obtain ⟨y, rfl⟩ := hle ha
    have : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
    exact (Algebra.IsIntegral.isIntegral (R := K) y).map (IsScalarTower.toAlgHom K k Ω)
  obtain ⟨t, ht⟩ := hT.o5a X
  rw [← ht]
  exact IntermediateField.finiteDimensional_adjoin (fun a ha => hint a (ht ▸ IntermediateField.subset_adjoin K _ ha))

theorem finiteIndexMovesByLattice_holds : FiniteIndexMovesByLattice := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT e C hC N b hb
  obtain ⟨n, -, hCn⟩ := hC
  let X : (↥C ⊕ Fin N) → T.M := Sum.elim (fun c => c.1) b
  have hXf : ∀ i, T.IsFixedOverSubfield (k0 K k Ω) (X i) := by
    rintro (c | j)
    · exact (hCn c.1 c.2).2
    · exact (hb.1 j).2
  let V : Subgroup (Ω ≃ₐ[K] Ω) := ⨅ i, (T.fl (X i)).fixingSubgroup
  have hmem : ∀ σ ∈ V, ∀ i, σ • X i - X i ∈ T.Λ := by
    intro σ hσ i
    have hσi : σ ∈ (T.fl (X i)).fixingSubgroup := Subgroup.mem_iInf.1 hσ i
    exact hT.o5e (X i) σ (fun a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσi a ha)
  refine ⟨V, ?_, fun σ hσ => ⟨fun c hc => hmem σ hσ (Sum.inl ⟨c, hc⟩), fun j => hmem σ hσ (Sum.inr j)⟩⟩
  apply Subgroup.index_iInf_ne_zero
  intro i
  have := finiteDimensional_fieldOfDefinition_of_galoisFixed hp hU T hT (X i) (hXf i)
  exact PadicSections.G.SUnitExceptionalSet.fix_index_ne_zero _

end PadicSections.G.FiniteIndexStabiliser
