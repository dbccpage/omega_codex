import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField IntermediateField

private theorem continuous_subtype_comp_fixingSubgroupEquiv_symm {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] :
    Continuous (L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  have : FiniteDimensional K (extendScalars (le_sup_left : L ≤ L ⊔ E)) := inferInstanceAs (FiniteDimensional K ↥(L ⊔ E))
  refine ⟨extendScalars (le_sup_left : L ≤ L ⊔ E), Module.Finite.of_restrictScalars_finite K _ _, fun g hg => hs ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x ((le_sup_right : E ≤ L ⊔ E) hx)

theorem places_lemma_one_of_lemmas : TotallyComplexGaloisLemma → LocalGaloisLemmaAtPrime → CyclotomicArithmeticCondition := by
  intro hNZ hCI p _ K Ω _ _ _ _ _
  refine ⟨cyclotomicCharacter.continuous p K Ω, fun w => hCI p K Ω w.1 w.2.1 w.2.2, fun U ψ hψ h => ?_⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  obtain ⟨E, hE, hU⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 U.mem_nhds_one
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Ω)
  have : FiniteDimensional K K⟮i⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  let L : IntermediateField K Ω := E ⊔ K⟮i⟯
  have hiL : i ∈ L := (le_sup_right : K⟮i⟯ ≤ L) (mem_adjoin_simple_self K i)
  have : NumberField L := NumberField.of_module_finite K L
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsTotallyComplex L := ⟨fun v => by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hv
    have h1 : (-1 : L) = ⟨i, hiL⟩ * ⟨i, hiL⟩ := Subtype.ext hi
    have h2 := congrArg (InfinitePlace.embedding_of_isReal hv) h1
    rw [map_neg, map_one, map_mul] at h2
    nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv ⟨i, hiL⟩)]⟩
  have hle : L.fixingSubgroup ≤ U.toSubgroup := fun g hg => hU (fixingSubgroup_le (le_sup_left : E ≤ L) hg)
  let r : (Ω ≃ₐ[L] Ω) →* U := (L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom).codRestrict U
    fun g => hle (L.fixingSubgroupEquiv.symm g).2
  have hr : Continuous r := (continuous_subtype_comp_fixingSubgroupEquiv_symm L).subtype_mk _
  have h0 := hNZ p L Ω (ψ.comp r) (hψ.comp hr) fun w h1 h2 g hg => h ⟨w, h1, h2⟩ (r g) fun x => hg x
  ext g
  have hi : L.fixingSubgroup.index ≠ 0 := by
    rw [← finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨n, hn, -, hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi g.1
  have h1 : ψ (g ^ n) = 1 := by
    have := DFunLike.congr_fun h0 (L.fixingSubgroupEquiv ⟨_, hg⟩)
    refine Eq.trans (congrArg ψ (Subtype.ext ?_)) this
    ext x
    rfl
  rw [map_pow] at h1
  have h2 : n • toAdd (ψ g) = 0 := congrArg toAdd h1
  simpa [hn.ne'] using h2
end ProPGrothendieck.MeasureValuedCocycles
