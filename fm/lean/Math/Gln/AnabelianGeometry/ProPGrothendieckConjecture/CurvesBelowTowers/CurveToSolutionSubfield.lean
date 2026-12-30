import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck
open IntermediateField
theorem exists_algHom_factor_of_mem_range {k A B Ω : Type} [Field k] [Field A] [Field B] [Field Ω] [Algebra k A] [Algebra k B] [Algebra k Ω]
    (e1 : A →ₐ[k] Ω) (e : B →ₐ[k] Ω) (h : ∀ z, e1 z ∈ Set.range e) : ∃ θ : A →ₐ[k] B, ∀ z, e (θ z) = e1 z := by
  refine ⟨(AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp (e1.codRestrict e.range h), fun z => ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField e).apply_symm_apply (e1.codRestrict e.range h z))
theorem curve_gives_solutionSubfield_of_genusOverAlgebraicClosure (hPRP : CurvesBelowTowersStatements.CompleteQuotientIsProP) (hREP : CurvesBelowTowersStatements.QuotientHasTower) (hGK : GenusOverAlgebraicClosure) : CurvesBelowTowersStatements.B3A := by
  intro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hL hS hQ _ _ hι T e hR M ⟨hML, hM, i, hik, hi⟩
  have hC : Cv M ∅ := Cv_of_le_of_trdeg_eq_one hL hML hM
  have := hL.2.2.2.1
  have := hC.2.2.2.1
  have hQ' : IsStableUnramifiedProPQuotient M ∅ p i := by
    refine ⟨continuous_geometricGroup_hom_of_compatible hL.1 h i hQ.1 hi, fun q => ?_, hik.ge, hik ▸ (hPRP p K Ω M ∅ hC).1⟩
    obtain ⟨s, rfl⟩ := hQ.2.1 q
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    exact ⟨t, hi s t ht⟩
  obtain ⟨⟨T1, e1, hR1⟩, hT⟩ := hREP p K Ω M ∅ hC Q i hQ'
  have hF : T1.IsFreeOnPlacesWithGenus g := (hGK p K Ω Q M ∅ g a b i hp hC hS hQ' hι T1 e1 hR1).2 hik
  obtain ⟨θ, hθ⟩ := exists_algHom_factor_of_mem_range e1 e fun z => (hR.1 _).2 fun s hs => by
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    rw [← ht]
    exact (hR1.1 _).1 ⟨z, rfl⟩ t ((hi s t ht).trans hs)
  have hm : T1.Mor T θ := by
    intro d z
    obtain ⟨s, rfl⟩ := hQ.2.1 d
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    apply e.injective
    show e _ = e _
    rw [hθ, hR.2, hθ, ← hi s t ht, hR1.2, ht]
  obtain ⟨_, _, -⟩ := (hPRP p K Ω L C hL).2 Q h hQ
  refine ⟨θ.fieldRange, ⟨T1, θ, hF, hm, rfl⟩, ?_⟩
  rw [← (hT T1 e1 hR1).1]
  have key : ∀ z, θ z ∈ fx _ T.af ⊤ ↔ z ∈ fx _ T1.af ⊤ := fun z => by
    rw [tower_mem_fixedField_top_iff, tower_mem_fixedField_top_iff]
    refine forall_congr' fun d => ?_
    rw [← hm d z]
    exact θ.injective.eq_iff
  ext x
  constructor
  · rintro ⟨y, ⟨⟨z, rfl⟩, hy⟩, rfl⟩
    exact ⟨z, (key z).1 hy, (hθ z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨θ z, ⟨⟨z, rfl⟩, (key z).2 hz⟩, hθ z⟩
end ProPGrothendieck
