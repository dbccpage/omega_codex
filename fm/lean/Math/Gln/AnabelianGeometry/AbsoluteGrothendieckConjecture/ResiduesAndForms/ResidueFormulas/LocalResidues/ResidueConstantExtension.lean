import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionUniqueness

noncomputable section

open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

section CE

variable {k k' : Type} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k]
  {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  {F' : Type} [Field F'] [Algebra k' F'] [Algebra (RatFunc k') F']
  [FiniteDimensional (RatFunc k') F'] [IsScalarTower k' (RatFunc k') F']

theorem place_eq_of_over_of_over {ι : F →+* F'} {V' : Place k' F'} {V W : Place k F}
    (hV : Over ι V' V) (hW : Over ι V' W) : V = W :=
  Subtype.ext (hV.symm.trans hW)

theorem placeResidue_constExt_eq_dite {ι : F →+* F'} (hι : IsConstExt k k' ι) (V' : Place k' F') (f : F) :
    placeResidue V' (ι f) =
      if h : ∃ V : Place k F, Over ι V' V then algebraMap k k' (placeResidue (Classical.choose h) f)
      else 0 := by
  split_ifs with h
  · exact placeResidue_constExt_of_over hι (Classical.choose_spec h) f
  · exact placeResidue_constExt_eq_zero_of_not_over hι (fun V hV => h ⟨V, hV⟩) f

theorem sum_placeResidue_constExt_eq_finsum {ι : F →+* F'} (hι : IsConstExt k k' ι) (P : Place k F → Prop)
    (S : Finset (Place k' F'))
    (h1 : ∀ V' ∈ S, ∀ V, Over ι V' V → P V)
    (h2 : ∀ V, P V → ∀ V', Over ι V' V → V' ∈ S) (f : F) :
    ∑ V' ∈ S, placeResidue V' (ι f) =
      algebraMap k k' (∑ᶠ V : {V : Place k F // P V}, placeResidue V.1 f) := by
  let up : {V : Place k F // P V} → Place k' F' := fun V =>
    Classical.choose (existsUnique_over_thm hι V.1).exists
  have hup : ∀ V, Over ι (up V) V.1 := fun V =>
    Classical.choose_spec (existsUnique_over_thm hι V.1).exists
  have hupS : ∀ V, up V ∈ S := fun V => h2 V.1 V.2 _ (hup V)
  have hinj : Function.Injective up := by
    intro V W hVW
    apply Subtype.ext
    have hW := hup W
    rw [← hVW] at hW
    exact place_eq_of_over_of_over (hup V) hW
  have : Finite {V : Place k F // P V} := Finite.of_injective (fun V => (⟨up V, hupS V⟩ : S)) (by
    intro V W h
    exact hinj (congrArg Subtype.val h))
  have : Fintype {V : Place k F // P V} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, map_sum]
  rw [Finset.sum_congr rfl (fun V' _ => placeResidue_constExt_eq_dite hι V' f)]
  rw [← Finset.sum_subset (Finset.filter_subset (fun V' => ∃ V : Place k F, Over ι V' V) S)
    (fun V' _ hn => by rw [dif_neg (fun h => hn (Finset.mem_filter.2 ⟨‹_›, h⟩))])]
  symm
  refine Finset.sum_bij (fun V _ => up V) ?_ ?_ ?_ ?_
  · intro V _
    exact Finset.mem_filter.2 ⟨hupS V, ⟨V.1, hup V⟩⟩
  · intro V _ W _ h
    exact hinj h
  · intro V' hV'
    obtain ⟨hS, ⟨V, hV⟩⟩ := Finset.mem_filter.1 hV'
    refine ⟨⟨V, h1 V' hS V hV⟩, Finset.mem_univ _, ?_⟩
    exact (existsUnique_over_thm hι V).unique (hup _) hV
  · intro V _
    have hex : ∃ W : Place k F, Over ι (up V) W := ⟨V.1, hup V⟩
    rw [dif_pos hex]
    rw [place_eq_of_over_of_over (Classical.choose_spec hex) (hup V)]

end CE

theorem residueSumConstantExtension_holds : residueSumConstantExtension := by
  intro k k' _ _ _ _ _ _ F _ _ _ _ _ F' _ _ _ _ _ ι hι P S h1 h2 f
  exact sum_placeResidue_constExt_eq_finsum hι P S h1 h2 f

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
