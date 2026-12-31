import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.ExtensionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Main

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ IsMarkedExtension₂ chi)
noncomputable section
variable (l : ℕ) [Fact l.Prime]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ ℚ) (ι : Kb ℚ →+* Qb l)

def localRestrictionProj : Gam pr l ι →* (⊤ : Subgroup (padicAbsGaloisGroup l)) := (prG pr l ι).codRestrict ⊤ fun _ => Subgroup.mem_top _

def localRestrictionKerEquiv : pr.ker ≃* (localRestrictionProj l pr ι).ker where
  toFun f := ⟨AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover.th pr ι f, Subtype.ext rfl⟩
  invFun g := ⟨((g : Gam pr l ι) : E × padicAbsGaloisGroup l).1, AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover.gm_ker g.1 (congrArg Subtype.val g.2)⟩
  left_inv _ := rfl
  right_inv g := Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val g.2).symm))
  map_mul' a b := Subtype.ext (map_mul _ a b)

theorem continuous_localRestrictionKerEquiv : Continuous (localRestrictionKerEquiv l pr ι) :=
  ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem k_symm : Continuous (localRestrictionKerEquiv l pr ι).symm :=
  (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem exists_continuous_section_localRestriction [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (hl : l ≠ 2) {α β : Fin 0 → pr.ker}
    {x : Fin 3 → pr.ker} (hP : ProP l pr.ker) (hS : MarkSys l α β x) (hM : IsMarkedExtension₂ l (chi l ℚ) pr x) :
    ∃ s : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* E, Continuous s ∧
      ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), (s σ, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι := by
  have : CompactSpace (Gam pr l ι) := isCompact_iff_compactSpace.1 (isClosed_localRestrictionGroup l hM.1 ι).isCompact
  have hq : Continuous (localRestrictionProj l pr ι) := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective (localRestrictionProj l pr ι) := fun σ => by
    obtain ⟨e, he⟩ := exists_mem_localRestrictionGroup l hM.2.1 ι σ
    exact ⟨⟨_, he⟩, rfl⟩
  obtain ⟨s, h1, h2, -⟩ := AbsoluteGrothendieck.CrossedProductTowers.markedExtensionSplits_of_ne_two l hl ⊤ (Gam pr l ι) (localRestrictionProj l pr ι) 3 _ _ _ hq hs
    (AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.proP_of_continuous_mulEquiv _ (continuous_localRestrictionKerEquiv l pr ι) hP)
    (AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.tw_mark _ (continuous_localRestrictionKerEquiv l pr ι) (k_symm l pr ι) hS) (fun c => by
      obtain ⟨u, hu, hu1, h⟩ := conj_marking_eq_padicCyclotomicChar_pow l hM ι c
      refine ⟨(localRestrictionKerEquiv l pr ι).toMonoidHom.comp u, (continuous_localRestrictionKerEquiv l pr ι).comp hu, congrArg (localRestrictionKerEquiv l pr ι) hu1,
        fun γ => ?_⟩
      obtain ⟨t, ht⟩ := h γ.1.1 γ.1.2 γ.2
      refine ⟨localRestrictionKerEquiv l pr ι t, Subtype.ext (Prod.ext (congrArg Subtype.val ht) ?_)⟩
      show γ.1.2 * 1 * γ.1.2⁻¹ = 1 * 1 * 1⁻¹
      group) isClosed_univ 0
  refine ⟨(MonoidHom.fst E _).comp ((Gam pr l ι).subtype.comp s),
    continuous_fst.comp (continuous_subtype_val.comp h1), fun σ => ?_⟩
  have h3 : (s σ).1.2 = σ := congrArg Subtype.val (h2 σ)
  rw [← h3]
  exact (s σ).2

end
end AbsoluteGrothendieck.ThricePuncturedLine
