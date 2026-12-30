import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.CharacterFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def FixingSubgroupIndexEqDegree : Prop :=
  ∀ (K : Type) [Field K] (E : IntermediateField K (HE.Cl K)), FiniteDimensional K E →
    Algebra.IsSeparable K E → E.fixingSubgroup.index = Module.finrank K E

def ConstantFieldCardOfExtension : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ E : IntermediateField K (HE.Cl K), FiniteDimensional K E →
  ∀ (ka' : Subfield E) [Finite ka'], B.IsFunField ka' E →
    ∃ r : ℕ, Nat.card ka' = Nat.card ka ^ r ∧ r ∣ Module.finrank K E

theorem fixedFieldIsFunctionField₂_of (hIdx : FixingSubgroupIndexEqDegree) (hCst : ConstantFieldCardOfExtension) : FixedFieldIsFunctionField₂ := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK N _ hNo _ hlN C
  have hHo : IsOpen ((preimageSubgroupGalois N C : Subgroup (HE.GK K)) : Set (HE.GK K)) :=
    Subgroup.isOpen_mono (fun g hg => by
      show QuotientGroup.mk' N g ∈ C
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]; exact C.one_mem) hNo
  obtain ⟨hfd, hsep, hfix, ka', hfin, hK'⟩ := OpenSubgroupFixedField₄.fixedField_open_subgroup_isFunctionField p ka K hK (preimageSubgroupGalois N C) hHo
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) p :=
    charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).injective p
  have : CharP ka' p := ((algebraMap ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).charP_iff_charP p).mpr inferInstance
  have hdeg : Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index := by
    rw [← hIdx K _ hfd hsep, hfix]
    exact Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective N)
  obtain ⟨r, hr, hrd⟩ := hCst p hp ka K hK _ hfd ka' hK'
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hlN
  have hdvd : r ∣ l ^ k := by
    rw [← hk]; exact hrd.trans (hdeg ▸ Subgroup.index_dvd_card C)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).mp hdvd
  exact ⟨ka', hfin, inferInstance, i, hK', hi ▸ hr, hdeg⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
