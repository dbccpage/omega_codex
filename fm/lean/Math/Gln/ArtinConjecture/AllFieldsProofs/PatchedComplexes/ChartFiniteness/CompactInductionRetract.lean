import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.CompactInductionRetract.InclusionAverage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem compactInduction_retract {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)} {J J' : Subgroup (GA K M)}
    (hJ : IsCompactOpenSubgroupAt T J) (hJ' : IsCompactOpenSubgroupAt T J') (sub : J' ≤ J) (A : Type) [CommRing A] (u : IsUnit ((J'.relIndex J : ℕ) : A)) :
    ∃ (ι : ∀ W : Rep.{0} A J, (compactInductionFunctor A T J).obj W ⟶ (compactInductionFunctor A T J').obj ((Rep.resFunctor (Subgroup.inclusion sub)).obj W))
      (ρ : ∀ W : Rep.{0} A J, (compactInductionFunctor A T J').obj ((Rep.resFunctor (Subgroup.inclusion sub)).obj W) ⟶ (compactInductionFunctor A T J).obj W),
      (∀ W, ι W ≫ ρ W = 𝟙 _) ∧
      (∀ (W W' : Rep.{0} A J) (κ : W ⟶ W'), (compactInductionFunctor A T J).map κ ≫ ι W' = ι W ≫ (compactInductionFunctor A T J').map ((Rep.resFunctor (Subgroup.inclusion sub)).map κ)) ∧
      (∀ (W W' : Rep.{0} A J) (κ : W ⟶ W'), (compactInductionFunctor A T J').map ((Rep.resFunctor (Subgroup.inclusion sub)).map κ) ≫ ρ W' = ρ W ≫ (compactInductionFunctor A T J).map κ) := by
  obtain ⟨c, hc⟩ := u.exists_left_inv
  have := ArtinAllFieldsProofs.CompactInductionRetract.finite_quot hJ hJ'
  have : Fintype (J ⧸ J'.subgroupOf J) := Fintype.ofFinite _
  exact ⟨fun W => ArtinAllFieldsProofs.CompactInductionRetract.inc hJ sub W, fun W => ArtinAllFieldsProofs.CompactInductionRetract.avg hJ sub c W,
    fun W => ArtinAllFieldsProofs.CompactInductionRetract.inc_avg hJ sub c hc W, fun W W' κ => ArtinAllFieldsProofs.CompactInductionRetract.inc_nat hJ sub W W' κ,
    fun W W' κ => ArtinAllFieldsProofs.CompactInductionRetract.avg_nat hJ sub c W W' κ⟩

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
