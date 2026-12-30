import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.LocalTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.CharacterFromWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.FreeCoverLift.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.MagnusBasis.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
theorem chi_cut (hO : openSubgroupsFiniteConstants p) (H1 : Subgroup (padicInertiaSubgroup p)) (h : IsOpen (H1 : Set (padicInertiaSubgroup p))) :
    ∃ c : Finset (Qb p), ∀ σ : padicInertiaSubgroup p, (∀ x ∈ c, (σ : padicAbsGaloisGroup p) x = x) → σ ∈ H1 := by
  obtain ⟨W, hW, e⟩ := isOpen_induced_iff.1 h
  have h1 : W ∈ nhds (1 : padicAbsGaloisGroup p) := hW.mem_nhds (show (1 : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' W from e ▸ H1.one_mem)
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h1
  obtain ⟨c, hc⟩ := hO.2 E.fixingSubgroup E.fixingSubgroup_isOpen
  exact ⟨c, fun σ hσ => show σ ∈ (H1 : Set (padicInertiaSubgroup p)) from e ▸ hs (hc σ hσ)⟩
theorem chi_of (hO : openSubgroupsFiniteConstants p) (hI : liftsDifferByInner p (Qb p) Q a b) (hS : SurfaceTowerSectionProperty p Q a b) : CyclotomicActionOnSurfaceTower p Q a b := by
  classical
  intro h T hT hM
  obtain ⟨B0, -, hB⟩ := hI T
  obtain ⟨G1, H0, ρ1, ρ, r, -, ha, hs, h1, h2, -⟩ := hS h T B0 ⊤ hT isOpen_univ
  have key : ∀ w : ℤ, CharacterOnH2FromWeights.H2O p ρ a b w → ∃ B, ∀ σ ∈ padicInertiaSubgroup p, ∀ τ κ, T.LiesOverWithActionFixing σ τ κ B → ActsOnSecondHomologyBy p a b κ (padicCyclotomicChar σ ^ w : ℤ_[p]ˣ) := by
    rintro w ⟨H1, o1, hle, hw⟩
    obtain ⟨c, hc⟩ := chi_cut p hO H1 o1
    refine ⟨B0 ∪ c.image (algebraMap _ _), fun σ hσ τ κ ho => ?_⟩
    have hm : (⟨σ, hσ⟩ : padicInertiaSubgroup p) ∈ H1 := hc _ fun x hx => (algebraMap (Qb p) T.KK).injective
      ((ho.1 x).symm.trans (ho.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
    let s : G1 := ⟨σ, (ha.2.2.1 _).1 (hle hm)⟩
    have e := hw ⟨_, hle hm⟩ hm
    rw [← ha.2.2.2 ⟨_, hle hm⟩ s rfl] at e
    exact ((hB σ _ _ _ _ (hs.1 s) (liesOver_of_subset ho Finset.subset_union_left)).2 _).1 e
  rcases CharacterOnH2FromWeights.SecondHomologyWeight.h2ActionTrivialOrChi_of_stableLine_of_secondStep p (CharacterOnH2FromWeights.Adm.adm_main p) (CharacterOnH2FromWeights.WeightOneNotAlone.tw_main p (CharacterOnH2FromWeights.FreeCoverLift.action_lifts_to_free_cover p) (CharacterOnH2FromWeights.MagnusBasis.nr_main p))
    H0 Q ρ g a b h1 h.2.2 h2 with ⟨h0, -⟩ | ⟨h0, -⟩
  · obtain ⟨B, hB⟩ := key 0 h0
    obtain ⟨σ, σ0, τ, κ, hσ, e, ho, hn⟩ := hM B
    obtain rfl : σ0 = σ := funext e
    exact (hn (by simpa using hB σ hσ τ κ ho)).elim
  · obtain ⟨B, hB⟩ := key 1 h0
    exact ⟨B, by simpa using hB⟩
end ProPGrothendieck
