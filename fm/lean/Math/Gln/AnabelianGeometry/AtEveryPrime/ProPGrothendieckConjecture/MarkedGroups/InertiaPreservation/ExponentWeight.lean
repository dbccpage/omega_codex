import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaPreservation.ExponentWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Main


noncomputable section

namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {r : E →* padicAbsGaloisGroup p}
  (c : Continuous r) (o : IsOpen (r.range : Set (padicAbsGaloisGroup p)))

section
include c o

theorem eventually_exponent_eq_cyclotomic_on_inertia_atEveryPrime (hp : 2 ≤ p) {η : E → ℤ_[p]ˣ} {b : ℂ_[p]} (n : b ≠ 0) (h : ∀ᶠ e in 𝓝 1, zC p (η e) * b = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • b) :
    ∀ᶠ e in 𝓝 1, r e ∈ padicInertiaSubgroup p → η e = padicCyclotomicChar (r e) := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_lifts_of_eventually c o h
  have : ∀ σ ∈ U, ∃ u : ℤ_[p], σ • b = zC p u * b := fun σ m => by
    obtain ⟨e, a, rfl⟩ := hU σ m
    exact ⟨(padicCyclotomicChar (r e))⁻¹.1 * η e, by rw [map_mul, mul_assoc, a, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]⟩
  choose! u hu using this
  obtain ⟨G, a, l, k⟩ := CharacterOnH2FromWeights.inertiaStableLineFixed_holds_atEveryPrime p hp (U.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ => u σ) b (U.isOpen.preimage continuous_subtype_val) n fun σ m => hu σ m
  obtain ⟨t, ot, e⟩ := isOpen_induced_iff.1 a
  filter_upwards [h, (ot.preimage c).mem_nhds (show r 1 ∈ t from map_one r ▸ e.ge G.one_mem)] with g q m z
  have y : (⟨r g, z⟩ : padicInertiaSubgroup p) ∈ G := e.le m
  rw [hu (r g) (l y), show u (r g) = 1 from k _ y, map_one, one_mul] at q
  exact Units.ext (((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Function.Injective (zC p)) (mul_right_cancel₀ n q))

end

end ProPGrothendieck.MarkedSurfaceGroups
