import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.DecompositionWithCusps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Profinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology

noncomputable section

open Topology Filter

namespace PadicSections
namespace G
namespace HR

open B

variable {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))

@[reducible] def towerDiscreteTopology : TopologicalSpace (MarkedLineTower l a) := ⊥

attribute [local instance] towerDiscreteTopology

theorem discreteTopology_markedLineTower : DiscreteTopology (MarkedLineTower l a) := ⟨rfl⟩

attribute [local instance] discreteTopology_markedLineTower

theorem isAlgebraic_markedLineTower : Algebra.IsAlgebraic (RatFunc (HE.Cl K)) (MarkedLineTower l a) :=
  ⟨fun x => IntermediateField.isAlgebraic_iff.2
    (Algebra.IsAlgebraic.isAlgebraic (x : AlgebraicClosure (RatFunc (HE.Cl K))))⟩

theorem isInducing_markedLineGaloisGroup_apply : IsInducing (fun σ : MarkedLineGaloisGroup l a => (fun z => σ z : MarkedLineTower l a → MarkedLineTower l a)) := by
  rw [isInducing_iff_nhds]
  intro σ
  ext U
  rw [Filter.mem_comap, ← map_mul_left_nhds_one σ, Filter.mem_map, PadicSections.V.TowTop_nhds (isAlgebraic_markedLineTower l a)]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨Set.pi (A : Set (MarkedLineTower l a)) fun x => {σ x},
      set_pi_mem_nhds A.finite_toSet fun x _ => (isOpen_discrete _).mem_nhds rfl, ?_⟩
    intro ρ hρ
    have hmem : σ⁻¹ * ρ ∈ {τ : MarkedLineGaloisGroup l a | ∀ x ∈ A, τ x = x} := fun x hx => by
      have h' : ρ x = σ x := hρ x hx
      show σ.symm (ρ x) = x
      rw [h']
      exact σ.symm_apply_apply x
    have := hA hmem
    simpa using this
  · rintro ⟨t, ht, htU⟩
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, T, hT, hIT⟩ := ht
    refine ⟨hI.toFinset, fun τ hτ => htU ?_⟩
    apply hIT
    intro x hx
    have hTa : σ x ∈ T x := mem_of_mem_nhds (hT x)
    have he : (σ * τ) x = σ x := by
      show σ (τ x) = σ x
      rw [hτ x (hI.mem_toFinset.2 hx)]
    show (σ * τ) x ∈ T x
    rw [he]
    exact hTa

theorem apply_algebraMap_ratFunc_markedLineTower (ρ : RingAut (MarkedLineTower l a)) (h1 : FixesLineCoordinate l a ρ)
    (h2 : ∀ c : HE.Cl K, ρ (cM l a c) = cM l a c) (r : RatFunc (HE.Cl K)) :
    ρ (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) r) = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) r := by
  have key : ρ.toRingHom.comp (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (HE.Cl K)))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      rw [← RatFunc.algebraMap_eq_C]
      exact h2 c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      exact h1
  exact DFunLike.congr_fun key r

theorem deckToTowerPairKer_surjective : Function.Surjective (deckToTowerPairKer l a) := by
  rintro ⟨⟨⟨g, ρ⟩, h1, h2⟩, hk⟩
  have hg : g = 1 := MonoidHom.mem_ker.mp hk
  subst hg
  have h2' : ∀ c : HE.Cl K, ρ (cM l a c) = cM l a c := fun c => by
    rw [h2 c]
    rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := ρ) (apply_algebraMap_ratFunc_markedLineTower l a ρ h1 h2'), ?_⟩
  exact Subtype.ext (Subtype.ext (Prod.ext rfl (RingEquiv.ext fun _ => rfl)))

theorem deckToTowerPairKer_bijective : Function.Bijective (deckToTowerPairKer l a) := by
  refine ⟨fun s1 s2 h => ?_, deckToTowerPairKer_surjective l a⟩
  have h' := congrArg (fun z : (towerPairProj l a).ker => (z.1.1.2 : RingAut (MarkedLineTower l a))) h
  exact AlgEquiv.ext fun x => RingEquiv.congr_fun h' x

theorem isInducing_towerPairEmbedding_ker : IsInducing (fun k : (towerPairProj l a).ker => towerPairEmbedding l a k.1) :=
  (IsInducing.induced (towerPairEmbedding l a)).comp IsInducing.subtypeVal

theorem isInducing_galois_to_kernel : IsInducing (deckToTowerPairKer l a) := by
  rw [← (isInducing_towerPairEmbedding_ker l a).of_comp_iff]
  exact isInducing_const_prod.2 (isInducing_markedLineGaloisGroup_apply l a)

theorem continuous_deckToTowerPairKer : Continuous (deckToTowerPairKer l a) := (isInducing_galois_to_kernel l a).continuous

theorem isOpenMap_deckToTowerPairKer : IsOpenMap (deckToTowerPairKer l a) :=
  (isInducing_galois_to_kernel l a).isOpenMap (by rw [(deckToTowerPairKer_surjective l a).range_eq]; exact isOpen_univ)

end HR
end G
end PadicSections
