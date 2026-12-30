import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.RowsAsCrossedHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem re_cpt (h : ℕ) : CompactSpace (padicIntMvPowerSeries p h) :=
  inferInstanceAs (CompactSpace ((Fin h →₀ ℕ) → ℤ_[p]))

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ}

theorem crossedHom_groupRing_map_one {φ : W → padicIntMvPowerSeries p h} (hφ : ProPSurfaceGroupDuality.IsCoc ψ φ) : φ 1 = 0 := by
  have e := hφ.2 1 1
  simp only [mul_one, map_one, Units.val_one, one_mul] at e
  linear_combination -e

theorem isCoc_inv_eq_neg_inv_mul {φ : W → padicIntMvPowerSeries p h} (hφ : ProPSurfaceGroupDuality.IsCoc ψ φ) (y : W) :
    φ y⁻¹ = -(((ψ y)⁻¹ : (padicIntMvPowerSeries p h)ˣ) : padicIntMvPowerSeries p h) * φ y := by
  have e := hφ.2 y y⁻¹
  rw [mul_inv_cancel, crossedHom_groupRing_map_one hφ] at e
  have u : (((ψ y)⁻¹ : (padicIntMvPowerSeries p h)ˣ) : padicIntMvPowerSeries p h) * (ψ y : padicIntMvPowerSeries p h) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  linear_combination (-(((ψ y)⁻¹ : (padicIntMvPowerSeries p h)ˣ) : padicIntMvPowerSeries p h)) * e - φ y⁻¹ * u

def re_S (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ψ : W →* (padicIntMvPowerSeries p h)ˣ) : Subgroup W where
  carrier := {y | ∃ k, IsChainOf₂ p s ψ y k}
  one_mem' := ⟨0, fun φ hφ => by simp [crossedHom_groupRing_map_one hφ]⟩
  mul_mem' := by
    rintro y z ⟨k, hk⟩ ⟨k', hk'⟩
    refine ⟨fun r => k r + (ψ y : padicIntMvPowerSeries p h) * k' r, fun φ hφ => ?_⟩
    rw [hφ.2, hk φ hφ, hk' φ hφ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  inv_mem' := by
    rintro y ⟨k, hk⟩
    refine ⟨fun r => -(((ψ y)⁻¹ : (padicIntMvPowerSeries p h)ˣ) : padicIntMvPowerSeries p h) * k r, fun φ hφ => ?_⟩
    rw [isCoc_inv_eq_neg_inv_mul hφ, hk φ hφ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

theorem re_S_gen (j : ProPSurfaceGroupDuality.Gen g 0) : s j ∈ re_S s ψ := by
  refine ⟨Pi.single (eG g j) 1, fun φ _ => ?_⟩
  rw [Finset.sum_eq_single (eG g j)]
  · simp
  · intro r _ hr; simp [hr]
  · simp

theorem re_S_closed : IsClosed ((re_S s ψ : Set W)) := by
  haveI := re_cpt (p := p) h
  let K := Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h
  let C : Set (W × K) := ⋂ φ ∈ {φ : W → padicIntMvPowerSeries p h | ProPSurfaceGroupDuality.IsCoc ψ φ},
    {q | φ q.1 = ∑ r, φ (s ((eG g).symm r)) * q.2 r}
  have hCc : IsClosed C := by
    refine isClosed_biInter fun φ hφ => isClosed_eq (hφ.1.comp continuous_fst) ?_
    exact continuous_finsetSum _ fun r _ => continuous_const.mul ((continuous_apply r).comp continuous_snd)
  have e : (re_S s ψ : Set W) = Prod.fst '' C := by
    ext y; constructor
    · rintro ⟨k, hk⟩; exact ⟨(y, k), Set.mem_iInter₂.2 fun φ hφ => hk φ hφ, rfl⟩
    · rintro ⟨⟨y', k⟩, hq, rfl⟩; exact ⟨k, fun φ hφ => Set.mem_iInter₂.1 hq φ hφ⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hCc

theorem re_chain (hP : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) (hC : Chr p W ab ψ) (y : W) :
    ∃ k, IsChainOf₂ p s ψ y k := by
  haveI : CompactSpace W := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen W hW).isCompact
  have hD := ProPSurfaceGroupDuality.surfaceDuality_generators_dense p W g 0 s (TorsionPointWeights.proP_of_isOpen_subgroup₂ hP hW) (TorsionPointWeights.pres_of_sys hS)
  have hle : Subgroup.closure (Set.range s) ≤ re_S s ψ :=
    (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun j => re_S_gen j)
  have : (Set.univ : Set W) ⊆ re_S s ψ := by
    rw [← hD.closure_eq]
    exact re_S_closed.closure_subset_iff.2 hle
  exact this (Set.mem_univ y)
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Real
