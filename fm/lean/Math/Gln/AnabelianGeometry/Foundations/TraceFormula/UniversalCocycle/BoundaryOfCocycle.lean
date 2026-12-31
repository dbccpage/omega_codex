import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.AugmentationCocycle

noncomputable section
namespace PadicSections
namespace G
namespace AugmentationUniversalCocycle

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.AugmentationCocycleBasics

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

omit [TopologicalSpace D] [IsTopologicalGroup D] in
lemma toZModPow_reduction_cocycle (l m : ℕ) [Fact l.Prime] (U : Subgroup D) [U.Normal] (F : D → (D ⧸ U → ℤ_[l]))
    (hF : ∀ g h, F (g * h) = F g + lt1 ℤ_[l] (D ⧸ U) (g : D ⧸ U) (F h)) (g h : D) :
    (fun r => PadicInt.toZModPow m (F (g * h) r)) =
      (fun r => PadicInt.toZModPow m (F g r)) +
        ((lt1 (ZMod (l ^ m)) (D ⧸ U)).comp (QuotientGroup.mk' U)) g
          (fun r => PadicInt.toZModPow m (F h r)) := by
  funext r
  simp [hF]

open Classical in
theorem generatorBoundaryMap_universalCocycle (l : ℕ) [Fact l.Prime] {d : ℕ} {x : Fin d → D}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (U : Subgroup D) [U.Normal] (hU : IsOpen (U : Set D)) [Fintype (D ⧸ U)]
    (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])) (hDc : IsUniversalCocycle l U x Dc) (g : D) :
    generatorBoundaryMap l U x (Dc g) = Pi.single (g : D ⧸ U) 1 - Pi.single 1 1 := by
  have hcoc : ∀ g h, generatorBoundaryMap l U x (Dc (g * h)) =
      generatorBoundaryMap l U x (Dc g) + lt1 ℤ_[l] (D ⧸ U) (g : D ⧸ U) (generatorBoundaryMap l U x (Dc h)) := by
    intro g h
    rw [hDc.1, map_add]
    congr 1
    exact LinearMap.congr_fun (eps_lt (fun i => (x i : D ⧸ U)) (g : D ⧸ U)) (Dc h)
  have hz : ∀ g h : D, (Pi.single ((g * h : D) : D ⧸ U) (1 : ℤ_[l]) - Pi.single 1 1 : D ⧸ U → ℤ_[l]) =
      (Pi.single (g : D ⧸ U) 1 - Pi.single 1 1) +
        lt1 ℤ_[l] (D ⧸ U) (g : D ⧸ U) (Pi.single (h : D ⧸ U) 1 - Pi.single 1 1) := by
    intro g h
    rw [QuotientGroup.mk_mul]
    exact augmentation_single_sub_cocycle _ _
  funext r
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  obtain ⟨V, hV, hVc⟩ := hDc.2.2 m
  have key := cocycle_eq_of_dense_generators ((lt1 (ZMod (l ^ m)) (D ⧸ U)).comp (QuotientGroup.mk' U)) hx
    (fun g r => PadicInt.toZModPow m (generatorBoundaryMap l U x (Dc g) r))
    (fun g r => PadicInt.toZModPow m ((Pi.single (g : D ⧸ U) (1 : ℤ_[l]) - Pi.single 1 1 :
      D ⧸ U → ℤ_[l]) r))
    (toZModPow_reduction_cocycle l m U (fun g => generatorBoundaryMap l U x (Dc g)) hcoc)
    (toZModPow_reduction_cocycle l m U (fun g => (Pi.single (g : D ⧸ U) (1 : ℤ_[l]) - Pi.single 1 1 : D ⧸ U → ℤ_[l])) hz) (V ⊓ U) (hV.inter hU) ?_ ?_
  · exact congr_fun (congr_fun key g) r
  · intro v hv
    have hv1 : ((v : D) : D ⧸ U) = 1 := (QuotientGroup.eq_one_iff v).mpr hv.2
    funext r
    simp only [hv1, sub_self, Pi.zero_apply, map_zero]
    simp only [generatorBoundaryMap, epsP, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_sub, hVc v hv.1,
      sub_self, Finset.sum_const_zero]
  · intro i
    funext r
    rw [hDc.2.1 i]
    simp only [generatorBoundaryMap]
    rw [eps_single]

end AugmentationUniversalCocycle
end G
end PadicSections
