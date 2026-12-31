import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.PermutationBasis
import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.BoundaryEquivariant

noncomputable section

namespace PadicSections
namespace G
namespace UniversalCocycleSubgroupAction

open PadicSections.G.SemidirectIntRepresentation PadicSections.G.FiniteLevelTraceDefs Classical

variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] {U : Subgroup D} [U.Normal] {d : ℕ}

def pointwiseToZModPow (m : ℕ) (F : D ⧸ U → ℤ_[l]) : D ⧸ U → ZMod (l ^ m) :=
  fun r => PadicInt.toZModPow m (F r)

def leftTranslationModPowRep (l : ℕ) (U : Subgroup D) [U.Normal] (m : ℕ) :
    Representation (ZMod (l ^ m)) D (D ⧸ U → ZMod (l ^ m)) :=
  (lt1 (ZMod (l ^ m)) (D ⧸ U)).comp (QuotientGroup.mk' U)

lemma pointwiseToZModPow_add (m : ℕ) (F G : D ⧸ U → ℤ_[l]) : pointwiseToZModPow m (F + G) = pointwiseToZModPow m F + pointwiseToZModPow m G := by
  funext r; simp [pointwiseToZModPow]

lemma pointwiseToZModPow_leftTranslation (m : ℕ) (g : D) (F : D ⧸ U → ℤ_[l]) :
    pointwiseToZModPow m (lt1 ℤ_[l] (D ⧸ U) (g : D ⧸ U) F) = leftTranslationModPowRep l U m g (pointwiseToZModPow m F) := by
  funext r; simp [pointwiseToZModPow, leftTranslationModPowRep]

lemma single_sub_single_cocycle (g h : D) :
    (Pi.single ((g * h : D) : D ⧸ U) (1 : ℤ_[l]) - Pi.single 1 1) =
      (Pi.single (g : D ⧸ U) 1 - Pi.single 1 1) +
        lt1 ℤ_[l] (D ⧸ U) (g : D ⧸ U) (Pi.single (h : D ⧸ U) 1 - Pi.single 1 1) := by
  rw [map_sub, leftTranslation_single₂, leftTranslation_single₂, mul_one, QuotientGroup.mk_mul]
  abel

variable [TopologicalSpace D] [IsTopologicalGroup D]

theorem generatorBoundaryMap_cocycle_eq_single_sub {x : Fin d → D} (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D))
    (hU : IsOpen (U : Set D)) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])) (hD : IsUniversalCocycle l U x Dc)
    (g : D) : generatorBoundaryMap l U x (Dc g) = Pi.single (g : D ⧸ U) 1 - Pi.single 1 1 := by
  obtain ⟨hc, hxi, hV⟩ := hD
  funext r
  apply (PadicInt.ext_of_toZModPow).1
  intro m
  obtain ⟨V, hVo, hVz⟩ := hV m
  have key := cocycle_eq_of_dense_generators (leftTranslationModPowRep l U m) hx (fun g => pointwiseToZModPow m (generatorBoundaryMap l U x (Dc g)))
    (fun g => pointwiseToZModPow m (Pi.single (g : D ⧸ U) 1 - Pi.single 1 1)) ?_ ?_ (V ⊓ U) (hVo.inter hU) ?_ ?_
  · exact congrFun (congrFun key g) r
  · intro g h
    rw [hc, map_add, generatorBoundaryMap_quotientTranslationRep, pointwiseToZModPow_add, pointwiseToZModPow_leftTranslation]
  · intro g h
    rw [single_sub_single_cocycle, pointwiseToZModPow_add, pointwiseToZModPow_leftTranslation]
  · intro v hv
    have h1 : ((v : D ⧸ U)) = 1 := (QuotientGroup.eq_one_iff v).2 hv.2
    funext s
    simp [pointwiseToZModPow, generatorBoundaryMap, epsP, map_sum, hVz v hv.1, h1]
  · intro i
    rw [hxi, eps_single]

end UniversalCocycleSubgroupAction
end G
end PadicSections
