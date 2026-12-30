import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def co_H (n : ℕ) (N : Subgroup F → Subgroup F) : Prop :=
  (∀ V : Subgroup F, IsOpen (V : Set F) → IsClosed (N V : Set F) ∧ N V ≤ V ∧
      (∀ t : F, (∀ y : F, t * y * t⁻¹ ∈ V ↔ y ∈ V) → ∀ y ∈ N V, t * y * t⁻¹ ∈ N V) ∧
      IsProPSurfaceQuotient p V (N V) (1 + V.index * n)) ∧
  (∀ W V : Subgroup F, IsOpen (W : Set F) → IsOpen (V : Set F) → N W ≤ V →
      N W ≤ N V ∧ ∀ l : F → ℤ_[p], IsContinuousHomKilling p V (N W) l → IsContinuousHomKilling p V (N V) l)

theorem subgroupFamily_eq_of_le_of_le {n : ℕ} {N : Subgroup F → Subgroup F} (hH : co_H p n N) {U W : Subgroup F}
    (hU : IsOpen (U : Set F)) (hW : IsOpen (W : Set F)) (h1 : N W ≤ U) (h2 : U ≤ W) : N U = N W :=
  le_antisymm ((hH.2 U W hU hW (((hH.1 U hU).2.1).trans h2)).1) ((hH.2 W U hW hU h1).1)

theorem co_idx_conj {V W : Subgroup F} (hI : OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p V W) {v : F} (hv : v ∈ V) (y : F) :
    v * y * v⁻¹ ∈ W ↔ y ∈ W := by
  obtain ⟨hle, ch, -, -, hmem⟩ := hI
  by_cases hy : y ∈ V
  · have hc : v * y * v⁻¹ ∈ V := V.mul_mem (V.mul_mem hv hy) (V.inv_mem hv)
    have e : (⟨v * y * v⁻¹, hc⟩ : V) = ⟨v, hv⟩ * ⟨y, hy⟩ * (⟨v, hv⟩)⁻¹ := rfl
    rw [hmem ⟨_, hc⟩, hmem ⟨y, hy⟩, e, map_mul, map_mul, map_inv, mul_comm (ch ⟨v, hv⟩), mul_assoc,
      mul_inv_cancel, mul_one]
  · have hc : v * y * v⁻¹ ∉ V := fun h => hy (by
      have := V.mul_mem (V.mul_mem (V.inv_mem hv) h) hv
      simpa [mul_assoc] using this)
    exact ⟨fun h => absurd (hle h) hc, fun h => absurd (hle h) hy⟩

theorem co_nrm (hNrm : Nrm_Cut p) (hp2 : p ≠ 2) [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {n : ℕ} {N : Subgroup F → Subgroup F} (hH : co_H p n N) (hP : ProP p F)
    {V W : Subgroup F} (hV : IsOpen (V : Set F)) (hW : IsOpen (W : Set F)) (hI : OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p V W)
    (hm : 1 ≤ V.index * n) (hNV : ¬ N V ≤ W) {x : F} (hxV : x ∈ V) (hxW : x ∉ W) :
    (∀ l : F → ℤ_[p], IsContinuousHomKilling p W (N W) l → ∀ y ∈ W, (p : ℤ_[p]) ∣ ∑ j ∈ Finset.range p, l (x ^ j * y * (x ^ j)⁻¹)) ∧
    ∃ l : F → ℤ_[p], IsContinuousHomKilling p W (N W) l ∧ ∃ y ∈ W, l (x * y * x⁻¹) ≠ l y := by
  have hWV : W ≤ V := hI.1
  have hidx : W.index = p * V.index := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p V W hI
  obtain ⟨_, hNW, hcW, hSW⟩ := hH.1 W hW
  obtain ⟨_, hNVV, -, hSV⟩ := hH.1 V hV
  have h2 := hH.2 W V hW hV (hNW.trans hWV)
  refine hNrm hp2 F V W (N W) (N V) (V.index * n) x hP hV hI hm hNW h2.1 hNVV
    (fun v hv y hy => hcW v (fun z => co_idx_conj p hI hv z) y hy) ?_ hSV hNV h2.2 hxV hxW
  rw [hidx, mul_assoc] at hSW; exact hSW

end

end
end AbsoluteGrothendieck.UniformWeights.Core
