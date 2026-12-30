import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.NormalizingElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Normalizers

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* G1) [CompactSpace pr.ker]
  {n : ℕ} (x : Fin n → pr.ker) (l : pr.ker → ℤ_[p]) (c c2 : Fin n)

theorem conj_cusp_ne_one_atEveryPrime (hp : 2 ≤ p) (hP : ProP p pr.ker) {α β : Fin 0 → pr.ker} (hM : MarkSys p α β x)
    (d : Fin n) {γ : E} {z : pr.ker} (h : γ * (x d : E) * γ⁻¹ = z) : z ≠ 1 := by
  intro h1
  have hx := (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max_atEveryPrime p hp hP hM d).1
  apply hx
  apply Subtype.ext
  have : γ * (x d : E) * γ⁻¹ = 1 := by rw [h, h1]; rfl
  have h2 : (x d : E) = γ⁻¹ * (γ * (x d : E) * γ⁻¹) * γ := by group
  rw [h2, this]
  simp

theorem mul_inv_mem_procyclic_of_cuspNormalizerSet_atEveryPrime (hp : 2 ≤ p) (hP : ProP p pr.ker) {α β : Fin 0 → pr.ker} (hM : MarkSys p α β x)
    (d : Fin n) {γ δ : E} (hγ : γ ∈ cuspNormalizerSet pr x d) (hδ : δ ∈ cuspNormalizerSet pr x d) (hk : pr (δ * γ⁻¹) = 1) :
    (⟨δ * γ⁻¹, hk⟩ : pr.ker) ∈ Cyc (x d) := by
  obtain ⟨z, hz, hzγ⟩ := hγ
  obtain ⟨z', hz', hzδ⟩ := hδ
  refine mem_cyc_of_conj_mem_cyc_atEveryPrime pr hp hP hM d hz (conj_cusp_ne_one_atEveryPrime pr x hp hP hM d hzγ) ?_
  have : (⟨δ * γ⁻¹, hk⟩ : pr.ker) * z * (⟨δ * γ⁻¹, hk⟩ : pr.ker)⁻¹ = z' := by
    apply Subtype.ext
    push_cast
    rw [← hzγ, ← hzδ]
    group
  rw [this]; exact hz'

end

end

end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
