import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Normalizers

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* G1) [CompactSpace pr.ker]
  {n : ℕ} (x : Fin n → pr.ker) (l : pr.ker → ℤ_[p]) (c c2 : Fin n)

def normalizingSectionSet : Set E :=
  cuspNormalizerSet pr x c ∩ ((fun q : pr.ker × E => (q.1 : E) * q.2) '' ({r | l r = 0} ×ˢ cuspNormalizerSet pr x c2))

theorem isClosed_normalizingSectionSet (hl : IsHom p ⊤ l) : IsClosed (normalizingSectionSet pr x l c c2) := by
  refine (isClosed_Nc pr x c).inter (IsCompact.isClosed ?_)
  refine IsCompact.image ?_ ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  exact ((isClosed_eq (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_cont p hl) continuous_const).isCompact).prod
    (isClosed_Nc pr x c2).isCompact

theorem conj_cusp_ne_one (hp : p ≠ 2) (hP : ProP p pr.ker) {α β : Fin 0 → pr.ker} (hM : MarkSys p α β x)
    (d : Fin n) {γ : E} {z : pr.ker} (h : γ * (x d : E) * γ⁻¹ = z) : z ≠ 1 := by
  intro h1
  have hx := (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hP hM d).1
  apply hx
  apply Subtype.ext
  have : γ * (x d : E) * γ⁻¹ = 1 := by rw [h, h1]; rfl
  have h2 : (x d : E) = γ⁻¹ * (γ * (x d : E) * γ⁻¹) * γ := by group
  rw [h2, this]
  simp

theorem mul_inv_mem_procyclic_of_cuspNormalizerSet (hp : p ≠ 2) (hP : ProP p pr.ker) {α β : Fin 0 → pr.ker} (hM : MarkSys p α β x)
    (d : Fin n) {γ δ : E} (hγ : γ ∈ cuspNormalizerSet pr x d) (hδ : δ ∈ cuspNormalizerSet pr x d) (hk : pr (δ * γ⁻¹) = 1) :
    (⟨δ * γ⁻¹, hk⟩ : pr.ker) ∈ Cyc (x d) := by
  obtain ⟨z, hz, hzγ⟩ := hγ
  obtain ⟨z', hz', hzδ⟩ := hδ
  refine mem_cyc_of_conj_mem_cyc pr hp hP hM d hz (conj_cusp_ne_one pr x hp hP hM d hzγ) ?_
  have : (⟨δ * γ⁻¹, hk⟩ : pr.ker) * z * (⟨δ * γ⁻¹, hk⟩ : pr.ker)⁻¹ = z' := by
    apply Subtype.ext
    push_cast
    rw [← hzγ, ← hzδ]
    group
  rw [this]; exact hz'

end
end
end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
