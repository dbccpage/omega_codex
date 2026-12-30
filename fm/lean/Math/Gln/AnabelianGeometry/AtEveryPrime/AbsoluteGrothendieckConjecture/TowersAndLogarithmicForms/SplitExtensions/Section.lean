import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Section
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.NormalizingElements

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* G1) [CompactSpace pr.ker]
  {n : ℕ} {α β : Fin 0 → pr.ker} (x : Fin n → pr.ker) (l : pr.ker → ℤ_[p]) (c c2 : Fin n)

theorem normalizingSectionSet_injOn_atEveryPrime (hp : 2 ≤ p) (hP : ProP p pr.ker) (hM : MarkSys p α β x) (hl : IsHom p ⊤ l)
    (hlc : l (x c) = 1) (hlc2 : l (x c2) = 0) {t t' : E} (ht : t ∈ normalizingSectionSet pr x l c c2)
    (ht' : t' ∈ normalizingSectionSet pr x l c c2) (he : pr t = pr t') : t = t' := by
  obtain ⟨htN, ⟨r, γ2⟩, ⟨hr, hγ2⟩, rfl⟩ := ht
  obtain ⟨htN', ⟨r', γ2'⟩, ⟨hr', hγ2'⟩, rfl⟩ := ht'
  simp only at htN htN' he hr hr' hγ2 hγ2' ⊢
  have hk : pr (((r' : E) * γ2') * ((r : E) * γ2)⁻¹) = 1 := by
    rw [map_mul, map_inv, ← he, mul_inv_cancel]
  have hi : pr (γ2' * γ2⁻¹) = 1 := by
    have h1 : pr (r : E) = 1 := r.2
    have h2 : pr (r' : E) = 1 := r'.2
    simp only [map_mul, h1, h2, one_mul] at he
    rw [map_mul, map_inv, ← he, mul_inv_cancel]
  have hd := mul_inv_mem_procyclic_of_cuspNormalizerSet_atEveryPrime pr x hp hP hM c htN htN' hk
  have hiC := mul_inv_mem_procyclic_of_cuspNormalizerSet_atEveryPrime pr x hp hP hM c2 hγ2 hγ2' hi
  have hl0 : l ⟨γ2' * γ2⁻¹, hi⟩ = 0 := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_ker p hl hlc2 hiC
  have heq : (⟨((r' : E) * γ2') * ((r : E) * γ2)⁻¹, hk⟩ : pr.ker) = r' * ⟨γ2' * γ2⁻¹, hi⟩ * r⁻¹ := by
    apply Subtype.ext; push_cast; group
  have hld : l ⟨((r' : E) * γ2') * ((r : E) * γ2)⁻¹, hk⟩ = 0 := by
    rw [heq, hl.2 _ trivial _ trivial, hl.2 _ trivial _ trivial, hl0, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hl trivial, hr, hr']
    ring
  have h1 := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_inj p hP hl (c := x c) (by rw [hlc]; exact one_ne_zero) hd hld
  have h2 := congrArg Subtype.val h1
  simp only [OneMemClass.coe_one] at h2
  exact (mul_inv_eq_one.1 h2).symm

end

end

end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
