import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.PolynomialCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.FoxCalculus.FoxDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable (l : ℕ) [Fact l.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_open_normal_invariant {r : ℕ} {X : Type} (h : Fin r → F → X) (hh : ∀ i, IsLocallyConstant (h i)) :
    ∃ U : Subgroup F, U.Normal ∧ IsOpen (U : Set F) ∧ ∀ i y, ∀ u ∈ U, h i (y * u) = h i y := by
  have hloc : ∀ y : F, ∃ V : Subgroup F, V.Normal ∧ IsOpen (V : Set F) ∧
      ∀ i, ∀ v ∈ V, h i (y * v) = h i y := by
    intro y
    let O : Set F := ⋂ i, (fun v => y * v) ⁻¹' (h i ⁻¹' {h i y})
    have hO : IsOpen O := isOpen_iInter_of_finite fun i =>
      ((hh i).isOpen_fiber _).preimage (continuous_const.mul continuous_id)
    have h1 : (1 : F) ∈ O := Set.mem_iInter.2 fun i => by simp
    obtain ⟨V, hVn, hVo, hVO⟩ := exists_open_normal_subset hO h1
    exact ⟨V, hVn, hVo, fun i v hv => by simpa using Set.mem_iInter.1 (hVO hv) i⟩
  choose V hVn hVo hV using hloc
  have hcov : (Set.univ : Set F) ⊆ ⋃ y, (fun z => y⁻¹ * z) ⁻¹' (V y : Set F) :=
    fun z _ => Set.mem_iUnion.2 ⟨z, by simp [(V z).one_mem]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun y => (hVo y).preimage (continuous_const.mul continuous_id)) hcov
  have hO : IsOpen (⋂ y ∈ t, (V y : Set F)) := isOpen_biInter_finset fun y _ => hVo y
  obtain ⟨U, hUn, hUo, hUO⟩ := exists_open_normal_subset hO (Set.mem_iInter₂.2 fun y _ => (V y).one_mem)
  refine ⟨U, hUn, hUo, fun i z u hu => ?_⟩
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
  have hzy' : y⁻¹ * z ∈ V y := hzy
  have hu' : u ∈ V y := Set.mem_iInter₂.1 (hUO hu) y hy
  have e1 : h i (y * (y⁻¹ * z)) = h i y := hV y i _ hzy'
  have e2 : h i (y * (y⁻¹ * z * u)) = h i y := hV y i _ ((V y).mul_mem hzy' hu')
  simp only [mul_inv_cancel_left] at e1
  simp only [mul_assoc, mul_inv_cancel_left] at e2
  rw [e2, e1]

theorem locallyConstant_eq_of_basis_diff {r : ℕ} {b : Fin r → F} (hF : Fre l b) {X : Type} [AddCommGroup X] (c c' : F → X)
    (hc : IsLocallyConstant c) (hc' : IsLocallyConstant c') (h1 : c 1 = c' 1)
    (hd : ∀ i y, c (y * b i) - c y = c' (y * b i) - c' y) : c = c' := by
  have hδ : IsLocallyConstant fun y => c y - c' y := hc.comp₂ hc' fun a b => a - b
  funext y
  have h := const_of_basis_invariant l hF (fun y => c y - c' y) hδ (fun i y => by
    have := hd i y
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this) y
  rw [h1, sub_self, sub_eq_zero] at h
  exact h

end
end AbsoluteGrothendieck.GenusZeroProLGluing
