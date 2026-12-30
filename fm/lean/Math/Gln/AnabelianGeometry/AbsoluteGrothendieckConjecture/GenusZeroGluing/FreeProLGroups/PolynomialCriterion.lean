import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.Hopfian
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.IteratedDifferences

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable (l : ℕ) [Fact l.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem const_of_basis_invariant {r : ℕ} {b : Fin r → F} (hF : Fre l b) {X : Type} (δ : F → X)
    (hδ : IsLocallyConstant δ) (hb : ∀ i y, δ (y * b i) = δ y) (y : F) : δ y = δ 1 := by
  let S : Subgroup F :=
    { carrier := {g | ∀ y, δ (y * g) = δ y}
      one_mem' := fun y => by simp
      mul_mem' := fun {a c} ha hc y => by
        show δ (y * (a * c)) = δ y
        rw [← mul_assoc, hc, ha]
      inv_mem' := fun {g} hg y => by
        show δ (y * g⁻¹) = δ y
        have := hg (y * g⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have hS : (S : Set F) = ⋂ y, (fun g => δ (y * g)) ⁻¹' {δ y} := by
    ext g; simp [S]
  have hcl : IsClosed (S : Set F) := by
    rw [hS]
    exact isClosed_iInter fun y =>
      (hδ.comp_continuous (continuous_const.mul continuous_id)).isClosed_fiber _
  have htop := eq_top_of_isConj_basis l hF S hcl fun i => ⟨b i, hb i, IsConj.refl _⟩
  have hy : y ∈ S := htop ▸ Subgroup.mem_top y
  have := hy 1
  rwa [one_mul] at this

theorem pol_of_iteratedRightDiff_eq_zero : ∀ (m : ℕ) (h : F → ℤ_[l]), Continuous h →
    (∀ gs : List F, gs.length = m → iteratedRightDiff gs h = 0) → Pol l m h
  | 0, h, _, H => pol_zero_iff.2 (H [] rfl)
  | m + 1, h, hc, H => pol_succ_iff_rightDiff.2 ⟨hc, fun g =>
      pol_of_iteratedRightDiff_eq_zero m (rightDiff g h) ((hc.comp (continuous_id.mul continuous_const)).sub hc)
        fun gs hl => H (g :: gs) (by simp [hl])⟩

theorem pol_succ_of_basis_rightDiff {r : ℕ} {b : Fin r → F} (hF : Fre l b) (f : F → ℤ_[l]) (hf : Continuous f)
    (m : ℕ) (hi : ∀ i, Pol l m (rightDiff (b i) f)) : Pol l (m + 1) f := by
  have hcD : ∀ g, Continuous (rightDiff g f) := fun g =>
    (hf.comp (continuous_id.mul continuous_const)).sub hf
  let S : Subgroup F :=
    { carrier := {g | Pol l m (rightDiff g f)}
      one_mem' := by
        show Pol l m (rightDiff 1 f)
        have : rightDiff 1 f = 0 := by funext y; simp [rightDiff]
        rw [this]; exact polynomialFun_zero m
      mul_mem' := fun {a c} ha hc => by
        show Pol l m (rightDiff (a * c) f)
        have : rightDiff (a * c) f = (fun y => rightDiff c f (y * a)) + rightDiff a f := by
          funext y; simp only [rightDiff, Pi.add_apply, mul_assoc]; abel
        rw [this]; exact polynomialFun_add (pol_right_translate a hc) ha
      inv_mem' := fun {g} hg => by
        show Pol l m (rightDiff g⁻¹ f)
        have : rightDiff g⁻¹ f = 0 - (fun y => rightDiff g f (y * g⁻¹)) := by
          funext y; simp [rightDiff]
        rw [this]; exact polynomialFun_sub (polynomialFun_zero m) (pol_right_translate _ hg) }
  have hJ : Continuous (fun q : F × F => rightDiff q.1 f q.2) :=
    (hf.comp (continuous_snd.mul continuous_fst)).sub (hf.comp continuous_snd)
  have hS : (S : Set F) = ⋂ gs : List F, ⋂ (_ : gs.length = m), ⋂ y : F,
      (fun g => iteratedRightDiff gs (rightDiff g f) y) ⁻¹' {0} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hg gs hl y
      rw [iteratedDifference_eq_zero_of_pol gs hg hl.ge]; rfl
    · intro H
      exact pol_of_iteratedRightDiff_eq_zero l m _ (hcD g) fun gs hl => funext fun y => H gs hl y
  have hcl : IsClosed (S : Set F) := by
    rw [hS]
    refine isClosed_iInter fun gs => isClosed_iInter fun _ => isClosed_iInter fun y => ?_
    have hc := (continuous_iteratedDifference gs (fun g => rightDiff g f) hJ).comp
      (continuous_id.prodMk continuous_const : Continuous fun g : F => (g, y))
    exact isClosed_singleton.preimage hc
  have htop := eq_top_of_isConj_basis l hF S hcl fun i => ⟨b i, hi i, IsConj.refl _⟩
  exact pol_succ_iff_rightDiff.2 ⟨hf, fun g => (htop ▸ Subgroup.mem_top g : g ∈ S)⟩

end
end AbsoluteGrothendieck.GenusZeroProLGluing
