import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.MatrixNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.ColumnMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Crd

variable {H' : Subgroup (baseGaloisGroup p)} {d : ℕ} {b : Fin d → ℂ_[p]} {ep : ℝ}

def fixedBasisCoord (hspan : ∀ y : ℂ_[p], isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y → ∃ c : Fin d → ℂ_[p],
      (∀ i, c i ∈ cyclotomicTowerClosure p ∧ ‖c i‖ ≤ (p : ℝ) ^ ep * ‖y‖) ∧ y = ∑ i, c i * b i)
    (y : ℂ_[p]) : Fin d → ℂ_[p] := by
  classical
  exact if h : isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y then Classical.choose (hspan y h) else 0

theorem fixedBasisCoord_spec (hspan : ∀ y : ℂ_[p], isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y →
      ∃ c : Fin d → ℂ_[p],
      (∀ i, c i ∈ cyclotomicTowerClosure p ∧ ‖c i‖ ≤ (p : ℝ) ^ ep * ‖y‖) ∧ y = ∑ i, c i * b i)
    {y : ℂ_[p]} (hy : isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y) :
    (∀ i, fixedBasisCoord hspan y i ∈ cyclotomicTowerClosure p ∧ ‖fixedBasisCoord hspan y i‖ ≤ (p : ℝ) ^ ep * ‖y‖) ∧
      y = ∑ i, fixedBasisCoord hspan y i * b i := by
  classical
  unfold fixedBasisCoord
  rw [dif_pos hy]
  exact Classical.choose_spec (hspan y hy)

theorem fixedBasisCoord_close (hspan : ∀ y : ℂ_[p], isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y →
      ∃ c : Fin d → ℂ_[p],
      (∀ i, c i ∈ cyclotomicTowerClosure p ∧ ‖c i‖ ≤ (p : ℝ) ^ ep * ‖y‖) ∧ y = ∑ i, c i * b i)
    (hind : ∀ c : Fin d → ℂ_[p], (∀ i, c i ∈ cyclotomicTowerClosure p) → ∑ i, c i * b i = 0 → c = 0)
    (hbfix : ∀ i, isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i))
    {y : ℂ_[p]} (hy : isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y) (c : Fin d → ℂ_[p])
    (hc : ∀ i, c i ∈ cyclotomicTowerClosure p) (i : Fin d) :
    ‖fixedBasisCoord hspan y i - c i‖ ≤ (p : ℝ) ^ ep * ‖y - ∑ i, c i * b i‖ := by
  set e := y - ∑ i, c i * b i with he
  have hefix : isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) e := by
    refine fix_intro p (fun σ hσ => ?_)
    rw [he, baseGaloisGroup_smul_sub, smul_eq_of_isFixedBySubgroup p hy hσ, baseGaloisGroup_smul_sum₂]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p (hc k) hσ.2, smul_eq_of_isFixedBySubgroup p (hbfix k) hσ]
  obtain ⟨hy1, hy2⟩ := fixedBasisCoord_spec hspan hy
  obtain ⟨he1, he2⟩ := fixedBasisCoord_spec hspan hefix
  have hz := hind (fun k => fixedBasisCoord hspan y k - c k - fixedBasisCoord hspan e k)
    (fun k => by
      have h1 := (hy1 k).1
      have h2 := (he1 k).1
      have h3 := hc k
      refine fix_intro p (fun σ hσ => ?_)
      rw [baseGaloisGroup_smul_sub, baseGaloisGroup_smul_sub, smul_eq_of_isFixedBySubgroup p h1 hσ, smul_eq_of_isFixedBySubgroup p h2 hσ,
        smul_eq_of_isFixedBySubgroup p h3 hσ])
    (by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hy2, ← he2, he]; ring)
  have hk := congrFun hz i
  simp only [Pi.zero_apply] at hk
  have : fixedBasisCoord hspan y i - c i = fixedBasisCoord hspan e i := by linear_combination hk
  rw [this]
  exact (he1 i).2

end Crd

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
