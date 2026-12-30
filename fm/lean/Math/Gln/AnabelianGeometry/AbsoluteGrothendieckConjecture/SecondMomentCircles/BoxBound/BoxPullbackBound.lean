import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.TriangularMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def lb_fin_S (γ : ℤ_[p]) : C(Lat p (Fin 2), ℤ_[p] × ℤ_[p]) :=
  ⟨fun z => (z 0, z 1 - γ * z 0), by fun_prop⟩

theorem lb_fin_comp {ι : Type} [Fintype ι] (γ : ℤ_[p]) (l l' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (h : LocallyConstant (ℤ_[p] × ℤ_[p]) ℂ_[p]) (f : LocallyConstant (Lat p ι × Lat p ι) ℂ_[p])
    (hf : ∀ y, f y = h (l y.1, l' y.2)) :
    f = LocallyConstant.comap (triangularFormMap γ l l') (LocallyConstant.comap (lb_fin_S γ) h) := by
  ext y
  rw [hf]
  change _ = h (l y.1, γ * l y.1 + l' y.2 - γ * l y.1)
  rw [show γ * l y.1 + l' y.2 - γ * l y.1 = l' y.2 by ring]

theorem lb_fin_norm_le {X : Type} [TopologicalSpace X] (h : LocallyConstant X ℂ_[p])
    (T : Set X) (hh : IsInd p h T) (x : X) : ‖h x‖ ≤ 1 := by
  by_cases hx : x ∈ T
  · rw [(hh x).1 hx, norm_one]
  · rw [(hh x).2 hx, norm_zero]; exact zero_le_one

theorem lb_fin_ind (N : ℕ) (a : Fin 2 → ZMod (p ^ N)) :
    IsInd p (boxIndicator N N (((a 0).val : ℕ) : ℤ_[p]) (((a 1).val : ℕ) : ℤ_[p]))
      (cell p N fun i => (((a i).val : ℕ) : ℤ_[p])) := by
  intro z
  have e : z ∈ cell p N (fun i => (((a i).val : ℕ) : ℤ_[p])) ↔
      z ∈ lb_box N N (((a 0).val : ℕ) : ℤ_[p]) (((a 1).val : ℕ) : ℤ_[p]) := by
    simp only [cell, lb_box, Set.mem_ofPred_eq, Fin.forall_fin_two, InvPrimePow₂]
  rw [e, boxIndicator_apply]
  constructor
  · intro hz; rw [if_pos hz]
  · intro hz; rw [if_neg hz]

theorem lb_fin_main (hD2L : LocallyConstantHasLevel p) (hD2 : D2_Cut p) {ι : Type} [Fintype ι]
    (ν : Dist p (Lat p ι × Lat p ι)) (γ : ℤ_[p]) (l l' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (D : ℝ)
    (hD : 0 ≤ D)
    (hcell : ∀ (N : ℕ) (z₀ z₁ : ℤ_[p]), ‖ν ((boxIndicator N N z₀ z₁).comap (triangularFormMap γ l l'))‖ ≤ D)
    (h : LocallyConstant (ℤ_[p] × ℤ_[p]) ℂ_[p]) (T : Set (ℤ_[p] × ℤ_[p]))
    (f : LocallyConstant (Lat p ι × Lat p ι) ℂ_[p])
    (hh : IsInd p h T) (hf : ∀ y, f y = h (l y.1, l' y.2)) : ‖ν f‖ ≤ D := by
  classical
  obtain ⟨N, hN⟩ := hD2L (Fin 2) ℂ_[p] (LocallyConstant.comap (lb_fin_S γ) h)
  have e1 : ν f = push p ν (triangularFormMap γ l l') (LocallyConstant.comap (lb_fin_S γ) h) := by
    rw [base_push_apply, ← lb_fin_comp γ l l' h f hf]
  have e2 := hD2 (Fin 2) (push p ν (triangularFormMap γ l l')) N (LocallyConstant.comap (lb_fin_S γ) h) hN
    (fun a => boxIndicator N N (((a 0).val : ℕ) : ℤ_[p]) (((a 1).val : ℕ) : ℤ_[p])) (lb_fin_ind N)
  rw [e1, e2]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hD ?_
  intro a _
  rw [norm_mul, base_push_apply]
  have h1 : ‖(LocallyConstant.comap (lb_fin_S γ) h) (fun i => (((a i).val : ℕ) : ℤ_[p]))‖ ≤ 1 :=
    lb_fin_norm_le h T hh _
  calc _ ≤ 1 * D := mul_le_mul h1 (hcell _ _ _) (norm_nonneg _) zero_le_one
    _ = D := one_mul D

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
