import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Coordinates

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {V : Subgroup F} {R : ℕ} {b : Fin R → V}

theorem cl_hom_one {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ) : φ 1 = 0 := by
  have h := hφ.2 1 1
  rw [mul_one] at h
  exact add_eq_left.mp h.symm

theorem cl_expand (hF : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hV : IsOpen (V : Set F)) (hb : IsFreeProPBasis p V R b) (φ : V → ℂ_[p]) (hφ : isContinuousHomToCp p V φ)
    (v : V) : φ v = ∑ r, φ (b r) * (rankOneBaseCp p).ι (padicAbelianization hb v r) := by
  set δ : V → ℂ_[p] := fun v => φ v - ∑ r, φ (b r) * (rankOneBaseCp p).ι (padicAbelianization hb v r) with hδ
  have hadd : ∀ v w, δ (v * w) = δ v + δ w := by
    intro v w
    simp only [hδ, hφ.2, padicAbelianization_mul, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  have h1 : δ 1 = 0 := by
    have h := hadd 1 1
    rw [mul_one] at h
    exact add_eq_left.mp h.symm
  let K : Subgroup V :=
    { carrier := {v | δ v = 0}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hadd, hx, hy, add_zero]
      one_mem' := h1
      inv_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at *
        have h := hadd x⁻¹ x
        rw [inv_mul_cancel, h1, hx, add_zero] at h
        exact h.symm }
  have hcont : Continuous δ := hφ.1.sub (continuous_finsetSum _ fun r _ =>
    continuous_const.mul ((rankOneBaseCp p).ι_cont.comp ((continuous_apply r).comp (cl_ab_cont p hb))))
  have hK : IsClosed (K : Set V) := isClosed_eq hcont continuous_const
  have hbK : ∀ i, b i ∈ K := by
    intro i
    show δ (b i) = 0
    simp only [hδ, padicAbelianization_gen, Pi.single_apply, apply_ite (rankOneBaseCp p).ι, map_one, map_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have h0 : δ v = 0 := cl_closed_eq p hF hV hb K hK hbK v
  exact sub_eq_zero.mp h0

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
