import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.ContinuousPrescribedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {c : Cap p B}

theorem basis_finProdFinEquiv_eq_generators {F : Type} [Group F] {g : ℕ} (α β : Fin g → F) (i : Fin g) :
    ((surfaceBasisTop (gn α β) (finProdFinEquiv (i, 0)) : (⊤ : Subgroup F)) : F) = α i ∧
      ((surfaceBasisTop (gn α β) (finProdFinEquiv (i, 1)) : (⊤ : Subgroup F)) : F) = β i := by
  simp [surfaceBasisTop, gn]

theorem fin_mul_two_cases {F : Type} [Group F] {g : ℕ} (α β : Fin g → F) (P : Fin (g * 2) → Prop)
    (h : ∀ i : Fin g, P (finProdFinEquiv (i, 0)) ∧ P (finProdFinEquiv (i, 1))) (r : Fin (g * 2)) : P r := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  fin_cases j
  exacts [(h i).1, (h i).2]

theorem mem_of_isClosed_of_mul_generators (hc : c.n = 1) (K : Set c.F) (hK : IsClosed K) (h1 : (1 : c.F) ∈ K)
    (h : ∀ v ∈ K, ∀ i, v * c.α i ∈ K ∧ v * c.β i ∈ K) (v : c.F) : v ∈ K := by
  rw [MagnusCoordinates.eq_univ_of_isClosed_of_mul_right_mem p c.hyp.1.2.2.1 (JetDuality₂.isFreeProPBasis_of_markSys_one_cusp hc c.hyp.2.1).1 K hK h1 fun v hv =>
    fin_mul_two_cases c.α c.β _ fun i => by rw [(basis_finProdFinEquiv_eq_generators _ _ i).1, (basis_finProdFinEquiv_eq_generators _ _ i).2]; exact h v hv i]
  trivial

theorem exists_continuous_differences_along_generators (hc : c.n = 1) (a b : Fin c.g → c.F → ℂ_[p]) (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) :
    ∃ h : c.F → ℂ_[p], Continuous h ∧ h 1 = 0 ∧
      ∀ (i : Fin c.g) (w : c.F), h (w * c.α i) = h w + a i w ∧ h (w * c.β i) = h w + b i w := by
  obtain ⟨h, h1, h2, h3⟩ := JetDuality₂.continuousPrescribedDifferences_holds c.F _ _ c.hyp.1.2.2.1 (JetDuality₂.isFreeProPBasis_of_markSys_one_cusp hc c.hyp.2.1).1 (gn a b ∘ finProdFinEquiv.symm)
    (fin_mul_two_cases c.α c.β _ fun i => by simpa [gn] using ⟨ha i, hb i⟩)
  refine ⟨h, h1, h2, fun i w => ?_⟩
  have e1 := h3 (finProdFinEquiv (i, 0)) w
  have e2 := h3 (finProdFinEquiv (i, 1)) w
  rw [(basis_finProdFinEquiv_eq_generators _ _ i).1] at e1
  rw [(basis_finProdFinEquiv_eq_generators _ _ i).2] at e2
  simp only [gn, Function.comp, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  exact ⟨by rw [← e1]; ring, by rw [← e2]; ring⟩

theorem exists_padicInt_hom_generators_eq (hc : c.n = 1) (a b : Fin c.g → ℤ_[p]) : ∃ l : c.F → ℤ_[p], Continuous l ∧
    (∀ u v : c.F, l (u * v) = l u + l v) ∧ ∀ i, l (c.α i) = a i ∧ l (c.β i) = b i := by
  have hb := (JetDuality₂.isFreeProPBasis_of_markSys_one_cusp hc c.hyp.2.1).1
  obtain ⟨μ, h1, h2, h3, h4⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p ⊤ c.F 1 _ _ ⟨c.hyp.1.1, isOpen_univ, c.hyp.1.2.2.1, hb, continuous_snd⟩
  have hv : ∀ r, ∑ s, gn a b (finProdFinEquiv.symm s) * μ (surfaceBasisTop (gn c.α c.β) r : c.F) [s] =
      gn a b (finProdFinEquiv.symm r) := fun r => by
    rw [h4]; simp [wordSeriesOnePlusX]
  refine ⟨fun v => ∑ s, gn a b (finProdFinEquiv.symm s) * μ v [s],
    continuous_finsetSum _ fun s _ => continuous_const.mul (h1 _), fun u v => ?_, fun i => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h3]
    simp [wordSeriesMul, Finset.sum_range_succ, h2]
    ring
  · have e1 := hv (finProdFinEquiv (i, 0))
    have e2 := hv (finProdFinEquiv (i, 1))
    rw [(basis_finProdFinEquiv_eq_generators _ _ i).1] at e1
    rw [(basis_finProdFinEquiv_eq_generators _ _ i).2] at e2
    exact ⟨by simpa [gn] using e1, by simpa [gn] using e2⟩

theorem norm_le_of_generator_differences_le (hc : c.n = 1) (h : c.F → ℂ_[p]) (hh : Continuous h) (h1 : h 1 = 0) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ (i : Fin c.g) (w : c.F), ‖h (w * c.α i) - h w‖ ≤ C ∧ ‖h (w * c.β i) - h w‖ ≤ C) (v : c.F) :
    ‖h v‖ ≤ C := by
  have key : ∀ w z : c.F, ‖h w‖ ≤ C → ‖h z - h w‖ ≤ C → ‖h z‖ ≤ C := fun w z a b => by
    rw [show h z = h w + (h z - h w) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  exact mem_of_isClosed_of_mul_generators hc {v | ‖h v‖ ≤ C} (isClosed_le (continuous_norm.comp hh) continuous_const) (by simp [h1, hC])
    (fun w hw i => ⟨key w _ hw (hs i w).1, key w _ hw (hs i w).2⟩) v

theorem exists_bl_with_values_on_generators (hc : c.n = 1) {n : ℕ} (φ ψ : Fin n → (⊤ : Subgroup c.F) → ℂ_[p]) (hφ : ∀ i, isContinuousHomToCp p ⊤ (φ i))
    (hψ : ∀ i, isContinuousHomToCp p ⊤ (ψ i)) (a b : Fin c.g → ℂ_[p]) :
    ∃ f : c.F → ℂ_[p], HasBilinearPart p ⊤ φ ψ f ∧ ∀ i, f (c.α i) = a i ∧ f (c.β i) = b i := by
  have hι : Continuous fun w : c.F => (⟨w, trivial⟩ : (⊤ : Subgroup c.F)) := continuous_id.subtype_mk _
  have hm : ∀ u v : c.F, (⟨u * v, trivial⟩ : (⊤ : Subgroup c.F)) = ⟨u, trivial⟩ * ⟨v, trivial⟩ := fun _ _ => rfl
  obtain ⟨h, h1, h2, h3⟩ := exists_continuous_differences_along_generators hc (fun i w => a i + ∑ k, φ k ⟨w, trivial⟩ * ψ k ⟨c.α i, trivial⟩)
    (fun i w => b i + ∑ k, φ k ⟨w, trivial⟩ * ψ k ⟨c.β i, trivial⟩)
    (fun i => continuous_const.add (continuous_finsetSum _ fun k _ => ((hφ k).1.comp hι).mul continuous_const))
    (fun i => continuous_const.add (continuous_finsetSum _ fun k _ => ((hφ k).1.comp hι).mul continuous_const))
  have h0 : ∀ k, φ k ⟨1, trivial⟩ = 0 := fun k => WeightFrameBasis.frame_hom_one p (hφ k)
  have h0' : ∀ k, ψ k ⟨1, trivial⟩ = 0 := fun k => WeightFrameBasis.frame_hom_one p (hψ k)
  have e : ∀ u v : c.F, h (u * v) = h u + h v + ∑ k, φ k ⟨u, trivial⟩ * ψ k ⟨v, trivial⟩ := fun u v => by
    refine mem_of_isClosed_of_mul_generators hc {v | h (u * v) = h u + h v + ∑ k, φ k ⟨u, trivial⟩ * ψ k ⟨v, trivial⟩}
      (isClosed_eq (h1.comp (continuous_const_mul u)) ((continuous_const.add h1).add
        (continuous_finsetSum _ fun k _ => continuous_const.mul ((hψ k).1.comp hι)))) (by simp [h2, h0']) ?_ v
    intro w hw i
    simp only [Set.mem_ofPred_eq] at hw ⊢
    simp only [← mul_assoc, h3, hw, hm, (hφ _).2, (hψ _).2, add_mul, mul_add, Finset.sum_add_distrib]
    constructor <;> ring
  refine ⟨h, ⟨⟨h1, fun l _ hl y => ?_⟩, h2, fun u v => by
    have := e u v
    exact (sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add'.2 (this.trans (add_assoc _ _ _))))⟩, fun i => ?_⟩
  · obtain ⟨s, t, u, rfl⟩ := List.length_eq_three.1 hl
    simp only [dif, mul_one, one_mul, mul_assoc, e, hm, (hψ _).2, mul_add, Finset.sum_add_distrib]
    ring
  · have := h3 i 1
    simpa [h2, h0] using this
end
end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
