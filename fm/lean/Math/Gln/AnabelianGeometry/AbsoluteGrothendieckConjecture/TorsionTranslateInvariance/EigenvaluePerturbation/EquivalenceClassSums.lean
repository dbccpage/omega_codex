import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.GaussNorm

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {ι : Type} [Fintype ι] {r c : ℝ}

theorem bound_sum_filter_of_bound_classes (R : ι → ι → Prop) [DecidableRel R] (hrefl : ∀ j, R j j)
    (hsymm : ∀ j j', R j j' → R j' j) (htrans : ∀ a b d, R a b → R b d → R a d)
    (P : ι → Prop) [DecidablePred P] (hP : ∀ j j', R j j' → P j → P j') (F : ι → PowerSeries CC)
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ j1, P j1 → Bd r c (∑ j ∈ Finset.univ.filter (fun j => R j1 j), F j)) :
    Bd r c (∑ j ∈ Finset.univ.filter P, F j) := by
  classical
  let cls : ι → Finset ι := fun j => Finset.univ.filter fun j' => R j j'
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter P) (t := (Finset.univ.filter P).image cls)
    (g := cls) (fun x hx => Finset.mem_image_of_mem cls hx)]
  refine bd_sum hr hc _ _ fun d hd => ?_
  obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hd
  have hP1 : P j1 := (Finset.mem_filter.mp hj1).2
  have exists_place_above₆ : (Finset.univ.filter P).filter (fun j => cls j = cls j1) =
      Finset.univ.filter (fun j => R j1 j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hj⟩
      have : j ∈ cls j := by simp [cls, hrefl j]
      rw [hj] at this
      simpa [cls] using this
    · intro hj
      refine ⟨hP j1 j hj hP1, ?_⟩
      ext j'
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' => htrans _ _ _ hj h', fun h' => htrans _ _ _ (hsymm _ _ hj) h'⟩
  rw [exists_place_above₆]
  exact h j1 hP1

theorem norm_sub_le_trans_ultrametric (a b d : CC) (μ : ℝ) (h1 : ‖a - b‖ ≤ μ) (h2 : ‖b - d‖ ≤ μ) : ‖a - d‖ ≤ μ := by
  have : a - d = (a - b) + (b - d) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

end
end AbsoluteGrothendieck.W72.Core
