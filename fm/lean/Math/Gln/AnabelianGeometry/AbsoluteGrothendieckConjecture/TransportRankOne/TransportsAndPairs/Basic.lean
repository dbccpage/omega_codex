import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isHom_map_one₄ {F : Type} [Group F] [TopologicalSpace F] {U : Subgroup F} {lam : F → ℤ_[p]}
    (h : IsHom p U lam) : lam 1 = 0 := by
  have h1 := h.2 1 U.one_mem 1 U.one_mem
  simp only [mul_one] at h1
  linear_combination -h1

theorem isHom_map_inv₅ {F : Type} [Group F] [TopologicalSpace F] {U : Subgroup F} {lam : F → ℤ_[p]}
    (h : IsHom p U lam) {v : F} (hv : v ∈ U) : lam v⁻¹ = -lam v := by
  have h1 := h.2 v hv v⁻¹ (U.inv_mem hv)
  rw [mul_inv_cancel, isHom_map_one₄ p h] at h1
  linear_combination -h1

theorem form_map_add {h : ℕ} (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) :
    form c (a + b) = form c a + form c b := by
  simp [form, add_mul, Finset.sum_add_distrib]

theorem form_map_neg {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form c (-a) = -form c a := by
  simp [form, Finset.sum_neg_distrib, neg_mul]

theorem chi_map_one₂ : chi p 1 = 1 := by simp [chi]

theorem io_mem_FF {g : ℕ} (G : GaussField₂ p g) (a : ℂ_[p]) : G.io a ∈ G.FF := by
  have h : G.io a ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩)))
  exact h

theorem theta_mem_gaussField {g : ℕ} (G : GaussField₂ p g) (j : Fin g) : G.θ j ∈ G.FF := by
  have h : G.θ j ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  exact h

theorem De_apply_eq_of_mem_FF {g : ℕ} (G : GaussField₂ p g) (δ : G.De) {a : G.CC} (ha : a ∈ G.FF) : δ.1 a = a := δ.2.2 a ha

theorem norm_De_apply {g : ℕ} (G : GaussField₂ p g) (δ : G.De) (a : G.CC) : ‖δ.1 a‖ = ‖a‖ := δ.2.1 a

@[simp] theorem De_apply_io {g : ℕ} (G : GaussField₂ p g) (δ : G.De) (a : ℂ_[p]) : δ.1 (G.io a) = G.io a :=
  De_apply_eq_of_mem_FF p G δ (io_mem_FF p G a)

@[simp] theorem De_apply_theta {g : ℕ} (G : GaussField₂ p g) (δ : G.De) (j : Fin g) : δ.1 (G.θ j) = G.θ j :=
  De_apply_eq_of_mem_FF p G δ (theta_mem_gaussField p G j)

end
end AbsoluteGrothendieck.TransportRankOne.Pair
