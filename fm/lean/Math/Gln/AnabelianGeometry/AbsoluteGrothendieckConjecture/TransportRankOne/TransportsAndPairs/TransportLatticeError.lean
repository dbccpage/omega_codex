import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportFromSymmetry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.LatticeMatrixRestriction

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_beta_add₇ {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form_map_add, map_add, mul_add, Finset.sum_add_distrib]

theorem point_beta_zero₅ {X : Ctx p} {M : Mod X} (z : Pt M) : z.β 0 = 0 := by simp [Pt.β, form]

theorem continuous_point_beta₂ {X : Ctx p} {M : Mod X} (z : Pt M) : Continuous z.β :=
  continuous_finsetSum _ fun j _ => continuous_const.mul
    ((AddMonoidHomClass.isometry_of_norm z.G.io z.G.io_norm).continuous.comp (continuous_form_right (z.c j)))

theorem transport_map_add_beta₅ {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)
    (x : z.G.CC) (b : M.B) : t.map (x + z.β b) = t.map x + z1.β (t.y.q b) := by
  have h : z1.G.io (chi p t.y.σ) * t.γ (z.β b) = z1.β (t.y.q b) := by
    simp only [Pt.β, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, t.lat.2.2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  unfold Tr.map
  rw [add_right_comm, map_add, mul_add, h]

theorem norm_transport_map_sub_step_le₂ {X : Ctx p} {M M' M1 M1' : Mod X} {z : Pt M} {z' : Pt M'} {z1 : Pt M1} {z1' : Pt M1'}
    (s : Step z z') (s1 : Step z1 z1') (t : Tr z z1) (t' : Tr z' z1') (hC : s.Compat s1 t t')
    (hσ : t'.y.σ = 1) (μ : ℝ) (hμ : 0 ≤ μ) (x' : z'.G.CC) (κ : z.G.CC) (hx : ‖x' - s.φ κ‖ ≤ μ)
    (hl : ∀ l, l ∉ Set.range s.ι → ‖z'.G.θ l * z'.G.io (t'.a l)‖ ≤ μ) :
    ‖t'.map x' - s1.φ (t.map κ)‖ ≤ μ := by
  classical
  obtain ⟨h1, -, -, h4, h5⟩ := hC
  have hσ0 : t.y.σ = 1 := h1.symm.trans hσ
  let f : Fin (M'.d + 1) → z'.G.CC := fun l => z'.G.θ l * z'.G.io (t'.a l)
  have hold : ∑ l, (if l ∈ Set.range s.ι then f l else 0) = s.φ (∑ j, z.G.θ j * z.G.io (t.a j)) := by
    rw [sum_eq_sum_embedding_of_eq_zero s.ι _ (fun l h => if_neg h), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos ⟨j, rfl⟩, map_mul, s.φ_θ, s.mapCompEmbedding, ← h5]
  have hsplit : ∑ l, f l = ∑ l, (if l ∈ Set.range s.ι then f l else 0) +
      ∑ l, (if l ∈ Set.range s.ι then 0 else f l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  have e : t'.map x' - s1.φ (t.map κ) =
      t'.γ ((x' - s.φ κ) + ∑ l, (if l ∈ Set.range s.ι then 0 else f l)) := by
    unfold Tr.map
    rw [hσ, hσ0, chi_map_one₂, map_one, map_one, one_mul, one_mul, ← h4, ← map_sub]
    congr 1
    show x' + ∑ l, f l - _ = _
    rw [hsplit, hold, map_add]
    ring
  rw [e, t'.γ_norm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun l _ => ?_
  split_ifs with h
  · simpa using hμ
  · exact hl l h

end
end AbsoluteGrothendieck.TransportRankOne.Pair
