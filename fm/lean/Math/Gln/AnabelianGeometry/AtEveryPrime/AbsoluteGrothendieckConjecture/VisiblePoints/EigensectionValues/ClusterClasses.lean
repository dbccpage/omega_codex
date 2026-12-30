import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ClusterClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.ClassClusters

namespace AbsoluteGrothendieck.W80.Span
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem exists_near_span_cluster_class_values_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (s : StepAtEveryPrime z z') {μ C δ ε : ℝ} (hF : s.Fine μ C)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) {κ : z.G.CC} (hκ : z.Cl κ)
    (a0 a : Fin M'.R → z'.G.CC) (hδ : δ ≤ ε) (hl : ∀ b, ‖z'.β b - s.φ (z.β (s.π b))‖ ≤ δ)
    (hest : ∀ l v0 v : Fin M'.R → z'.G.CC, (∀ r, ‖l r - s.φ (z.β (s.π (M'.ab (M'.b r))))‖ ≤ δ) →
      (∀ r, ‖v0 r - a0 r‖ ≤ δ) → (∀ r, ‖v r - a r‖ ≤ δ) → ∑ r, v0 r * l r ≠ 0 ∧
      ∀ r, ‖(v - ((∑ r, v r * l r) / ∑ r, v0 r * l r) • v0) r - a r‖ ≤ ε)
    (h1 : ∀ x1 w1, Split p z'.β z'.T x1 w1 → ∃ v ∈ Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
      ∃ j, IsNearModLattice (fun b => s.φ (z.β (s.π b))) μ (s.φ κ) (x1 j) ∧ v = ev0 (w1 j)}, ∀ r, ‖v r - a r‖ ≤ δ)
    (h0 : IsNearModLattice (fun b => s.φ (z.β (s.π b))) μ (s.φ κ) 0 → ∀ x1 w1, Split p z'.β z'.T x1 w1 →
      ∃ v ∈ Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
      ∃ j, IsNearModLattice (fun b => s.φ (z.β (s.π b))) μ (s.φ κ) (x1 j) ∧ v = ev0 (w1 j)}, ∀ r, ‖v r - a0 r‖ ≤ δ) :
    ∃ v ∈ Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC | ∃ x', s.Clu x' κ ∧ ∃ w' ∈ z'.K x', v = ev0 w'},
      ∀ r, ‖v r - a r‖ ≤ ε := by
  classical
  obtain ⟨x1, w1, i1, hE1, hx1, h10, h11⟩ := (hC X M' z').1
  have d1 := st_dim hE1 h10 h11
  have cl1 : ∀ i, i ≠ i1 → z'.Cl (x1 i) := fun i hi => by
    unfold PtAtEveryPrime.Cl PtAtEveryPrime.m PtAtEveryPrime.K
    rw [(d1 _).1]
    exact Finset.card_pos.mpr ⟨i, by simpa [hi] using et_refl_atEveryPrime z' _⟩
  have hle : Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
      ∃ j, (j ≠ i1 ∧ IsNearModLattice (fun b => s.φ (z.β (s.π b))) μ (s.φ κ) (x1 j)) ∧ v = ev0 (w1 j)} ≤
      Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC | ∃ x', s.Clu x' κ ∧ ∃ w' ∈ z'.K x', v = ev0 w'} := by
    refine Submodule.span_mono ?_
    rintro v ⟨j, ⟨hj, hn⟩, rfl⟩
    exact ⟨x1 j, (cluster_iff_near₃_atEveryPrime s hC hF.2.1 hr (hF.2.2.2.1 _ (cl1 j hj)) hκ).mpr hn, w1 j,
      Submodule.subset_span ⟨hE1.1.2.2.1 j, h11 j hj⟩, rfl⟩
  obtain ⟨v, hv, hv'⟩ := h1 x1 w1 hE1.1
  by_cases hn : IsNearModLattice (fun b => s.φ (z.β (s.π b))) μ (s.φ κ) (x1 i1)
  · obtain ⟨v0, hv0, hv0'⟩ := h0 (hx1 ▸ hn) x1 w1 hE1.1
    obtain ⟨b1, b2⟩ := hest (fun r => z'.β (M'.ab (M'.b r))) v0 v (fun r => hl _) hv0' hv'
    refine ⟨_, hle ?_, b2⟩
    have h2 := sub_component_mem_span_erase (fun j => IsNearModLattice (fun b => s.φ (z.β (s.π b))) μ (s.φ κ) (x1 j)) (fun j => ev0 (w1 j)) i1
      (fun r => z'.β (M'.ab (M'.b r))) (by rw [← st_lam z'.β (fun r => M'.ab (M'.b r)), h10]; simp)
      (fun j hj => by rw [← st_lam z'.β (fun r => M'.ab (M'.b r)), h11 j hj, map_zero])
      (Submodule.sub_mem _ hv (Submodule.smul_mem _ ((∑ r, v r * z'.β (M'.ab (M'.b r))) /
        ∑ r, v0 r * z'.β (M'.ab (M'.b r))) hv0))
    have h3 : ∑ r, (v - ((∑ r, v r * z'.β (M'.ab (M'.b r))) / ∑ r, v0 r * z'.β (M'.ab (M'.b r))) • v0) r *
        z'.β (M'.ab (M'.b r)) = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum]
      rw [div_mul_cancel₀ _ b1, sub_self]
    rw [h3, zero_smul, sub_zero] at h2
    exact h2
  · refine ⟨v, hle (Submodule.span_mono ?_ hv), fun r => (hv' r).trans hδ⟩
    rintro u ⟨j, hj, rfl⟩
    exact ⟨j, ⟨fun e => hn (e ▸ hj), hj⟩, rfl⟩

end

end AbsoluteGrothendieck.W80.Span
