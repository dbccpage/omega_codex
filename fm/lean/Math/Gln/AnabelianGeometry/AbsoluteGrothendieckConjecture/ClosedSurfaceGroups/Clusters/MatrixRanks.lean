import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.RankBaseChange

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Clusters₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Step Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
variable {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {δ : Fin R → Fin h → ℤ_[p]}
  {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC} {i0 : Fin R}

theorem cl_notin (L : Matrix (Fin R) (Fin R) CC) (hL : ∀ v, L.mulVec v = 0 → ∑ r, v r * β (δ r) = 0)
    (h0 : dd β δ (w i0) = PowerSeries.X) (h1 : ∀ i, i ≠ i0 → dd β δ (w i) = 0) (Q : Fin R → Prop)
    (hQ : ∀ i, Q i → i ≠ i0) :
    L.mulVec (ev0 (w i0)) ∉ Submodule.span CC {v | ∃ i, Q i ∧ v = L.mulVec (ev0 (w i))} := by
  intro hm
  have e : {v | ∃ i, Q i ∧ v = L.mulVec (ev0 (w i))} = L.mulVecLin '' {v | ∃ i, Q i ∧ v = ev0 (w i)} := by
    ext v
    exact ⟨fun ⟨i, a, b⟩ => ⟨_, ⟨i, a, rfl⟩, b.symm⟩, fun ⟨_, ⟨i, a, b⟩, c⟩ => ⟨i, a, by rw [← c, b]; rfl⟩⟩
  rw [e, ← Submodule.map_span] at hm
  obtain ⟨u, hu, e2⟩ := hm
  have h2 := hL (ev0 (w i0) - u) (by rw [Matrix.mulVec_sub, sub_eq_zero]; exact e2.symm)
  have h3 : ∑ r, u r * β (δ r) = 0 := by
    clear h2 e2
    induction hu using Submodule.span_induction with
    | mem v hv => obtain ⟨i, hi, rfl⟩ := hv; rw [← st_lam, h1 i (hQ i hi), map_zero]
    | zero => simp
    | add u v _ _ hu hv => simp [add_mul, Finset.sum_add_distrib, hu, hv]
    | smul c v _ hv => simp [mul_assoc, ← Finset.mul_sum, hv]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h3, sub_zero] at h2
  rw [← st_lam, h0] at h2
  simp at h2

open Classical in
theorem cl_dim (L : Matrix (Fin R) (Fin R) CC) (hE : EigBasis p β T x w) (h0 : dd β δ (w i0) = PowerSeries.X)
    (h1 : ∀ i, i ≠ i0 → dd β δ (w i) = 0) (y : CC) :
    Module.finrank CC (KK β T δ y) = (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) y).card ∧
    Module.finrank CC (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedEigensectionsKilledAtZero p β T δ L y) +
      Module.finrank CC (Submodule.span CC {v | ∃ i, (i ≠ i0 ∧ Eqv β (x i) y) ∧ v = L.mulVec (ev0 (w i))}) =
      (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) y).card := by
  set S := (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv β (x i) y) with hS
  have hK := eq_span_exp_smul_of_eqv hE h0 h1 y
  have a1 : Module.finrank CC (KK β T δ y) = S.card := by
    have hl := (linearIndependent_exp_smul hE.2.1 fun i => y - x i).comp (Subtype.val : S → Fin R) Subtype.val_injective
    rw [hK, Set.image_eq_range]
    exact (finrank_span_eq_card hl).trans (Fintype.card_coe S)
  refine ⟨a1, ?_⟩
  haveI : FiniteDimensional CC (KK β T δ y) := by
    rw [hK]; exact FiniteDimensional.span_of_finite _ ((Finset.finite_toSet _).image _)
  have a2 := LinearMap.finrank_range_add_finrank_ker ((L.mulVecLin ∘ₗ st_ev).domRestrict (KK β T δ y))
  have a3 : LinearMap.range ((L.mulVecLin ∘ₗ st_ev).domRestrict (KK β T δ y)) =
      Submodule.span CC {v | ∃ i, (i ≠ i0 ∧ Eqv β (x i) y) ∧ v = L.mulVec (ev0 (w i))} := by
    rw [LinearMap.range_domRestrict, hK, Submodule.map_span, Set.image_image]
    congr 1
    have : ∀ i, st_ev (es (y - x i) • w i) = ev0 (w i) := fun i => by
      ext r; simp [st_ev, ev0, constantCoeff_expSeries_scaled]
    ext v; simp [this, eq_comm, hS]
  have a4 : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedEigensectionsKilledAtZero p β T δ L y =
      (LinearMap.ker ((L.mulVecLin ∘ₗ st_ev).domRestrict (KK β T δ y))).map (KK β T δ y).subtype := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro v ⟨hv, hv0⟩
      exact ⟨⟨v, hv⟩, hv0, rfl⟩
    · rintro v ⟨u, hu, rfl⟩
      exact Submodule.subset_span ⟨u.2, LinearMap.mem_ker.mp hu⟩
  rw [a4, Submodule.finrank_map_subtype_eq, ← a3, add_comm, a2, a1]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Clusters₂
