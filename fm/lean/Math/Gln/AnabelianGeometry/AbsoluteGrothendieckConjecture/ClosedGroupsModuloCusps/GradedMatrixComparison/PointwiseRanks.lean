import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.SplittingIndependence

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W72.U AbsoluteGrothendieck.W72.Step
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R f : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
variable {T T0 T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)} {d : Fin R → PowerSeries CC}
  {w : Fin f → Fin R → PowerSeries CC} {F F0 : Subfield CC}

theorem cm_lam (hd : ∀ r, PowerSeries.constantCoeff (d r) = 0) (u : Fin R → PowerSeries CC) :
    (fun r => PowerSeries.coeff 1 (d r)) ⬝ᵥ ev0 u = PowerSeries.coeff 1 (d ⬝ᵥ u) := by
  simp only [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [hd, ev0]

theorem cm_notin (hd : ∀ r, PowerSeries.constantCoeff (d r) = 0) (hdw : ∀ k, d ⬝ᵥ w k = 0)
    {L : Matrix (Fin R) (Fin R) CC} (hL : ∀ u, L *ᵥ u = 0 → u ∈ Submodule.span CC (Set.range fun k => ev0 (w k)))
    {v : Fin R → Fin R → PowerSeries CC} {i0 : Fin R} (h0 : d ⬝ᵥ v i0 = PowerSeries.X)
    (h1 : ∀ i, i ≠ i0 → d ⬝ᵥ v i = 0) (Q : Fin R → Prop) :
    L *ᵥ ev0 (v i0) ∉ Submodule.span CC {u | ∃ i, (i ≠ i0 ∧ Q i) ∧ u = L *ᵥ ev0 (v i)} := by
  intro hm
  have e : {u | ∃ i, (i ≠ i0 ∧ Q i) ∧ u = L *ᵥ ev0 (v i)} =
      L.mulVecLin '' {u | ∃ i, (i ≠ i0 ∧ Q i) ∧ u = ev0 (v i)} := by
    ext u
    exact ⟨fun ⟨i, a, b⟩ => ⟨_, ⟨i, a, rfl⟩, b.symm⟩, fun ⟨_, ⟨i, a, b⟩, c⟩ => ⟨i, a, by rw [← c, b]; rfl⟩⟩
  rw [e, ← Submodule.map_span] at hm
  obtain ⟨u, hu, e2⟩ := hm
  have h2 := hL (ev0 (v i0) - u) (by rw [Matrix.mulVec_sub, sub_eq_zero]; exact e2.symm)
  have k : ∀ (S : Set (Fin R → CC)), (∀ z ∈ S, (fun r => PowerSeries.coeff 1 (d r)) ⬝ᵥ z = 0) →
      ∀ z ∈ Submodule.span CC S, (fun r => PowerSeries.coeff 1 (d r)) ⬝ᵥ z = 0 := fun S hS z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz => exact hS z hz
    | zero => simp
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  have h3 := k _ (by rintro _ ⟨i, hi, rfl⟩; rw [cm_lam hd, h1 i hi.1, map_zero]) u hu
  have h4 := k _ (by rintro _ ⟨i, rfl⟩; rw [cm_lam hd, hdw, map_zero]) _ h2
  rw [dotProduct_sub, h3, cm_lam hd, h0] at h4
  simp at h4

variable (hF : FunAuxiliaryStatement p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : Lin io β)
include hF hio hβ

open Classical in
theorem cm_pt (hP : IsGradedKernelProjector F β T d w T' e) (hdw : ∀ k, d ⬝ᵥ w k = 0)
    (hG : Grd F0 β T d (Submodule.span (PowerSeries CC) (Set.range w)) T0) {x : Fin R → CC}
    {v : Fin R → Fin R → PowerSeries CC} (hE : EigBasis p β T0 x v) :
    ∃ (x' : Fin R → CC) (v' : Fin R → Fin R → PowerSeries CC), Split p β T' x' v' ∧
      ∀ P : CC → Prop, (∀ y y', Eqv β y y' → P y → P y') →
      (Finset.univ.filter fun i => P (x i)).card = (Finset.univ.filter fun i => P (x' i)).card ∧
      ∀ L : Matrix (Fin R) (Fin R) CC, (∀ r, PowerSeries.constantCoeff (d r) = 0) → (∀ k, L *ᵥ ev0 (w k) = 0) →
        (∀ u, L *ᵥ u = 0 → u ∈ Submodule.span CC (Set.range fun k => ev0 (w k))) →
        Module.finrank CC (Submodule.span CC {u : Fin R → CC | ∃ i, P (x i) ∧ u = L *ᵥ ev0 (v i)}) =
        Module.finrank CC (Submodule.span CC {u : Fin R → CC | ∃ i, P (x' i) ∧ u = L *ᵥ ev0 (v' i)}) := by
  obtain ⟨x', v1, v', i0, hE1, hS, a0, a1, a2⟩ := cm_split hF hio hβ hP hdw hG
  refine ⟨x', v', hS, fun P hP' => ⟨(cm_two hF hio hβ hE hE1 P hP' 0).1, fun L hd hL hL' => ?_⟩⟩
  refine (le_antisymm (cm_two hF hio hβ hE hE1 P hP' L).2 (cm_two hF hio hβ hE1 hE P hP' L).2).trans ?_
  have b1 : ∀ i, i ≠ i0 → L *ᵥ ev0 (v' i) = L *ᵥ ev0 (v1 i) := fun i hi => by
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (a2 i hi).2
    have : ev0 (v' i) = ev0 (v1 i) + ∑ k, PowerSeries.constantCoeff (b k) • ev0 (w k) := by
      funext r
      have := congrArg PowerSeries.constantCoeff (congrFun hb r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.sub_apply, map_sub] at this
      simp only [ev0, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this]
      ring
    simp only [this, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, hL, smul_zero, Finset.sum_const_zero,
      add_zero]
  have b2 : ∀ i, i ≠ i0 → d ⬝ᵥ v' i = 0 := fun i hi => by
    have := dotProduct_eq_zero_of_mem_saturation_span hdw (cm_sat (a2 i hi).2)
    rwa [dotProduct_sub, (a2 i hi).1, sub_zero] at this
  have b3 : {u | ∃ i, (i ≠ i0 ∧ P (x' i)) ∧ u = L *ᵥ ev0 (v' i)} =
      {u | ∃ i, (i ≠ i0 ∧ P (x' i)) ∧ u = L *ᵥ ev0 (v1 i)} :=
    Set.ext fun u => exists_congr fun i => and_congr_right fun hi => by rw [b1 i hi.1]
  have r1 := st_rk_le (fun i => P (x' i)) i0 fun i => L *ᵥ ev0 (v1 i)
  have r2 := st_rk_le (fun i => P (x' i)) i0 fun i => L *ᵥ ev0 (v' i)
  have r3 := st_rk_ge (fun i => P (x' i)) i0 (fun i => L *ᵥ ev0 (v1 i))
    (cm_notin hd hdw hL' a0 (fun i hi => (a2 i hi).1) _)
  have r4 := st_rk_ge (fun i => P (x' i)) i0 (fun i => L *ᵥ ev0 (v' i)) (cm_notin hd hdw hL' a1 b2 _)
  rw [b3] at r2 r4
  exact le_antisymm (r1.trans r4) (r2.trans r3)

theorem cm_val {ψ : AddChar (Fin h → ℤ_[p]) CC} (hψ : Tors β ψ) :
    ∃ v : holSeriesSubring hF hio hβ →+* CC, ∀ k, v k = val β ψ k := by
  obtain ⟨-, -, v1, v2, -⟩ := (hF CC io h β hio hβ).2.1 ψ hψ
  exact ⟨⟨⟨⟨fun k => val β ψ k, by simpa using v2 1⟩, fun a b => (v1 _ _ a.2 b.2).2⟩, by simpa using v2 0,
    fun a b => (v1 _ _ a.2 b.2).1⟩, fun _ => rfl⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
