import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.NodeValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LU
open MumfordTateTateForms (slotwiseTensorAction)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g M N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem Hur.prod {J : Type} (A : Finset J) {F : J → PS n ℂ} (h : ∀ i, Hur M N 1 (F i)) : Hur M N A.card (∏ i ∈ A, F i) := by
  induction A using Finset.induction_on with
  | empty => exact hurwitz_one
  | insert i A a ih => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, add_comm]; exact (h i).mul ih
theorem NodeJetData.exists_hurwitz_nodeSeries [NumberField K] {z : Φ.T} (D : NodeJetData Φ K z) {δ : ℕ} (e : TensorCoordinates₂ g δ K) : ∃ N ≠ 0, ∃ s, ∀ M t, Hur M (N ^ lb M) s (Cx.toC (D.f e t)) := by
  have ax : ∀ i, IsAlgebraic ℚ (e i : ℂ) := fun i => isAlgebraic_of_mem_finiteDimensional (e i).2
  obtain ⟨u, u0, hu⟩ := exists_common_denominator_of_isAlgebraic _ ax
  obtain ⟨B, hB⟩ := exists_common_bound_conjugates _ ax
  have := D.two
  let A := B + card (TensorIndex₃ g δ) + 1
  have z : D.N * (u * A) ≠ 0 := by positivity
  refine ⟨_, z, 2 * δ + 1 + 1, fun M t => ?_⟩
  have d : u * A ∣ (D.N * (u * A)) ^ lb M := (dvd_mul_left _ _).trans (dvd_pow_self _ (Nat.ne_of_gt (lb_pos M)))
  have l : A ≤ (D.N * (u * A)) ^ lb M := Nat.le_of_dvd (by positivity) ((dvd_mul_left _ _).trans d)
  have := Hur.sum (A := Finset.univ) (a := fun _ : TensorIndex₃ g δ => 1) (t := 1) (fun b _ => (Hur.prod Finset.univ fun i => (D.hur M (t i) (b i)).1.mono le_rfl
    (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _) (pow_ne_zero _ z)).mul (hurwitz_C (h_dvd (hu b) ((dvd_mul_right _ _).trans d)) fun σ =>
      (hB b σ).trans (Nat.cast_le.2 (le_trans (by omega) l)))) (by
    rw [Finset.sum_const, pow_one, abs_one, nsmul_one]; exact Nat.cast_le.2 (le_trans (by simp only [A, Finset.card_univ]; omega) l))
  simpa only [NodeJetData.f, slotwiseTensorAction, map_sum, map_mul, map_prod, MvPowerSeries.map_C, one_smul, Finset.card_univ, card_fin, IntermediateField.algebraMap_apply] using this

theorem Cx.exists_spanningNode [NumberField K] {A l k δ Ax} [Fact l.Prime] [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {z} (m : z ∈ c.Z) {e : TensorCoordinates₂ g δ ℤ}
    (h : Φ.Class l K z e) : ∃ s : c.NodeClassWithJet, s.z = z ∧ s.e = e := by
  obtain ⟨D⟩ := node_values_holds K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 z h.2.1
  let e' : TensorCoordinates₂ g δ K := fun t => ⟨_, h.2.2.1 t⟩
  obtain ⟨N, z0, s, H⟩ := D.exists_hurwitz_nodeSeries e'
  refine ⟨⟨z, m, e, h, D.y, tn (D.f e'), ⟨D.y_eq, fun α => ?_⟩, N, z0, s, fun M α => ?_⟩, rfl, rfl⟩ <;> unfold tn <;> split_ifs
  · exact D.dR δ e e' (fun _ => rfl) _
  · exact map_zero _
  · exact H _ _
  · exact fun β _ => by simp [isIntegral_zero]; positivity
theorem spanning_node_holds : SpanningClassesStatement := fun _ _ _ _ _ => .of_forall (by beta_reduce; intros; exact Cx.exists_spanningNode ‹_› ‹_›)

end TranscendenceDegreeOne.E
