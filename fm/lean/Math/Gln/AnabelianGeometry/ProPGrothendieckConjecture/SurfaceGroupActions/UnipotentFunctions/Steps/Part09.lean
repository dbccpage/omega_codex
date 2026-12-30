import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (triangular_matrix_identities triangular_mul_entries s3O s3_X mk_cl mk_c0)
variable {p : ℕ} [Fact p.Prime] {V σ : Type}
theorem coeff_single_add_X_mul₂ (i : σ) (s : PS p σ) (I) : (X i * s : PS p σ) (Finsupp.single i 1 + I) = s I := (coeff_add_monomial_mul _ _ _ _).trans (one_mul _)
variable [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [Fintype σ] [DecidableEq σ] [Nontrivial σ]
theorem exists_integral_cocycle_dual_generator (rv : familiesFromGeneratorsStatement) {z : σ → V} (hP : ProP p V) (sf : IsFreeProPOn₄ p z) (j : σ) :
    ∃ (ch : V →* PS p σ) (c : V → PS p σ), ((∀ i, ch (z i) = 1 + X i) ∧ ∀ I, (Continuous fun v => ch v I) ∧ ∀ v, ‖ch v I‖ ≤ 1 ∧ ch v 0 = 1) ∧
      (∀ x y, c (x * y) = c x + ch x * c y) ∧ (∀ I, (Continuous fun v => c v I) ∧ ∀ v, ‖c v I‖ ≤ 1) ∧ ∀ k, c (z k) = if k = j then 1 else 0 := by
  obtain ⟨ρ, r1, r2⟩ := rv p V σ z hP sf σ (Fin 2) (fun i => !![1 + X i, if i = j then X j else 0; 0, 1]) fun i k l I => by
    rw [(triangular_matrix_identities _ 0 _ 0).2.2]
    refine ⟨(show _ ∈ s3O p σ from ?_) I, mk_c0 ?_⟩ <;> fin_cases k <;> fin_cases l <;> split_ifs <;> simp [s3_X, add_mem]
  replace r2 : ∀ i, ρ (z i) = _ := congrFun r2
  have t : ∀ v, ρ v 1 0 = 0 ∧ ρ v 1 1 = 1 := mem_closed_submonoid_of_generators₂ hP sf ⟨⟨{v | ρ v 1 0 = 0 ∧ ρ v 1 1 = 1}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (triangular_mul_entries _ _ t).2.2 s⟩, by simp⟩
    ((mk_cl (fun I => (r1 1 0 I).1) fun _ => continuous_const).inter (mk_cl (fun I => (r1 1 1 I).1) fun _ => continuous_const)) fun i => show _ ∧ _ by simp [r2]
  have c : ∀ v k l, constantCoeff (ρ v k l) = constantCoeff ((1 : Matrix _ _ (PS p _)) k l) := fun v k l => sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((r1 k l 0).2 v).2)
  obtain ⟨ch, h⟩ : ∃ ch : V →* PS p _, ∀ v, ch v = ρ v 0 0 := ⟨⟨⟨(ρ · 0 0), by simp⟩, fun x y => by simp only [map_mul]; exact (triangular_mul_entries _ _ (t y)).1⟩, fun _ => rfl⟩
  have m : ∀ x y, ρ (x * y) 0 1 = ρ x 0 1 + ρ x 0 0 * ρ y 0 1 := fun x y => by rw [map_mul]; exact (triangular_mul_entries _ _ (t y)).2.1
  choose d e using show ∀ v, X j ∣ ρ v 0 1 from mem_closed_submonoid_of_generators₂ hP sf ⟨⟨{v | X j ∣ ρ v 0 1}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, m]; exact dvd_add s (Dvd.dvd.mul_left t _)⟩, by simp⟩ (by
      show IsClosed {v | X j ∣ ρ v 0 1}
      simp only [X_dvd_iff, Set.ofPred_forall]
      exact isClosed_iInter fun I => isClosed_iInter fun _ => isClosed_eq (r1 0 1 I).1 continuous_const) fun i => show X j ∣ ρ (z i) 0 1 by rw [r2]; split_ifs <;> simp
  have k : ∀ {a b : PS p σ}, X j * a = X j * b → a = b := fun o => funext fun I => (coeff_single_add_X_mul₂ j _ I).symm.trans ((congrFun o _).trans (coeff_single_add_X_mul₂ j _ I))
  refine ⟨ch, d, ?_, fun x y => k (by rw [← e, m, e, e, h]; ring), fun I => ?_, fun i => k (by rw [← e, r2]; simp)⟩
  · simp only [h]
    exact ⟨fun i => by simp [r2], fun I => ⟨(r1 0 0 I).1, fun v => ⟨((r1 0 0 I).2 v).1, (c v 0 0).trans (by simp)⟩⟩⟩
  · simp only [fun v => (coeff_single_add_X_mul₂ j (d v) I).symm, ← e]
    exact ⟨(r1 0 1 _).1, fun v => ((r1 0 1 _).2 v).1⟩
theorem unipotent_step_of_familiesFromGenerators (rv : familiesFromGeneratorsStatement) : mUC := by
  intro p _ V σ _ _ _ _ _ _ _ _ _ z hP sf
  obtain ⟨ch, -, ⟨h1, h2⟩, -⟩ := exists_integral_cocycle_dual_generator rv hP sf (Classical.arbitrary σ)
  choose ch' c k1 k2 using exists_integral_cocycle_dual_generator rv hP sf
  exact ⟨ch, c, h1, h2, fun i => (show ch' i = ch from MonoidHom.ext (mem_closed_submonoid_of_generators₂ hP sf ((ch' i).eqLocusM ch)
    (mk_cl (fun I => ((k1 i).2 I).1) fun I => (h2 I).1) fun k => ((k1 i).1 k).trans (h1 k).symm)) ▸ k2 i⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
