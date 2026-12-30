import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (r1_cm)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem markSys_of_onePunctureMarking (M : OnePunctureFrame X) : CuspedSurfaceGroupWeights.MarkSys p (M.z ∘ .inl) (M.z ∘ .inr) fun _ : Fin 1 => M.x⁻¹ := by
  have w : ∀ {G : Type} [Group G] (a b : Fin M.C.g → G) (ξ : Fin 1 → G), CuspedSurfaceGroupWeights.rel a b ξ = rel a b * ξ 0 := fun a b ξ => by simp [CuspedSurfaceGroupWeights.rel, rel]
  refine ⟨le_rfl, by have := M.C.sf.1; omega, by rw [w]; exact mul_inv_eq_one.2 M.lop.1.symm, fun P _ _ h a b ξ r => ?_⟩
  refine (existsUnique_congr fun t => and_congr_right' ?_).1 (X.fr P h (Sum.elim a b ∘ M.e.symm))
  rw [Equiv.eq_comp_symm, funext_iff, Sum.forall, ← and_assoc]
  refine (and_iff_left_of_imp fun u c => ?_).symm
  rw [Subsingleton.elim c 0, map_inv, inv_eq_iff_mul_eq_one, ← r, w, OnePunctureFrame.x, M.lop.1, ← show _ = a from funext u.1, ← show _ = b from funext u.2]
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
theorem exists_derivation_vanishing_same_trace {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} {D} (f : IsIntegralFamily₂ ρ) (e : IsFamilyDerivation ρ D) {x U} (u : D x⁻¹ = U * ρ x⁻¹ - ρ x⁻¹ * U) :
    ∃ D', IsFamilyDerivation ρ D' ∧ D' x = 0 ∧ ∀ y, (D' y).trace = (D y).trace := by
  obtain ⟨D', h⟩ : ∃ D' : X.Q → _, ∀ q, D' q = D q - (U * ρ q - ρ q * U) := ⟨_, fun _ => rfl⟩
  have m : ∀ x y, D' (x * y) = D' x * ρ y + ρ x * D' y := fun x y => by simp only [h, e.2, map_mul]; noncomm_ring
  refine ⟨D', ⟨fun k l I => ?_, m⟩, ?_, fun y => by simp [h, trace_mul_comm U]⟩
  · simp only [h]
    exact (e.1 k l I).sub ((r1_cm (a := fun _ => U) (b := ρ) (fun _ _ _ => continuous_const) (fun k l I => (f k l I).1) k l I).sub
      (r1_cm (a := ρ) (b := fun _ => U) (fun k l I => (f k l I).1) (fun _ _ _ => continuous_const) k l I))
  have a := m (x * x⁻¹) x
  rw [m x, h x⁻¹, u] at a
  simpa [mul_assoc, ← map_mul] using a
theorem markings_GV_of_GW (gw : MarkedInducedFamilyExists) : InducedFamilyExists := by
  intro p _ X M O y o
  have c : ProcyclicUniformWeights.Cyc M.x⁻¹ ≤ M.u.range := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (inv_mem ⟨_, rfl⟩)) (isCompact_range M.con.1).isClosed
  obtain ⟨d, k, ρ, D, f, s, e, u, t⟩ := gw p X _ _ _ _ _ O y (markSys_of_onePunctureMarking M) fun q _ m => o q _ (let ⟨_, m⟩ := Set.mem_iUnion.1 m; c m)
  obtain ⟨D', a, b, h⟩ := exists_derivation_vanishing_same_trace f e (u 0).choose_spec
  exact ⟨d, k, ρ, D', f, s, a, b, h y ▸ t⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
