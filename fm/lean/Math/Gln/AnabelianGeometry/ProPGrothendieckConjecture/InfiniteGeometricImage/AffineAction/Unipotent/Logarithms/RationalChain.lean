import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Layers.FormsOfLayer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.OneParameterSubgroups

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.F Submodule Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
theorem exists_rational_chain_flag_filtration : ForallGroupMultiplierLayer fun p _ Y G s _ _ U => ∀ (κ : ℂ_[p]) (β : ℚ_[p]) β', β' = algebraMap _ _ β → GeneratorWeightsBelowDegree G s U 2 (· = κ) → IsLastStepWeight G s U β' → ∃ (w : ℕ → Y.Q → ℂ_[p]) (Z W : ℕ → Submodule ℂ_[p] (Y.Q → ℂ_[p])) (m : ℕ), Z 0 = ⊥ ∧ W 0 = ⊥ ∧ (∀ l, l ∈ Z m ↔ IsZeroExtendedHom U l) ∧ w 0 ∈ Z 2 ∧ w 0 ∉ Z 1 ∧
    (∀ t ∈ G, lg t (w 0) ∈ W m) ∧ (∀ l, IsZeroExtendedHom U l → (∀ t ∈ G, lg t l = 0) → l ∈ Z 1) ∧ FiniteDimensional ℂ_[p] (Z m) ∧ ∀ j, (∀ y, w j y ∈ (algebraMap ℚ_[p] _).range) ∧ lg s (w j) = β' • w j + w (j + 1) ∧ w (j + 1) ∈ Z 1 ∧ w (m + j) = 0 ∧ Z j ≤ Z (j + 1) ∧ W j ≤ W (j + 1) ∧ Z j ≤ Z m ∧ W j ≤ Z m ∧
      (∀ l ∈ Z j, lg s l ∈ Z j) ∧ (∀ l ∈ Z (j + 1), ∀ t ∈ G, lg t l ∈ Z j) ∧ ∀ l ∈ W (j + 1), lg s l - (β' - κ) • l ∈ W j := by
  intro p _ Y G s q U a b c d e f g cr κ β β' hβ gc bt
  obtain ⟨h, x, -, sf, -⟩ := C.exists_surface_generators_dual_basis Y cr.1
  obtain ⟨φ, A, -, H⟩ := exists_layer_coordinates_Ly p Y G s q U a b c d e f g cr h x sf
  have P : ∀ v : Fin h ⊕ Fin h → ℂ_[p], v ≠ 0 → ∃ π : _ →+ Fin h ⊕ Fin h → ℂ_[p], π v ≠ 0 ∧ ∀ u, π (β' • u) = β' • π u ∧ (∀ k, π ((fun k => toLin' (bc (A k))) k u) = (fun k => toLin' (bc (A k))) k (π u)) ∧ ∀ y, lgF φ (π u) y ∈ (algebraMap ℚ_[p] _).range := fun v n => by
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨τ, t⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℚ_[p] (v i)).1 n)
    refine ⟨((Algebra.linearMap ℚ_[p] ℂ_[p] ∘ₗ τ).compLeft _).toAddMonoidHom, fun o => t (by simpa using congrFun o i), fun u => ⟨by simp [hβ], fun k => funext fun i => ?_, fun y => ?_⟩⟩
    · simp [bc, mulVec, dotProduct, ← Algebra.smul_def, -Fintype.sum_sum_type]
    rw [lgF, Fintype.linearCombination_apply, Finset.sum_apply]
    exact sum_mem fun i _ => mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩
  generalize (fun k => toLin' (bc (A k))) = L at H P
  generalize lgF (C := ℂ_[p]) φ = Φ at H P
  obtain ⟨J, j1, j2⟩ := H.gc gc
  obtain ⟨r, z⟩ := H.nl
  obtain ⟨-, -, N, n1, v, v1, -, v2, v3, v4, -⟩ := exists_weight_vector_apply_eigenvector j2 bracket_span_le_span_sq z (H.bt.1 bt)
  obtain ⟨t, t1, t2⟩ : ∃ t ∈ G, L t v ≠ 0 := by by_contra! o; exact v2 (H.z1.2 (fun t m => by rw [H.lk t m, o t m, map_zero]) N ((pow_one (kU G L)).ge n1))
  obtain ⟨π, p1, p2⟩ := P _ t2
  have pz : ∀ n u, killedByPow (kU G L) n u → killedByPow (kU G L) n (π u) := fun n u o => killedByPow_iff_forall_word.2 fun w e => ((show ∀ w : List G, (w.map fun k : G => L k).prod (π u) = π ((w.map fun k : G => L k).prod u) from fun w => w.rec rfl fun k w i => by rw [List.map_cons, List.prod_cons, End.mul_apply, i, End.mul_apply, (p2 _).2.1]) w).trans (by rw [killedByPow_iff_forall_word.1 o w e, map_zero])
  have pt : ∀ j : ℕ, ((L s - β' • 1) ^ j) (π v) = π (((L s - β' • 1) ^ j) v) := fun j => j.rec rfl fun j i => by simp [pow_succ', i, (p2 _).1, (p2 _).2.1]
  have st : ∀ n u, killedByPow (kU G L) n u → killedByPow (kU G L) n (L s u) := fun n u o A a => by simpa [kaA, o A a] using o _ (adjoint_mem_pow j2 bracket_span_le_span_sq n A a)
  obtain ⟨m, v1⟩ := (End.mem_maxGenEigenspace ..).1 v1
  have v0 : π v ∈ End.maxGenEigenspace (L s) β' := (End.mem_maxGenEigenspace ..).2 ⟨m, by rw [pt, v1, map_zero]⟩
  let Z := fun n => (⨅ A ∈ kU G L ^ n, LinearMap.ker A).map Φ
  have mz : ∀ n u, Φ u ∈ Z n ↔ killedByPow (kU G L) n u := fun n u => H.inj.mem_set_image.trans (by simp [killedByPow])
  have zz : ∀ {n} {R : _ → Prop}, (∀ u, killedByPow (kU G L) n u → R (Φ u)) → ∀ l ∈ Z n, R l := fun o l i => by obtain ⟨u, -, rfl⟩ := id i; exact o u ((mz ..).1 i)
  obtain ⟨M, m1, m2, m3⟩ : ∃ M, r ≤ M ∧ m ≤ M ∧ finrank ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]) ≤ M := ⟨r + m + finrank ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]), by omega, by omega, by omega⟩
  have zm : ∀ u, Φ u ∈ Z M := fun u => (mz ..).2 (Nat.le_induction (fun A a => by simp [show A = 0 from z.le a]) (fun _ _ => killedByPow_succ) M m1)
  refine ⟨fun j => Φ (((L s - β' • 1) ^ j) (π v)), Z, fun j => (LinearMap.ker ((L s - (β' - κ) • 1) ^ j)).map Φ, M, eq_bot_iff.2 (zz fun u o => H.z.2 (o 1 (one_le.1 (pow_zero _).ge))), by simp [End.one_eq_id], fun l => ⟨zz (fun u _ => (H.ho _).2 ⟨u, rfl⟩) l, fun o => ((H.ho l).1 o).elim fun u e => e ▸ zm u⟩,
    (mz ..).2 (pz _ _ v3), fun o => p1 (((p2 v).2.1 t).trans ((mz ..).1 o _ ((pow_one (kU G L)).ge (subset_span ⟨t, t1, rfl⟩)))), fun t o => ⟨_, ?_, (H.lk t o _).symm⟩, fun l o i => ((H.ho l).1 o).elim fun u e => e ▸ (mz ..).2 (H.z1.2 (e ▸ i)), inferInstance, fun j =>
    ⟨fun y => Set.mem_of_eq_of_mem (congrArg (Φ · y) (pt j)) ((p2 _).2.2 y), by simp [H.ls, pow_succ'], (mz ..).2 (j.rec (pt _ ▸ pz _ _ v4) fun j i A a => by rw [pow_succ']; simp [i A a, st _ _ i A a]), by simp [pt, End.pow_map_zero_of_le (m2.trans (M.le_add_right j)) v1], zz fun u o => (mz ..).2 (killedByPow_succ o),
      map_mono fun u o => End.pow_map_zero_of_le j.le_succ o, zz fun u _ => zm u, map_le_iff_le_comap.2 fun u _ => zm u, zz fun u o => H.ls u ▸ (mz ..).2 (st _ _ o), zz fun u o t i => H.lk t i u ▸ (mz ..).2 (killedByPow_apply_of_succ (subset_span ⟨t, i, rfl⟩) o), by
      rintro _ ⟨u, o, rfl⟩; exact ⟨(L s - (β' - κ) • 1) u, by rwa [pow_succ] at o, by simp [H.ls]⟩⟩⟩
  obtain ⟨B, b1, D, d1, o⟩ := mem_sup.1 (le_sup_sq_of_weight_vectors_mem j2 bracket_span_le_span_sq (I := comap (LinearMap.applyₗ (π v)) (End.maxGenEigenspace (L s) (β' - κ))) (fun k i N _ u => apply_mem_maxGenEigenspace_sub (j1 k i ▸ u) v0) (subset_span ⟨t, o, rfl⟩))
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank, mem_comap, End.mem_genEigenspace_nat] at b1
  exact End.pow_map_zero_of_le m3 (by rwa [← o, pow_zero, End.one_apply, LinearMap.add_apply, pz _ _ v3 D d1, add_zero])
end ProPGrothendieck.SO.A.U
