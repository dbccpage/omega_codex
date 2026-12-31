import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.CuspLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureMarking X)
theorem loop_normalClosure_le (D : Subgroup X.Q) [D.Normal] (c : IsClosed (D : Set X.Q)) (h : M.x ∈ D) : Kx M.x ≤ D :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by simpa using h)) c
theorem exists_loop_pow_inv_mul_mem_open {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) (s) : ∃ j : ℕ, (M.x ^ j)⁻¹ * M.u s ∈ V := by
  obtain ⟨j, e⟩ := (PadicInt.denseRange_natCast (p := p)).exists_mem_open (s := {a | (M.u (.ofAdd a))⁻¹ * M.u s ∈ V})
    (o.preimage ((M.con.1.comp continuous_ofAdd).inv.mul continuous_const)) ⟨s.toAdd, by simp⟩
  exact ⟨j, by rwa [← map_pow, ← ofAdd_nsmul, nsmul_one]⟩
theorem conj_loop_line_mem_normalClosure (g : X.Q) (s : ℤ_[p]) : g * M.u (.ofAdd s) * g⁻¹ ∈ Kx M.x := (Subgroup.is_normal_topologicalClosure _).conj_mem _
  (PadicInt.denseRange_natCast.induction_on (p := fun s => M.u (.ofAdd s) ∈ Kx M.x) s ((Subgroup.isClosed_topologicalClosure _).preimage (M.con.1.comp continuous_ofAdd)) fun n => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow]
    exact (Kx M.x).pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton M.x))) n) g
theorem commutator_mem_of_loop_mem_closed_normal (D : Subgroup X.Q) [D.Normal] (c : IsClosed (D : Set X.Q)) (h : M.x ∈ D) (v y : X.Q) : v * y * v⁻¹ * y⁻¹ ∈ D := by
  have k (y : X.Q ⧸ D) (a : ∀ j, Commute y (M.z j)) (v : X.Q) : Commute y v := by
    simpa [Subgroup.mem_centralizer_iff, commute_iff_eq] using K.mem_closed_subgroup_of_frame_generators ((Subgroup.centralizer {y}).comap (QuotientGroup.mk' D)) ((Set.isClosed_centralizer _).preimage QuotientGroup.continuous_mk)
      (M.e.surjective.forall.2 fun j => by simpa [Subgroup.mem_centralizer_iff, commute_iff_eq] using a j) v
  have a : Commute (M.z (.inl 0) : X.Q ⧸ D) (M.z (.inr 0)) := by
    rw [← QuotientGroup.eq_one_iff, OnePunctureMarking.x, M.lop.1] at h
    simpa [rel, mul_inv_eq_iff_eq_mul, commute_iff_eq] using h
  have := k v (fun j => (k _ (fun i => by rcases i with i | i <;> rcases j with j | j <;> simp only [Subsingleton.elim i 0, Subsingleton.elim j 0, a, a.symm, Commute.refl]) v).symm) y
  rw [← QuotientGroup.eq_one_iff]
  simp [this.eq]
variable (an : LogarithmConvergenceBounds₂) {w : ℂ_[p]} {Θ : Fam p X.E} {T : X.F → X.F} (nt : IsNaturalTensorDerivation X.χ w Θ) (op : IsOperatorOfFamily Θ T)
include an nt op
theorem apply_cusp_line_eq_neg_weight_mul {O N : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) (n : IsOpen (N : Set X.Q)) {c} {f : X.F} (pf : IsKilledByIteratedDifferences O c f) (g : X.Q) (r : ℤ_[p]) (d : ℂ_[p])
    (h : ∀ v ∈ N, ∀ s : ℤ_[p], f (v * g * M.u (.ofAdd (s * r)) * (v * g)⁻¹) = (s : ℚ_[p]) • d) : T f (g * M.u (.ofAdd r) * g⁻¹) = -w * d := by
  obtain ⟨k, ρ, φ, tf, -, sp, -⟩ := ((an p X).2 O c o).2.2
  obtain ⟨x, rfl⟩ := sp f pf
  have := tensorDerivation_mulVec_pair_mem nt tf.1 (continuous_characterMatrixRep_inv X.con.2.1) ⟨⟨{y | ∀ v ∈ N, ∀ s : ℤ_[p], ntL φ y.1 (v * g * M.u (.ofAdd (s * r)) * (v * g)⁻¹) = (s : ℚ_[p]) • y.2 ()},
    fun a b v m s => by rw [Prod.fst_add, map_add, Pi.add_apply, a v m, b v m, ← smul_add]; rfl⟩, fun v m s => by simp⟩
    (fun l c d a v m s => (combination_comp_linearMap l c _).trans ((congrArg l (a v m s)).trans (map_smul l _ _)))
    ((eventually_rel_action_inv_of_diagonal (R := fun a b => b * a⁻¹ ∈ N) fun q => (show Continuous fun x : X.Q × X.Q => x.2 * x.1⁻¹ by fun_prop).continuousAt.preimage_mem_nhds (n.mem_nhds (by simp))).mono
      fun e a c d b v m s => (combination_rep_mulVec_apply tf e c _).trans (by
        have := b _ (N.mul_mem (a (v * g)) m) (X.χ e⁻¹ * s)
        rw [mul_assoc _ v, inv_mul_cancel_right, mul_assoc _ s, ← M.lop.2, ← map_mul, ← map_inv, ← map_mul] at this
        exact this.trans (by simp [bc_mulVec_apply, characterMatrixRep, mul_smul, smul_comm (s : ℚ_[p])]))) x (fun _ => d) h 1 N.one_mem 1
  rw [op _ ρ φ tf, show cb φ = ntL φ from rfl]
  simpa [mulVec, dotProduct, (tensorDerivation_characterMatrixRep nt X.con.2.1).2] using this
theorem apply_cusp_line_eq_neg_weight_mul_of_hom {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) {f : X.F} (h : IsZeroExtendedHom V f) (g : X.Q) (r : ℤ_[p]) (m : g * M.u (.ofAdd r) * g⁻¹ ∈ V) :
    T f (g * M.u (.ofAdd r) * g⁻¹) = -w * f (g * M.u (.ofAdd r) * g⁻¹) := apply_cusp_line_eq_neg_weight_mul M an nt op o o ⟨h.1, iteratedDifference_two_eq_zero_of_hom h⟩ g r _ fun v k s => by
  have h1 : f 1 = 0 := by simpa using h.2.2 1 V.one_mem 1 V.one_mem
  have c : Continuous fun s : ℤ_[p] => g * M.u (.ofAdd (s * r)) * g⁻¹ := ((M.con.1.comp (continuous_mul_const r)).const_mul g).mul_const _
  have a : g * M.u (.ofAdd (s * r)) * g⁻¹ ∈ V ∧ f (g * M.u (.ofAdd (s * r)) * g⁻¹) = (s : ℚ_[p]) • f (g * M.u (.ofAdd r) * g⁻¹) := by
    refine PadicInt.denseRange_natCast.induction_on s (((V.isClosed_of_isOpen o).preimage c).inter (isClosed_eq (h.1.comp c) (continuous_subtype_val.smul continuous_const))) fun n => ?_
    induction n with
    | zero => simp [h1]
    | succ n a =>
      rw [Nat.cast_succ, add_one_mul, ofAdd_add, map_mul, ← conj_mul, h.2.2 _ a.1 _ m, a.2]
      exact ⟨V.mul_mem a.1 m, by simp [add_smul]⟩
  have b := h.2.2 _ k _ (V.inv_mem k)
  rw [show v * g * M.u (.ofAdd (s * r)) * (v * g)⁻¹ = v * (g * M.u (.ofAdd (s * r)) * g⁻¹) * v⁻¹ by group, h.2.2 _ (V.mul_mem k a.1) _ (V.inv_mem k), h.2.2 _ k _ a.1, a.2]
  rw [mul_inv_cancel, h1] at b
  linear_combination -b
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
