import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X)
theorem quotientMap_loop_eq_one : M.q M.x = 1 := by
  rw [OnePunctureFrame.x, M.lop.1, ProSigmaSurfaceGroups.map_surfaceRel]
  exact (congrArg (fun z : M.C.I → _ => rel (z ∘ .inl) (z ∘ .inr)) M.cap.1).trans M.C.sf.2.1
theorem quotientMap_closed_surface_surjective : Function.Surjective M.q := SurfaceGroupOuterActions.mem_of_isClosed_of_generators_mem₄ M.q.range (isCompact_range M.con.2.1).isClosed fun i => ⟨_, congrFun M.cap.1 i⟩
theorem ker_quotientMap_le_of_loop_mem (D : Subgroup X.Q) [D.Normal] (c : IsClosed (D : Set X.Q)) (h : M.x ∈ D) : M.q.ker ≤ D := fun y k => by
  by_contra hy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun n => y * n) ⁻¹' (D : Set X.Q)ᶜ)
    (c.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using hy)
  have := N.isNormal'
  have o : IsOpen (D ⊔ N.toSubgroup : Subgroup X.Q).carrier := Subgroup.isOpen_mono le_sup_right N.isOpen
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := QuotientGroup.discreteTopology o
  have g : IsPGroup p (X.Q ⧸ (D ⊔ N.toSubgroup)) := let ⟨_, e⟩ := X.pro _ o inferInstance; .of_card e
  let m := QuotientGroup.mk' (D ⊔ N.toSubgroup)
  obtain ⟨t, a, b, d⟩ := (M.C.sf.2.2 _ g (m ∘ X.z ∘ M.e ∘ .inl) (m ∘ X.z ∘ M.e ∘ .inr) (by
    rw [← ProSigmaSurfaceGroups.map_surfaceRel, ← M.lop.1]; exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left h))).exists
  have e : t.comp M.q = m := (X.fr _ g (m ∘ X.z)).unique ⟨a.comp_continuous M.con.2.1, funext fun i => by
    obtain ⟨i | i, rfl⟩ := M.e.surjective i
    exacts [(congrArg t (congrFun M.cap.1 _)).trans (congrFun b i), (congrArg t (congrFun M.cap.1 _)).trans (congrFun d i)]⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl⟩
  have : y ∈ ((D ⊔ N.toSubgroup : Subgroup X.Q) : Set X.Q) := (QuotientGroup.eq_one_iff _).1 (show m y = 1 by rw [← e, MonoidHom.comp_apply, show M.q y = 1 from k, map_one])
  rw [Subgroup.mul_normal] at this
  obtain ⟨u, s, v, w, rfl⟩ := this
  exact hN (N.inv_mem w) (by simpa using s)
theorem iteratedDifference_two_eq_zero_of_hom {Q A : Type} [Group Q] [TopologicalSpace Q] [AddCommGroup A] [TopologicalSpace A] {V : Subgroup Q} {f : Q → A} (h : IsZeroExtendedHom V f) (l : List Q) (u : l.length = 2)
    (v : ∀ x ∈ l, x ∈ V) : IteratedDifference₂ l f = 0 := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 u
  have a := v x (by simp)
  have b := v y (by simp)
  funext z
  by_cases m : z ∈ V
  · simp [IteratedDifference₂, h.2.2, a, b, m, V.mul_mem]
  · simp [IteratedDifference₂, h.2.1, V.mul_mem_cancel_left, a, b, m]
variable (an : LogarithmConvergenceBounds₂) {w : ℂ_[p]} {Θ : Fam p X.E} {T : X.F → X.F} (nt : IsNaturalTensorDerivation X.χ w Θ) (op : IsOperatorOfFamily Θ T)
include an nt op
theorem operator_apply_cusp_line_eq_neg_mul {O N : Subgroup X.Q} (o : IsOpen (O : Set X.Q)) (n : IsOpen (N : Set X.Q)) {c} {f : X.F} (pf : IsKilledByIteratedDifferences O c f) (g : X.Q) (r : ℤ_[p]) (d : ℂ_[p])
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
theorem operator_hom_cusp_line_eq_neg_mul {V : Subgroup X.Q} (o : IsOpen (V : Set X.Q)) {f : X.F} (h : IsZeroExtendedHom V f) (g : X.Q) (r : ℤ_[p]) (m : g * M.u (.ofAdd r) * g⁻¹ ∈ V) :
    T f (g * M.u (.ofAdd r) * g⁻¹) = -w * f (g * M.u (.ofAdd r) * g⁻¹) := operator_apply_cusp_line_eq_neg_mul M an nt op o o ⟨h.1, iteratedDifference_two_eq_zero_of_hom h⟩ g r _ fun v k s => by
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
end ProPGrothendieck.SurfaceGroupOuterActions.K
