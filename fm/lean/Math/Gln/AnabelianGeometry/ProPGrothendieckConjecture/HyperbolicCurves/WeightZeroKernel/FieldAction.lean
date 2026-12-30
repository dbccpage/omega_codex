import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.Transfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.ArithmeticGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem fz_core {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {O N : Subgroup G} [N.Normal] (o : IsOpen (O : Set G)) {a : ℕ} (i : N.index = p ^ a)
    (l : N ≤ O) {T : O → ℂ_[p]} (h : ∀ a b, T (a * b) = T a + T b) (c : Continuous T) {ε : ℝ} (e : 0 < ε) : ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ (∃ j, U.index = p ^ j) ∧
      (∀ g, (∀ x, ∃ m : x * g * x⁻¹ ∈ O, T ⟨_, m⟩ = 0) → g ∈ U) ∧ ∀ g : O, g.1 ∈ U → ‖T g‖ < ε := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  let U1 : Subgroup O :=
    { carrier := {g | ‖T g‖ < ε}
      mul_mem' := fun {a b} x y => by
        change ‖T (a * b)‖ < ε
        rw [h]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x y)
      one_mem' := by
        change ‖T 1‖ < ε
        rwa [fz_one h, norm_zero]
      inv_mem' := fun {a} x => by
        have := h a a⁻¹
        rw [mul_inv_cancel, fz_one h] at this
        change ‖T a⁻¹‖ < ε
        rwa [show T a⁻¹ = - T a by linear_combination -this, norm_neg] }
  let U := U1.map O.subtype
  have o1 : IsOpen (U : Set G) := o.isOpenMap_subtype_val _ (isOpen_lt c.norm continuous_const)
  have := U.quotient_finite_of_isOpen o1
  have := U.finiteIndex_of_finite_quotient
  have mU : ∀ g : O, g.1 ∈ U ↔ ‖T g‖ < ε := fun g => Subgroup.mem_map_iff_mem O.subtype_injective
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have np : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨b, hb⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) np).mul_const C).eventually (gt_mem_nhds (by simpa using e))).exists
  refine ⟨U.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen o1)), ?_,
    fun g hg x => ?_, fun g hg => (mU g).1 (U.normalCore_le hg)⟩
  · refine IsPGroup.iff_card.1 fun q => ⟨a + b, ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    intro x
    have m : x * g ^ p ^ a * x⁻¹ ∈ O := l (Subgroup.Normal.conj_mem inferInstance _ (i ▸ N.pow_index_mem g) x)
    have := (mU (⟨_, m⟩ ^ p ^ b)).2 (by
      rw [fz_pow h, norm_mul, Nat.cast_pow, norm_pow]
      exact lt_of_le_of_lt (by gcongr; exact hC _ trivial) hb)
    rwa [SubgroupClass.coe_pow, conj_pow, ← pow_mul, ← pow_add] at this
  · obtain ⟨m, k⟩ := hg x
    exact (mU ⟨_, m⟩).2 (by rwa [k, norm_zero])
variable {X X' : ClosedCurveField p} (M : IntermediateField (Qb p) X'.Ω) (θ : X'.Ω ≃ₐ[Qb p] X.Ω)
theorem exists_geometric_group_hom_aut [Algebra.IsAlgebraic M X'.Ω] : ∃ ι : ProPGrothendieck.Ge M →* X.Au, (∀ u x, ι u (θ x) = θ (u.1 x)) ∧ Tendsto ι (𝓝 1) (automorphismGermFilter X) ∧ ∀ g, ι g ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  choose f hf _ using fun u : ProPGrothendieck.Ge M => exists_aut_conj_res_eq θ.symm ((u.1.restrictScalars (Qb p)).restrictScalars ℚ_[p])
  have e : ∀ u x, f u (θ x) = θ (u.1 x) := fun u x => θ.symm.injective (by rw [hf, θ.symm_apply_apply, θ.symm_apply_apply]; rfl)
  have g : ∀ u, f u ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := fun u => mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, h⟩ => by
    rw [← h, ← show θ (X'.c a) = X.c a from θ.commutes a, e, (mem_Ge_iff_fixes_algebraic M _).1 u.2 _ (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, rfl⟩)]
  refine ⟨MonoidHom.mk' f fun a b => AlgEquiv.ext (θ.surjective.forall.2 fun x => by simp [e]), e, fun A ⟨S, fS, h⟩ => ?_, g⟩
  have : ∀ᶠ u : ProPGrothendieck.Ge M in 𝓝 1, ∀ x ∈ S, u.1 (θ.symm x) = θ.symm x := (eventually_all_finite fS).2 fun x _ =>
    ((isOpen_stabilizer_algEquiv M (θ.symm x)).preimage continuous_subtype_val).mem_nhds rfl
  refine this.mono fun u k => h _ (mem_Fx_iff_forall_apply_eq.2 fun x hx => hx.elim (fun m => ?_) (mem_Fx_iff_forall_apply_eq.1 (g u) x))
  change f u x = x
  rw [← θ.apply_symm_apply x, e, k x m]
theorem fz_rc {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {R : (Q → Matrix (Fin 2) (Fin 2) ℂ_[p]) → Prop}
    (h : ∀ ρ, ContinuousOn ρ O → ρ 1 = 1 → (∀ a ∈ O, ∀ b ∈ O, ρ (a * b) = ρ a * ρ b) → R ρ) : R fun a => !![1, l a; 0, 1] := by
  refine h _ (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_) ?_ fun a ha b hb => ?_
  · fin_cases i <;> fin_cases j
    exacts [continuousOn_const, z.2.1, continuousOn_const, continuousOn_const]
  · have := (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
    rw [mul_one, Pi.one_apply] at this
    rw [show l 1 = 0 by linear_combination -this, Matrix.one_fin_two]
  · simp [z.2.2.2 a ha b hb, add_comm]
end ProPGrothendieck.HyperbolicCurves
