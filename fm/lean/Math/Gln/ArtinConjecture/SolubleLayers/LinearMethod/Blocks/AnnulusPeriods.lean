import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusChain
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.BlockSummands
open FrobeniusEquationRadii
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R n m : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {J : Ivl} {ρ : ContinuousWeilRep K R n} {s : ℝ} {t : Bool} {x : Coh ρ}

theorem exists_left_inv (A : Matrix m n R) (h : ∀ I : Ideal R, I.IsMaximal → ∀ v, A.map (Ideal.Quotient.mk I) *ᵥ v = 0 → v = 0) :
    ∃ Y : Matrix n m R, Y * A = 1 := by
  refine Matrix.vecMul_surjective_iff_exists_left_inverse.1 (LinearMap.range_eq_top.1
    ((eq_top_or_exists_le_coatom (LinearMap.range A.vecMulLinear)).resolve_right fun ⟨N, hN, le⟩ => hN.1 ?_))
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hN)
  obtain ⟨v, hv⟩ : ∃ v : n → R ⧸ I, ∀ x, x ∈ N ↔ ∑ i, x i • v i = 0 :=
    ⟨_, fun x => Iff.trans (by simp) ((e.toLinearMap ∘ₗ N.mkQ).pi_apply_eq_sum_univ x).congr_left⟩
  obtain rfl := h I hI v (funext fun i => (hv (A i)).1 (le ⟨Pi.single i 1, Matrix.single_one_vecMul i A⟩))
  exact eq_top_iff.2 fun x _ => (hv x).2 (by simp)

theorem near_quot {U : InertiaSubgroupWithElement K} {c : ℕ} {T : R} (h : U.Near c T ρ) (I : Ideal R) [IsClosed (I : Set R)] (ne : I ≠ ⊤) :
    Coef p (R ⧸ I) ∧ ∃ ρ', Over (Ideal.Quotient.mk I) ρ ρ' ∧ U.Near c (Ideal.Quotient.mk I T) ρ' := by
  have := Coef.ultra p (R := R)
  have := Coef.complete p (R := R)
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have le := Ideal.Quotient.norm_mk_le I
  have ge (x : R ⧸ I) : ‖T‖ * ‖x‖ ≤ ‖Ideal.Quotient.mk I T * x‖ := le_of_forall_pos_lt_add fun ε hε => by
    obtain ⟨y, e, l⟩ := Ideal.Quotient.norm_mk_lt (Ideal.Quotient.mk I T * x) hε
    obtain ⟨y, rfl⟩ : T ∣ y := h.scale.unit.dvd
    obtain rfl := (h.scale.unit.map (Ideal.Quotient.mk I)).mul_left_cancel ((map_mul ..).symm.trans e)
    exact l.trans_le' (by grw [h.scale.mul, le])
  have e : ‖Ideal.Quotient.mk I T‖ = ‖T‖ :=
    (le T).antisymm ((le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_one _)).trans ((ge 1).trans_eq (by rw [mul_one])))
  have sc : IsScale (Ideal.Quotient.mk I T) := ⟨h.scale.unit.map _, e.trans_lt h.scale.lt, fun x => (norm_mul_le _ _).antisymm (e ▸ ge x)⟩
  obtain ⟨ρ', o⟩ : ∃ ρ', Over (Ideal.Quotient.mk I) ρ ρ' :=
    ⟨⟨(Ideal.Quotient.mk I).mapMatrix.toMonoidHom.comp ρ.toMonoidHom, ρ.continuous.matrix_map continuous_quot_mk⟩,
      ⟨continuous_quot_mk, fun _ => rfl⟩, fun _ _ _ => rfl⟩
  refine ⟨⟨.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => le_of_forall_pos_lt_add fun ε hε => ?_, inferInstance,
    fun u => (le _).trans (Coef.norm_le u), (le p).trans_lt Coef.norm_p, sc.unit.unit, sc.lt, sc.mul⟩, ρ', o, sc,
    e ▸ (le p).trans h.prime, fun w a b i j => ?_, fun i j => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := Ideal.Quotient.norm_mk_lt x hε
    obtain ⟨y, rfl, hy⟩ := Ideal.Quotient.norm_mk_lt y hε
    rw [← map_add, ← max_add_add_right]
    exact ((le _).trans (IsUltrametricDist.norm_add_le_max x y)).trans_lt (max_lt_max hx hy)
  · simpa [e, o.eq, Matrix.one_apply] using (le _).trans (h.ker w a b i j)
  · simpa [e, o.eq, Matrix.one_apply, apply_ite (Ideal.Quotient.mk I)] using (le _).trans (h.gen i j)

variable {ρ' : ContinuousWeilRep K R m} {X : Matrix m n (Per p R)}
theorem map_res_mulVec_rs (x) : X.map (Per.res J) *ᵥ rs J x = rs J (X *ᵥ x) := by ext; simp [periodRestrict_apply, Matrix.mulVec, dotProduct]
theorem tw_mulVec (h : IsPeriod X ρ ρ') (w x) : X *ᵥ tw ρ w x = tw ρ' w (X *ᵥ x) := h.mor.comm w x
theorem period_mulVec_inertiaTwist (h : IsPeriod X ρ ρ') (g y) : X.map (Per.res J) *ᵥ twI J ρ g y = twI J ρ' g (X.map (Per.res J) *ᵥ y) :=
  periodRestrict_denseRange.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun x => by simp [inertiaTwist_eq_op, map_res_mulVec_rs, tw_mulVec h]
theorem period_mulVec_inertiaCoboundary (h : IsPeriod X ρ ρ') (g y) : X.map (Per.res J) *ᵥ inertiaCoboundary₃ J ρ y g = inertiaCoboundary₃ J ρ' (X.map (Per.res J) *ᵥ y) g := by
  simp only [inertiaCoboundary_apply, Matrix.mulVec_sub, period_mulVec_inertiaTwist h]

theorem period_mul_mem_dies (h : IsPeriod X ρ ρ') (k : x ∈ inertiaTrivialClasses J ρ) : h.mul x ∈ inertiaTrivialClasses J ρ' := by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  obtain ⟨y, hy⟩ := (cls_mem_dies_iff_exists_primitive hz).1 k
  rw [h.mul_cls hz, cls_mem_dies_iff_exists_primitive (h.mem hz)]
  exact ⟨X.map (Per.res J) *ᵥ y, funext fun g => by rw [← period_mulVec_inertiaCoboundary h, hy, inertiaRestrict_eq, inertiaRestrict_eq, map_res_mulVec_rs]⟩

theorem mem_dies_of_period_mul_mem {ρ' : ContinuousWeilRep K R n} {X} (h : IsPeriod X ρ ρ') (u : IsUnit (X.map (Per.res J))) (k : h.mul x ∈ inertiaTrivialClasses J ρ') : x ∈ inertiaTrivialClasses J ρ := by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  rw [h.mul_cls hz, cls_mem_dies_iff_exists_primitive (h.mem hz), (Matrix.mulVec_surjective_iff_isUnit.2 u).exists] at k
  exact (cls_mem_dies_iff_exists_primitive hz).2 (k.imp fun y hy => funext fun g => Matrix.mulVec_injective_of_isUnit u
    (by rw [period_mulVec_inertiaCoboundary h, hy, inertiaRestrict_eq, inertiaRestrict_eq, map_res_mulVec_rs]))

theorem lift_of_unit {ρ' : ContinuousWeilRep K R n} {X} (h : IsPeriod X ρ ρ') (u : IsUnit (X.map (Per.res J))) {c} (hc : c ∈ InertiaCocycles J ρ') :
    ∃ z ∈ InertiaCocycles J ρ, ∀ g, X.map (Per.res J) *ᵥ z g = c g := by
  obtain ⟨Y, e⟩ := u.exists_right_inv
  exact ⟨fun g => Y *ᵥ c g, ⟨continuous_const.matrix_mulVec hc.1, fun v w => Matrix.mulVec_injective_of_isUnit u
    (by simp [Matrix.mulVec_add, period_mulVec_inertiaTwist h, e, hc.2])⟩, by simp [e]⟩

variable [FiniteDimensional ℚ_[p] K] [HasQuad K]
theorem exists_lift (cut : Cut ρ s) (h : IsPeriod X ρ ρ') (P : Bool → Prop)
    (l : ∀ j : ℤ, P j.bodd → ∀ c ∈ InertiaCocycles (ann s j) ρ', ∃ z ∈ InertiaCocycles (ann s j) ρ, ∀ g, X.map (Per.res _) *ᵥ z g = c g) (y : Coh ρ') :
    ∃ x, ∀ j : ℤ, (P j.bodd → h.mul x - y ∈ inertiaTrivialClasses (ann s j) ρ') ∧ (¬ P j.bodd → x ∈ inertiaTrivialClasses (ann s j) ρ) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  obtain ⟨y, hy, rfl⟩ := y.exists_cls
  choose c hc e using fun j k => l j k _ (inertiaRestrict_mem_inertiaCocycles hy)
  obtain ⟨z, hz, k⟩ := exists_pieces cut hΦ fun j => if k : P j.bodd then ⟨_, hc j k⟩ else 0
  refine ⟨cls ρ z, fun j => ?_⟩
  obtain ⟨w, hw⟩ := exists_rep hΦ j
  obtain ⟨b, hb⟩ := k _ hw
  rw [← bodd_deg j w]
  constructor <;> refine fun q => inertiaTrivialClasses_le (fits_ann (w := w) rfl) ?_
  · rw [h.mul_cls hz, ← cls_sub (h.mem hz) hy, cls_mem_dies_iff_exists_primitive (sub_mem (h.mem hz) hy)]
    exact ⟨X.map (Per.res _) *ᵥ b, funext fun g => by rw [← period_mulVec_inertiaCoboundary h, hb, dif_pos q]; simp [Matrix.mulVec_sub, e, inertiaRestrict_eq, map_res_mulVec_rs]⟩
  · exact (cls_mem_dies_iff_exists_primitive hz).2 ⟨b, by rw [Prim, hb, dif_neg q]; simp⟩
end ArtinSoluble.L.Blk.BlockSummands
