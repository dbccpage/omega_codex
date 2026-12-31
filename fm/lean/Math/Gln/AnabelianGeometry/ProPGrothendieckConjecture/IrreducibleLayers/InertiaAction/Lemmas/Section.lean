import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main

noncomputable section
namespace ProPGrothendieck.IR.J2
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions (bc IsSenOperator)
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData EventuallyMatrixRelation SenExponentialRelation IsFunctionalCalculus nv_preimage_coe_iff exp_conj_mul_eq_mul_exp map_smul_bc_mul isOpenMap_of_surjective_continuous exists_polynomial_isFunctionalCalculus exists_conj_add_of_commutator_eq_self mul_aeval_eq_aeval_mul_of_semiconj bc_inv_mul_bc matrix_ext_of_generalizedEigenvectors generalizedEigenvector_iff_mem_maxGenEigenspace)
section
variable {p : ℕ} [Fact p.Prime] {E C : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group C] [TopologicalSpace C] {q : E →* C}
omit [IsTopologicalGroup E] in
theorem exists_continuous_section_on_open_inertia (A : Subgroup E) (pr : E →* padicAbsGaloisGroup p) (a : IsClosed (A : Set E)) (c : Continuous pr) (cq : Continuous q) (o : IsOpen (A.map pr : Set (padicAbsGaloisGroup p))) (k : ∀ e ∈ A, pr e = 1 → q e = 1) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* C), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ e ∈ A, pr e ∈ padicInertiaSubgroup p → ∃ t : H, t.1.1 = pr e ∧ s t = q e := by
  let E' := A ⊓ (padicInertiaSubgroup p).comap pr
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (a.inter ((padicInertiaSubgroup_closed p).preimage c)).isCompact
  let f : E' →* (A.map pr).subgroupOf (padicInertiaSubgroup p) := ((pr.comp E'.subtype).codRestrict _ fun x => x.2.2).codRestrict _ fun x => ⟨x, x.2.1, rfl⟩
  have sj : Function.Surjective f := fun ⟨t, e, m, u⟩ => ⟨⟨e, m, (Set.mem_of_eq_of_mem u t.2 : pr e ∈ (padicInertiaSubgroup p : Set _))⟩, Subtype.ext (Subtype.ext u)⟩
  have cf : Continuous f := ((c.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  obtain ⟨s, hs⟩ : ∃ s : _ →* C, ∀ e, s (f e) = q e := ⟨f.liftOfSurjective sj ⟨q.comp E'.subtype, fun e m => k _ e.2.1 (congrArg (·.1.1) m)⟩, f.liftOfRightInverse_comp_apply _ _ _⟩
  exact ⟨_, s, o.preimage continuous_subtype_val, (cf.isClosedMap.isQuotientMap cf sj).continuous_iff.2 ((cq.comp continuous_subtype_val).congr fun e => (hs e).symm),
    fun e m m' => ⟨f ⟨e, m, m'⟩, rfl, hs _⟩⟩
variable [TotallyDisconnectedSpace E] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {r : Γ →* padicAbsGaloisGroup p} {B : Subgroup Γ} {In : Γ → Prop} (D : isBasePointData r B In) {π : E →* Γ}
  (c : Continuous π) (op : IsOpenMap π) {n : Type} [Fintype n] [DecidableEq n]
include D c op
theorem eval_conj_eq_on_kernel {ρ : E →* Matrix n n ℚ_[p]} (h : Continuous ρ) (i : ∀ e, In (π e) → ρ e = 1) : ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelation Θ) ∧ ∀ e, r (π e) = 1 →
    ∀ Φ, SurfaceGroupOuterActions.IsHiggsFieldIndependent ∅ Θ Φ → Φ.eval (fun x => (bc (ρ e) * Θ * bc (ρ e⁻¹)) x.1 x.2) = Φ.eval fun x => Θ x.1 x.2 := by
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ρ ⁻¹' (⋂ i, ⋂ j, {A | A i j ∈ Metric.closedBall 0 1}))
    ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_id.matrix_elem i j)).preimage h) (by
      simp only [Set.mem_preimage, map_one, Set.mem_iInter]
      exact fun i j => by by_cases e : i = j <;> simp [one_apply, e])
  have o : IsOpen (U.toSubgroup : Set E) := U.isOpen
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨Θ, a, -, b⟩ := D.fp U.toSubgroup n (π.comp (Subgroup.subtype _)) (ρ.comp (Subgroup.subtype _)) (c.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact op _ o) (h.comp continuous_subtype_val) (fun e i j => by simpa using Set.mem_iInter₂.1 (k e.2) i j) fun e => i e
  replace a : EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelation Θ) := (nv_preimage_coe_iff _ o _ _ _ _).1 a
  refine ⟨Θ, a, fun e m' Φ l => b (π e) _ ((nv_preimage_coe_iff _ o {y | (π e)⁻¹ * π y * π e ∈ B} (r ∘ π) ρ _).2 ?_) Φ fun T θ u _ => l T θ u (by simp)⟩
  obtain ⟨P, t1⟩ := a
  let u : GL n ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).toHomUnits e
  refine ⟨u * P, ?_⟩
  filter_upwards [Continuous.tendsto' (f := fun y => e⁻¹ * y * e) (by fun_prop) 1 1 (by simp) t1] with y k k' l l1 l2
  have r1 : r (π (e⁻¹ * y * e)) = r (π y) := by simp [m']
  have := k (by simpa using k') l l1
  simp only [Function.comp, r1] at this l2 ⊢
  have f := exp_conj_mul_eq_mul_exp u (zC p l • Θ)
  rw [mul_smul_comm, smul_mul_assoc] at f
  rw [Units.val_mul, ← mul_assoc]
  erw [f, map_smul_bc_mul]
  rw [mul_assoc, ← this l2, ← mul_assoc, ← mul_assoc]
  congr 1
  change _ = bc (ρ e) * _
  simp [bc, ← Matrix.map_mul, ← map_mul, mul_assoc]
omit c [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
theorem inertia_rep_condition_of_agree {ρ : E →* Matrix n n ℚ_[p]} {H : Subgroup (padicInertiaSubgroup p)} {σ : H →* Matrix n n ℚ_[p]} (hs : ∀ e (t : H), π e ∈ B → r (π e) = t.1.1 → σ t = ρ e) {Θ}
    (v : EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelation Θ)) : IsSenOperator σ Θ := by
  obtain ⟨P, v⟩ := v
  have := op.image_mem_nhds v
  rw [map_one] at this
  refine ⟨P, ?_⟩
  filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl (D.nb _ this)]
  rintro t ⟨_, ⟨e', a1, rfl⟩, a3, a4⟩
  have a4 : r (π e') = t.1.1 := a4
  have := a1 a3
  simp only [Function.comp, a4, ← hs e' t a3 a4] at this
  exact this
end
section
variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {h : ℂ_[p] → ℂ_[p]}
theorem commute_of_eval_conj_eq (z : IsCharacterModIntegers h) {Θ S A A' : Matrix n n ℂ_[p]} (s : IsFunctionalCalculus h Θ S) (a : A' * A = 1)
    (r : ∀ Φ, SurfaceGroupOuterActions.IsHiggsFieldIndependent ∅ Θ Φ → Φ.eval (fun x => (A * Θ * A') x.1 x.2) = Φ.eval fun x => Θ x.1 x.2) : A * S = S * A := by
  obtain ⟨g, -, w⟩ := exists_polynomial_isFunctionalCalculus h Θ.charpoly_monic.ne_zero
  obtain rfl : S = aeval Θ g := by simpa using s.nat (w _ _ (aeval_self_charpoly _)) (A := 1) (by simp)
  have v i j (T : Matrix n n ℂ_[p]) : MvPolynomial.eval (fun x => T x.1 x.2) (aeval (mvPolynomialX n n ℂ_[p]) g i j) = aeval T g i j := by
    have := aeval_algHom_apply (MvPolynomial.aeval (R := ℂ_[p]) fun x : n × n => T x.1 x.2).mapMatrix (mvPolynomialX n n ℂ_[p]) g
    rw [mvPolynomialX_mapMatrix_aeval] at this
    rw [this]
    simp
  have : aeval (A * Θ * A') g = aeval Θ g := Matrix.ext fun i j => by
    rw [← v, ← v]
    refine r _ fun T θ c _ s => ?_
    obtain ⟨u, w', y⟩ := exists_conj_add_of_commutator_eq_self s
    have b : Commute (aeval T g) θ := matrix_ext_of_generalizedEigenvectors T fun x v e => by
      have t := w _ T (c ▸ aeval_self_charpoly T)
      rw [← mulVec_mulVec, ← mulVec_mulVec, t _ _ (e.shift s), t _ _ e, mulVec_smul, z.2.2, z.2.1, mul_one]
    rw [v, v, ← (Units.mul_inv_eq_iff_eq_mul u).2 (mul_aeval_eq_aeval_mul_of_semiconj w'.symm g), ← (y _ b).eq, Units.mul_inv_cancel_right]
  exact (mul_aeval_eq_aeval_mul_of_semiconj (by rw [mul_assoc _ _ A, a, mul_one]) g).trans (congrArg (· * _) this)
theorem Sz_inertia_section_aux {H : Subgroup (padicInertiaSubgroup p)} {ζ} (z : IsSenSemisimplePartFunctional (H := H) h ζ) {m : ℕ} {ρ : H →* Matrix (Fin m) (Fin m) ℚ_[p]} (c : Continuous ρ) {Θ} (s : IsSenOperator ρ Θ) : IsFunctionalCalculus h Θ (mz ζ ρ) := fun y v g => by
  refine z.2 m ρ Θ y v c s ?_
  rw [generalizedEigenvector_iff_mem_maxGenEigenspace, Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at g
  rw [← toLin'_apply, toLin'_pow, map_sub, map_smul, toLin'_one]
  rwa [Module.finrank_fin_fun] at g
omit [DecidableEq n] in
theorem mz_mul_const_left_right {Γ : Type} (ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (ρ : Γ → Matrix n n ℚ_[p]) (A A' : Matrix n n ℚ_[p]) : mz ζ (fun x => A * ρ x * A') = bc A * mz ζ ρ * bc A' := by
  ext i k
  have : (fun x => algebraMap ℚ_[p] ℂ_[p] ((A * ρ x * A') i k)) = ∑ b, ∑ a, (bc A i a * bc A' b k) • fun x => algebraMap ℚ_[p] ℂ_[p] (ρ x a b) := by
    ext x
    simp [mul_apply, Finset.sum_mul, mul_right_comm]
  simp only [mz, of_apply, this, map_sum, map_smul]
  simp [mul_apply, Finset.sum_mul, mul_right_comm]
theorem semisimplePoint_section_aux (k : K1) {C T : Type} [Group C] [TopologicalSpace C] [MeasureValuedCocycles.Pf C] [Group T] [TopologicalSpace T] {s : T →* C} (c : Continuous s) {ζ} (z : IsSemisimplePoint (p := p) ζ) {G : Subgroup C}
    (o : ∀ (m : ℕ) (ρ : C →* Matrix (Fin m) (Fin m) ℚ_[p]), Continuous ρ → ∀ e ∈ G, bc (ρ e) * mz ζ (ρ.comp s) = mz ζ (ρ.comp s) * bc (ρ e)) : CommutesModuloSubgroup (ζ ∘ₗ LinearMap.funLeft _ _ s) G ⊥ := by
  intro f a b e m
  refine (Submodule.span_le (p := LinearMap.eqLocus ((ζ ∘ₗ LinearMap.funLeft _ _ s) ∘ₗ LinearMap.funLeft _ _ fun x => e * x * e⁻¹) (ζ ∘ₗ LinearMap.funLeft _ _ s))).2 ?_ ((k p C).2.1 ⊥ inferInstance f a b)
  rintro l ⟨d, ρ, i, j, u, -, v⟩
  refine (point_apply_eq_of_eventuallyEq z ((Continuous.tendsto' (f := fun x => e * s x * e⁻¹) (by fun_prop) 1 1 (by simp)).eventually v)).trans (.trans ?_ (point_apply_eq_of_eventuallyEq z ((c.tendsto' 1 1 (map_one s)).eventually v)).symm)
  have := mz_mul_const_left_right ζ (ρ.comp s) (ρ e) (ρ e⁻¹)
  rw [o d ρ u e m, mul_assoc, mul_eq_one_comm.1 (bc_inv_mul_bc ρ e), mul_one] at this
  simp only [map_mul]
  exact congrFun₂ this i j
end
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M in
theorem faithfulQuotientRigidity_of_first (k : K1) : FaithfulQuotientRigidity := by
  intro p _ Y Z W X m ⟨cm, _, km, ⟨φ, hφ⟩, _⟩ _ x
  let q := X.M.π.toMonoidHom.comp m
  have cq : Continuous q := X.M.π.continuous.comp cm
  have qj : ∀ y, q (Z.j y) = 1 := fun y => (congrArg X.M.π (hφ y)).trans (CuspidalExtension.Mx_proj_comp_j _ _)
  have un : ∀ y, ∀ e ∈ W.De y, Z.pr e = 1 → q e = 1 := fun y e a b => by
    obtain ⟨u, z⟩ := W.unr y e a b
    have : m ((Z.j u)⁻¹ * e) = 1 := km.ge ⟨show Z.κ _ = 1 by simp [z, kappa_j_eq_conj], show Z.pr _ = 1 by simp [b, (Z.inn 1 u).2]⟩
    have : q ((Z.j u)⁻¹ * e) = 1 := (congrArg X.M.π this).trans (map_one _)
    simpa [qj] using this
  obtain ⟨l1, lo, l2, -⟩ := (decompositionGroupConj_holds p Y Z W x).1
  obtain ⟨H, s, o, c, hs⟩ := exists_continuous_section_on_open_inertia _ Z.pr l1 Z.con.2.2 cq l2 (un x)
  refine ⟨H, s, o, c, hs, fun h ζ cz sz => semisimplePoint_section_aux k c sz.1 ?_⟩
  rintro d ρ cρ _ ⟨_, ⟨⟨e, e1, rfl⟩, -⟩, rfl⟩
  replace e1 : Z.pr e = 1 := e1
  change bc (ρ (q e)) * _ = _ * bc (ρ (q e))
  obtain ⟨cπ, sπ, kπ⟩ := W.con
  by_cases n : 1 ≤ W.d
  · obtain ⟨r, hr, P⟩ := basePointGroupData_of_lineField pts_holds₂ decompositionGroupConj_holds (lineField_of_rationalPointProperties pts_holds₂) (m_lineChainsDenseConjugates pts_holds₂ spr_holds₂) p Y Z W n x
    replace hr : ∀ e, r (W.π e) = Z.pr e := DFunLike.congr_fun hr
    obtain ⟨Θ, t1, t2⟩ := eval_conj_eq_on_kernel P cπ (isOpenMap_of_surjective_continuous sπ cπ) (ρ := ρ.comp q) (cρ.comp cq) (by
      rintro e ⟨y, u⟩
      have v : Z.pr e = 1 := AlgEquiv.ext fun c => by simpa using u (algebraMap _ _ c) (algebraMap _ _ (Z.pr e c)) (W.pr e c).symm
      exact (congrArg ρ (un y e ((W.de y e).2 (by rw [v]; exact u)) v)).trans (map_one ρ))
    refine commute_of_eval_conj_eq cz (Sz_inertia_section_aux sz (cρ.comp c) (inertia_rep_condition_of_agree P (isOpenMap_of_surjective_continuous sπ cπ) ?_ t1)) (bc_inv_mul_bc (ρ.comp q) e) (t2 e ((hr e).trans e1))
    rintro f t ⟨a, b, u⟩ v
    rw [hr] at v
    obtain ⟨t', w, w'⟩ := hs f (by simpa using mul_mem (lo (kπ.le (show f * a⁻¹ ∈ W.π.ker by simp [u]))) b) (v ▸ t.1.2)
    obtain rfl : t' = t := Subtype.ext (Subtype.ext (w.trans v))
    exact congrArg ρ w'
  · have : IsEmpty (Fin W.d) := ⟨fun i => n (Nat.one_le_of_lt i.2)⟩
    have := W.tb.isEmpty_iff_isAlgebraic.1 this
    have s := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := SenTheoryCharts.Qb p) (K := W.Ω)).2
    obtain ⟨y, rfl⟩ := kπ.le (show W.π e = 1 from AlgEquiv.ext (s.forall.2 fun c => by rw [W.pr, e1]; rfl))
    simp [qj, bc]
end ProPGrothendieck.IR.J2
