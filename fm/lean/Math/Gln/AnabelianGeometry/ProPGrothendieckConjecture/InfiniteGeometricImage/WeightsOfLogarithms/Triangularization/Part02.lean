import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem exp_smul_one_matrix_eq (z : ℂ_[p]) : exp (z • (1 : Matrix (Fin n) (Fin n) ℂ_[p])) = exp z • 1 := Matrix.ext fun i j => congrFun (congrFun (by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, exp_eq_tsum_rat, exp_eq_tsum_rat]
  refine Eq.trans ?_ (Function.LeftInverse.map_tsum (g := algebraMap ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p])) (g' := entryAddMonoidHom ℂ_[p] i i) _ (continuous_algebraMap _ _)
    (continuous_id.matrix_elem i i) fun x => by simp [Matrix.algebraMap_matrix_apply]).symm
  simp only [map_rat_smul, map_pow]
  rfl) i) j
variable (p n) in
def cyclotomicScalarMatrix : padicAbsGaloisGroup p →* Matrix (Fin n) (Fin n) ℚ_[p] := (algebraMap ℚ_[p] _).toMonoidHom.comp (PadicInt.Coe.ringHom.toMonoidHom.comp ((Units.coeHom _).comp padicCyclotomicChar))
theorem continuous_cyclotomicScalarMatrix : Continuous (cyclotomicScalarMatrix p n) := (continuous_algebraMap ℚ_[p] _).comp (continuous_subtype_val.comp padicCyclotomicChar_cont)
theorem bc_cyclotomicScalarMatrix (σ) : bc (cyclotomicScalarMatrix p n σ) = zC p (padicCyclotomicChar σ) • 1 := Matrix.ext fun i j => by
  show algebraMap ℚ_[p] ℂ_[p] (algebraMap ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) ((padicCyclotomicChar σ : ℤ_[p]) : ℚ_[p]) i j) = algebraMap ℚ_[p] ℂ_[p] ((padicCyclotomicChar σ : ℤ_[p]) : ℚ_[p]) * _
  rw [Matrix.algebraMap_matrix_apply, one_apply]
  split_ifs <;> simp
theorem character_eq_one_of_action_eq_one {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {e : Z.E} (h : Z.H2 e) (k : Z.κ e = 1) : ch e = 1 := by
  obtain ⟨l, m, a, b, c⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one Y.sf
  have := (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 h l m a b
  rw [k, c, mul_one] at this
  exact Units.ext (this.symm.trans c)
theorem outerModuleInertiaStatement_of_hypothesis (sf : G.SPf) : OuterModuleInertiaStatement := by
  intro p _ Y Z 𝓦 Θ h2 ⟨_, _, w, a⟩ n ρ r nr e1 I m s sI
  obtain ⟨cl, -, -, sm, op⟩ := w I m
  obtain ⟨P, hP⟩ := ((a n ρ r).1 nr I m).1
  rw [e1] at hP
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (hP.and (nr I m)))
  replace k := fun e (o : e ∈ U) => interior_subset (k o)
  have : CompactSpace I := isCompact_iff_compactSpace.1 cl.isCompact
  let f : I →* padicInertiaSubgroup p := (Z.pr.comp I.subtype).codRestrict _ fun e => (sm e e.2).2
  have cf : Continuous f := (Z.con.2.2.comp continuous_subtype_val).subtype_mk _
  let K := U.toSubgroup.comap I.subtype
  have oK : IsOpen (K : Set I) := U.isOpen.preimage continuous_subtype_val
  have : CompactSpace K := isCompact_iff_compactSpace.1 (K.isClosed_of_isOpen oK).isCompact
  have o : IsOpen (K.map f : Set (padicInertiaSubgroup p)) := by
    have := (Subgroup.isOpen_of_mem_nhds f.range (g := 1) (mem_of_superset op fun σ ⟨e, x, y⟩ => ⟨⟨e, x⟩, Subtype.ext y⟩)).isOpenMap_subtype_val _
      (SenTheoryCharts.isOpen_map_subgroup_of_surjective f.rangeRestrict (cf.subtype_mk _) f.rangeRestrict_surjective K oK)
    rwa [Subgroup.coe_map, Set.image_image] at this
  let g := f.subgroupMap K
  have sg : Function.Surjective g := f.subgroupMap_surjective K
  have q : ∀ y z : K, g y = g z → ρ y = ρ z := fun y z h => by
    have h : Z.pr y = Z.pr z := congrArg (·.1.1) h
    have := (k _ (mul_mem (inv_mem y.2) z.2)).2 (mul_mem (inv_mem y.1.2) z.1.2) (by simp [h])
    simpa [← map_mul] using (congrArg (ρ y * ·) this).symm
  choose t ht using id sg
  let σ : K.map f →* Matrix (Fin n) (Fin n) ℚ_[p] := ⟨⟨fun x => ρ (t x), (q _ 1 (by rw [ht, map_one])).trans (map_one ρ)⟩, fun x y => (q _ (t x * t y) (by rw [map_mul, ht, ht, ht])).trans (map_mul ρ _ _)⟩
  have d : ∀ y, σ (g y) = ρ y := fun y => q _ _ (ht _)
  have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  obtain ⟨M, M0, -, x⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup) Subgroup.index_ne_zero_of_finite s
  obtain ⟨N, N0, e⟩ := G.exists_pow_eq_of_senOperator_eq sf Y.odd o σ ((cyclotomicScalarMatrix p n).comp ((padicInertiaSubgroup p).subtype.comp (K.map f).subtype))
    ((IsQuotientMap.of_surjective_continuous sg ((cf.comp continuous_subtype_val).subtype_mk _)).continuous_iff.2 ((r.1.comp (continuous_subtype_val.comp continuous_subtype_val)).congr fun y => (d y).symm))
    (continuous_cyclotomicScalarMatrix.comp (continuous_subtype_val.comp continuous_subtype_val)) (Θ := 1) ⟨P, .of_forall (sg.forall.2 fun y l a b => by rw [d]; exact (k _ y.2).1 y.1.2 l a b)⟩
    ⟨1, .of_forall fun y l _ b => by
      rw [exp_smul_one_matrix_eq, b, Units.val_one, Matrix.map_one (fun x : ℂ_[p] => y.1 • x) (smul_zero _) (smul_one _)]
      exact congrArg (· * 1) (bc_cyclotomicScalarMatrix _)⟩ (g ⟨⟨s ^ M, pow_mem sI M⟩, x⟩)
  rw [d] at e
  replace e : ρ s ^ (M * N) = ((cyclotomicScalarMatrix p n).comp Z.pr) s ^ (M * N) := by rw [pow_mul, pow_mul, ← map_pow, ← map_pow _ s]; exact e
  obtain ⟨A, a1, a2, -⟩ := k_lm r.1 r.2.1 (sm s sI).1
  obtain ⟨B, b1, -, b2⟩ := k_lm (ρ := (cyclotomicScalarMatrix p n).comp Z.pr) (continuous_cyclotomicScalarMatrix.comp Z.con.2.2) (fun e o => map_injective (algebraMap ℚ_[p] ℂ_[p]).injective ((bc_cyclotomicScalarMatrix _).trans (by
    rw [show padicCyclotomicChar (Z.pr e) = 1 from character_eq_one_of_action_eq_one (h2 e) o]; simp))) (sm s sI).1
  have u := isLog_pow (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) a1 (M * N)
  have v := isLog_pow (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) b1 (M * N)
  obtain rfl : A = B := by
    have : (M * N) • A = (M * N) • B := tendsto_nhds_unique (show Tendsto (fun i : ℕ => ((p : ℚ_[p]) ^ i)⁻¹ • ((ρ s ^ (M * N)) ^ p ^ i - 1)) atTop (𝓝 _) from u) (by rw [e]; exact v)
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p]] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 (mul_ne_zero M0.ne' N0)) this
  replace b2 : Tendsto (fun i : ℕ => (((p : ℂ_[p]) ^ i)⁻¹ • (zC p (ch s) ^ p ^ i - 1)) • (1 : Matrix (Fin n) (Fin n) ℂ_[p])) atTop (𝓝 (bc A)) := b2.congr fun i => by
    rw [MonoidHom.comp_apply, bc_cyclotomicScalarMatrix, _root_.smul_pow, one_pow, smul_assoc, sub_smul, one_smul]
  refine Matrix.ext fun i j => congrFun (congrFun (a2.trans ?_) i) j
  have l : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (zC p (ch s) ^ p ^ i - 1)) atTop (𝓝 (bc A i i)) := (((continuous_id.matrix_elem i i).tendsto _).comp b2).congr fun _ => by simp
  rw [show lm p (zC p (ch s)) = _ from l.limUnder_eq]
  exact tendsto_nhds_unique b2 (l.smul_const _)
end ProPGrothendieck.SO.F
