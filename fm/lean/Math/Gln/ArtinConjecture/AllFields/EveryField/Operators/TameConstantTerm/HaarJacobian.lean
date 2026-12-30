import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.CosetSum
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.BlockTriangular
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Lattice
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.Tm
open ArtinSoluble.L ArtinSoluble.L.Loc
variable {p : ℕ} [hp : Fact p.Prime] {ι V A : Type} [Fintype ι] [DecidableEq ι]

theorem index_mulVec (C : Matrix ι ι ℤ_[p]) (h : C.det ≠ 0) : C.mulVecLin.toAddMonoidHom.range.index = p ^ C.det.valuation := by
  have := ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat.norm_det (Pi.basisFun ℤ_[p] ι) (linearIndependent_cols_of_det_ne_zero h)
  rw [Pi.basisFun_det_apply, ← range_mulVecLin] at this
  replace this := (congrArg norm (det_transpose C)).symm.trans this
  change Nat.card (_ ⧸ LinearMap.range C.mulVecLin) = _
  generalize LinearMap.range C.mulVecLin = R at this
  have n : Nat.card (_ ⧸ R) ≠ 0 := fun e => by simp [e, h] at this
  have _ := Nat.finite_of_card_ne_zero n
  rw [Nat.eq_prime_pow_of_unique_prime_dvd (p := p) n fun {q} hq d => by_contra fun ne => by
    have := Fact.mk hq
    obtain ⟨x, e⟩ := exists_prime_addOrderOf_dvd_card' q d
    have u : IsUnit (q : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.1 hq).2 (Ne.symm ne)))
    exact (addOrderOf_eq_prime_iff.1 e).2 (u.smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul ..).trans (addOrderOf_eq_prime_iff.1 e).1))] at this ⊢
  exact Nat.cast_injective (R := ℝ) (by simpa [PadicInt.norm_eq_zpow_neg_valuation h] using this.symm)

theorem eventually_smul {R : Type} [TopologicalSpace V] [AddCommGroup V] [Ring R] [TopologicalSpace R] [Module R V] [ContinuousSMul R V] {C U : Set V}
    (c : IsCompact C) (u : U ∈ 𝓝 0) : ∀ᶠ t : R in 𝓝 0, ∀ x ∈ C, t • x ∈ U :=
  c.eventually_forall_of_forall_eventually fun x _ => continuous_smul.tendsto' ((0 : R), x) 0 (zero_smul ..) u

theorem HasCosetSum.jacobian [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Field A] [CharZero A] {H : AddSubgroup V} (o : IsOpen (H : Set V)) (cp : IsCompact (H : Set V)) (g : V →ₗ[ℚ_[p]] V) (d : g.det ≠ 0) {f : V → A} {m m'}
    (h : HasCosetSum H f m) (h' : HasCosetSum H (fun x => f (g x)) m') : m' = p ^ g.det.valuation * m := by
  let B := Module.finBasis ℚ_[p] V
  let φ₀ := B.equivFun.symm.toAddMonoidHom.comp (PadicInt.Coe.ringHom.toAddMonoidHom.compLeft _)
  have em : IsOpenEmbedding φ₀ := B.equivFunL.symm.toHomeomorph.isOpenEmbedding.comp (.piMap fun _ => PadicInt.isOpenEmbedding_coe)
  have ex {P : ℚ_[p] → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ t ≠ 0, P t := (eventually_mem_nhdsWithin.and (h.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)))).exists
  obtain ⟨t, t0, le⟩ := ex (eventually_smul (isCompact_range em.continuous) (o.mem_nhds H.zero_mem))
  let φ := t • φ₀
  replace em : IsOpenEmbedding φ := (Homeomorph.smulOfNeZero t t0).isOpenEmbedding.comp em
  replace le : φ.range ≤ H := by rintro _ ⟨x, rfl⟩; exact le _ ⟨x, rfl⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 cp
  have := (φ.range.addSubgroupOf H).quotient_finite_of_isOpen (em.isOpen_range.preimage continuous_subtype_val)
  have fin : φ.range.relIndex H ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have key (g : V →ₗ[ℚ_[p]] V) (int : ∀ i j, ‖g.toMatrix B B i j‖ ≤ 1) (d : g.det ≠ 0) {f : V → A} {m} (h : HasCosetSum φ.range f m) :
      HasCosetSum φ.range (fun x => f (g x)) (p ^ g.det.valuation * m) := by
    let C : Matrix _ _ ℤ_[p] := .of fun i j => ⟨_, int i j⟩
    have e : (C.det : ℚ_[p]) = g.det := (PadicInt.Coe.ringHom.map_det C).trans (g.det_toMatrix B)
    have bij := (g.equivOfDetNeZero d).bijective
    have c : g.toAddMonoidHom.comp φ = φ.comp C.mulVecLin.toAddMonoidHom := AddMonoidHom.ext fun x => (g.map_smul t _).trans <| congrArg (t • ·) <|
      B.equivFun.eq_symm_apply.2 ((g.toMatrix_mulVec_repr B B _).symm.trans ((congrArg _ (B.equivFun.apply_symm_apply _)).trans
        (funext fun i => (PadicInt.Coe.ringHom.map_mulVec C x i).symm)))
    have r : φ.range.map g.toAddMonoidHom = C.mulVecLin.toAddMonoidHom.range.map φ := by simp only [AddMonoidHom.map_range, c]
    have i : (φ.range.map g.toAddMonoidHom).relIndex φ.range = p ^ C.det.valuation := by
      rw [r, ← AddSubgroup.index_comap, AddSubgroup.comap_map_eq_self_of_injective em.injective, index_mulVec C fun z => by simp [← e, z] at d]
    have := (h.refine (r.le.trans (AddSubgroup.map_le_range ..)) (i ▸ pow_ne_zero _ hp.1.ne_zero)).comap g.toAddMonoidHom fun y =>
      (bij.2 y).imp fun x (e : g x = y) => by simp only [LinearMap.toAddMonoidHom_coe, e, sub_self, zero_mem]
    rw [AddSubgroup.comap_map_eq_self_of_injective (f := g.toAddMonoidHom) bij.1, i] at this
    simpa [← e] using this
  have ev (g : V →ₗ[ℚ_[p]] V) : ∀ᶠ c : ℚ_[p] in 𝓝 0, ∀ i j, ‖(c • g).toMatrix B B i j‖ ≤ 1 := by
    simp only [eventually_all, map_smul, Matrix.smul_apply]
    exact fun i j => (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const one_pos
  obtain ⟨c, c0, i, i'⟩ := ex ((ev g).and (ev 1))
  have a := key _ i (by simp [c0, d]) (h.refine le fin)
  have b := key _ i' (by simp [c0]) (h'.refine le fin)
  have p0 : (p : A) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  simp only [LinearMap.smul_apply, map_smul, Module.End.one_apply, LinearMap.det_smul, map_one, mul_one, Padic.valuation_mul (pow_ne_zero _ c0) d,
    zpow_add₀ p0, nsmul_eq_mul, mul_assoc] at a b
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 fin) ((mul_left_cancel₀ (zpow_ne_zero _ p0) (b.unique a)).trans (mul_left_comm ..))

theorem eventually_periodic [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Zero A] {f : V → A} (h : IsCc f) : ∀ᶠ a in 𝓝 0, Periodic f a := by
  let _ : UniformSpace A := ⊥
  have : ∀ᶠ x in uniformity V, f x.1 = f x.2 := h.2.uniformContinuous_of_continuous h.1.continuous (mem_principal_self _)
  rw [uniformity_eq_comap_nhds_zero, eventually_comap] at this
  exact this.mono fun a h x => (h (x, x + a) (by simp)).symm

variable {K : PField p} [FiniteDimensional ℚ_[p] K] {a b : ℕ} {Ψ : SquareMatrix₁₃ (a + b) K → ℂ_[p]}

variable (K a b) in
def radicalIntAddSubgroup : AddSubgroup (Matrix (Fin a) (Fin b) K) where
  carrier := radInt K a b
  zero_mem' _ _ := by simp
  neg_mem' h r c := (norm_neg _).trans_le (h r c)
  add_mem' h k r c := (IsUltrametricDist.norm_add_le_max (S := PadicAlgCl p) _ _).trans (max_le (h r c) (k r c))

variable (K a b) in
theorem radicalIntAddSubgroup_test : IsOpen (radInt K a b) ∧ IsCompact (radInt K a b) := by
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  rw [show radInt K a b = (Metric.closedBall 0 1).matrix from Set.ext fun _ => forall₂_congr fun _ _ => mem_closedBall_zero_iff.symm]
  exact ⟨(IsUltrametricDist.isOpen_closedBall _ one_ne_zero).matrix, (isCompact_closedBall ..).matrix⟩

def along (q : ℕ) (Ψ : SquareMatrix₁₃ (a + b) K → ℂ_[p]) (l : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) : ℂ_[p] := cosetSum (radInt K a b) fun w => Ψ (tri l (q • w))

theorem isCc_along (h : IsCc Ψ) (q) : IsCc (along q Ψ) := by
  have c : Continuous (dg K a b) := (continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _)
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun l => ?_, .intro (h.2.image c) fun l n =>
    finsum_eq_zero_of_forall_eq_zero fun _ => by_contra fun z => n ⟨_, subset_closure z, diagonalBlocks_blockTriangular ..⟩⟩
  have : Continuous fun l' => tri (l' - l) 0 := continuous_tri.comp ((continuous_sub_right l).prodMk continuous_const)
  filter_upwards [(this.tendsto' l 0 (by simp)).eventually (eventually_periodic h)] with l' e
  exact congrArg (cosetSum _) (funext fun w => by rw [← e (tri l _), tri_add, add_sub_cancel, add_zero])

theorem eventually_along (h : IsCc Ψ) : ∀ᶠ i in atTop, (∀ w ∈ radicalIntAddSubgroup K a b, Periodic Ψ (tri 0 (p ^ i • w))) ∧
    ∀ l, HasCosetSum (radicalIntAddSubgroup K a b) (fun w => Ψ (tri l (p ^ i • w))) (along (p ^ i) Ψ l) := by
  have : Continuous (tri (0 : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) := continuous_tri.comp (.prodMk_right 0)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).eventually
    (eventually_smul (radicalIntAddSubgroup_test K a b).2 (this.tendsto' 0 0 tri_zero (eventually_periodic h)))] with i e
  simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at e
  refine ⟨e, fun l => ?_⟩
  have := QuotientAddGroup.discreteTopology (N := radicalIntAddSubgroup K a b) (radicalIntAddSubgroup_test K a b).1
  have c : Continuous (ur K a b) := continuous_id.matrix_submatrix _ _
  have fin := (h.2.image ((QuotientAddGroup.continuous_mk (N := radicalIntAddSubgroup K a b)).comp (c.const_smul ((p ^ i : ℕ) : ℚ_[p])⁻¹))).finite_of_discrete
  have := HasCosetSum.mk (f := fun w => Ψ (tri l (p ^ i • w))) (fun w m x => by simpa only [tri_add, add_zero, smul_add] using e w m (tri l (p ^ i • x)))
    fun x n => fin.mem_toFinset.2 ⟨_, subset_closure n, by simp [← Nat.cast_smul_eq_nsmul ℚ_[p], hp.1.ne_zero]⟩
  rwa [← this.eq (radicalIntAddSubgroup K a b).closure_eq] at this

theorem exists_mulRight {R B : Type} [Field R] [Field B] [Algebra R B] (l : SquareMatrix₁₃ b B) :
    ∃ g : Module.End R (Matrix (Fin a) (Fin b) B), (∀ m, g m = m * l) ∧ g.det = Algebra.norm R l.det ^ a := by
  let g : Module.End B (Fin a → Fin b → B) := .pi fun i => lᵀ.toLin' ∘ₗ .proj i
  refine ⟨g.restrictScalars R, fun m => funext fun i => mulVec_transpose l (m i), (g.det_restrictScalars (R := R)).trans ?_⟩
  simp [g, LinearMap.det_pi]

theorem along_eq {Ψ : GL (Fin (a + b)) K → ℂ_[p]} (h : IsCc Ψ) (inv : RadInv Ψ) {i} (l : GL (Fin a) K × GL (Fin b) K) {y}
    (e : HasCosetSum (radicalIntAddSubgroup K a b) (fun w => ext0 Ψ (tri (l.1.val, l.2.val) (p ^ i • w))) y) : y = ((p ^ i : ℕ) : ℂ_[p]) ^ (a * b * Module.finrank ℚ_[p] K) *
      ((cosetSum (radInt K a b) fun m => Ψ (rad m * levi l)) / (p : ℂ_[p]) ^ (a * (Algebra.norm ℚ_[p] l.2.val.det).valuation)) := by
  have v (m) : (rad m * levi l).val = tri (l.1.val, l.2.val) (m * l.2.val) := (tri_mul ..).trans (by simp)
  have := QuotientAddGroup.discreteTopology (N := radicalIntAddSubgroup K a b) (radicalIntAddSubgroup_test K a b).1
  have c : Continuous fun g : GL _ K => ur K a b (g * (levi l)⁻¹).val := (Units.continuous_val.comp (continuous_mul_const _)).matrix_submatrix _ _
  have fin := (h.2.image ((QuotientAddGroup.continuous_mk (N := radicalIntAddSubgroup K a b)).comp c)).finite_of_discrete
  have s := HasCosetSum.mk (f := fun m => Ψ (rad m * levi l)) (fun w m x => .trans (congrArg Ψ (by
    rw [← mul_assoc]; exact congrArg (· * _) (Units.ext (by simp [rad, tri_mul])))) (inv w m _))
    fun x n => fin.mem_toFinset.2 ⟨_, subset_closure n, by simp only [Function.comp_apply, mul_inv_cancel_right, rad, ur_tri_eq_self]⟩
  obtain ⟨g, hg, d⟩ := exists_mulRight (R := ℚ_[p]) (a := a) l.2.val
  have d0 : g.det ≠ 0 := d ▸ pow_ne_zero _ (l.2.det.isUnit.map _).ne_zero
  have q0 : ((p ^ i : ℕ) : ℚ_[p]) ≠ 0 := by simp [hp.1.ne_zero]
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have j := e.jacobian (radicalIntAddSubgroup_test K a b).1 (radicalIntAddSubgroup_test K a b).2 (((p ^ i : ℕ) : ℚ_[p])⁻¹ • g) (by simp [d0, hp.1.ne_zero]) (by
    simpa only [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ q0, hg, ← v, LocalModelProperties.extendByZeroFromUnits_val] using s)
  rw [s.eq (Δ := radInt K a b) (radicalIntAddSubgroup K a b).closure_eq, j, LinearMap.det_smul, Padic.valuation_mul (pow_ne_zero _ (inv_ne_zero q0)) d0, zpow_add₀ p0, d,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin]
  simp only [Nat.cast_pow, inv_pow, ← pow_mul, Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, mul_one, _root_.zpow_neg, zpow_natCast]
  field_simp

end ArtinAllFields.EF.Op.Tm
