import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.FormsOnLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime]
theorem smul_eq_zsmul_of_pow_eq_zpow {α q a e : ℂ_[p]} (h : hasPrimePowerDerivative p (α ^ p ^ ·) 1 a) (k : hasPrimePowerDerivative p (q ^ p ^ ·) 1 e) (o : q ≠ 0) {M : ℕ} {z : ℤ} (w : α ^ M = q ^ z) : M • a = z • e := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · have := h.pw M
    rw [w, zpow_natCast] at this
    simpa using tendsto_nhds_unique this (k.pw n)
  · have := (h.pw M).mul (k.pw n)
    simp only [← mul_pow, one_mul, mul_one] at this
    have := this.fin one_ne_zero (by rw [w]; simp [o])
    simpa using eq_neg_of_add_eq_zero_left this
theorem exists_left_eigenvector_of_log_charpoly_root {m : ℕ} {g L : Matrix (Fin m) (Fin m) ℂ_[p]} (h : hasPrimePowerDerivative p (g ^ p ^ ·) 1 L) {a} (r : L.charpoly.IsRoot a) : ∃ v ≠ 0, ∃ α : ℂ_[p], v ᵥ* g = α • v ∧ hasPrimePowerDerivative p (α ^ p ^ ·) 1 a := by
  have c : g * L = L * g := by
    have := (hasPrimePowerDerivative.cst g).mul h
    simp only [← pow_succ', mul_one, zero_add] at this
    have k := h.mul (hasPrimePowerDerivative.cst g)
    simp only [← pow_succ, one_mul, add_zero] at k
    exact tendsto_nhds_unique this k
  let K := End.eigenspace (vecMulLinear L) a
  have m : ∀ v, v ∈ K ↔ v ᵥ* L = a • v := fun v => End.mem_eigenspace_iff
  obtain ⟨v, v0, hv⟩ := exists_vecMul_eq_zero_iff.2 ((eval_charpoly L a).symm.trans r)
  have : Nontrivial K := ⟨⟨⟨v, (m v).2 (by rw [vecMul_sub, sub_eq_zero] at hv; rw [← hv]; ext; simp [vecMul_diagonal, mul_comm])⟩, 0, fun e => v0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨α, hα⟩ := End.exists_eigenvalue ((vecMulLinear g).restrict (p := K) (q := K) fun v u => (m _).2 (by
    rw [vecMulLinear_apply, vecMul_vecMul, c, ← vecMul_vecMul, (m v).1 u, smul_vecMul]))
  obtain ⟨x, hx⟩ := hα.exists_hasEigenvector
  have x0 : x.1 ≠ 0 := fun e => hx.2 (Subtype.ext e)
  have e : x.1 ᵥ* g = α • x.1 := congrArg Subtype.val hx.apply_eq_smul
  have pw : ∀ N, x.1 ᵥ* g ^ N = α ^ N • x.1 := fun N => by
    induction N with
    | zero => simp
    | succ N q => rw [pow_succ, ← vecMul_vecMul, q, smul_vecMul, e, smul_smul, pow_succ]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  let f : Matrix _ _ ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p] := (x.1 i)⁻¹ • LinearMap.proj i ∘ₗ vecMulBilin ℂ_[p] ℂ_[p] x.1
  have k : ∀ M (b : ℂ_[p]), x.1 ᵥ* M = b • x.1 → f M = b := fun M b u => show (x.1 i)⁻¹ • (x.1 ᵥ* M) i = b by
    rw [u, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm b, inv_mul_cancel_left₀ hi]
  have := h.lin f f.continuous_of_finiteDimensional
  simp only [k _ _ (pw _), k 1 1 (by simp), k _ _ ((m _).1 x.2)] at this
  exact ⟨_, x0, α, e, this⟩
theorem exists_eigenvector_mem_of_eigenfunctional {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V] (T : End ℂ_[p] V) (U : Submodule ℂ_[p] V) (f : V →ₗ[ℂ_[p]] ℂ_[p]) (β : ℂ_[p])
    (h : ∀ A ∈ U, T A ∈ U ∧ f (T A) = β * f A) {A} (m : A ∈ U) (o : f A ≠ 0) : ∃ A ∈ U, A ≠ 0 ∧ T A = β • A := by
  by_contra! H
  obtain ⟨B, hB⟩ := (LinearMap.injective_iff_surjective (f := (T - β • 1).restrict (p := U) (q := U) fun A m => U.sub_mem (h A m).1 (U.smul_mem _ m))).1
    ((injective_iff_map_eq_zero _).2 fun B u => Subtype.ext (by_contra fun n => H _ B.2 n (sub_eq_zero.1 (congrArg Subtype.val u)))) ⟨A, m⟩
  obtain rfl : T B - β • B.1 = A := congrArg Subtype.val hB
  exact o (by rw [map_sub, (h _ B.2).2, map_smul, smul_eq_mul, sub_self])
theorem matrix_pow_size_eq_zero_of_isNilpotent {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsNilpotent M) : M ^ n = 0 := by
  simpa [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] using M.aeval_self_charpoly
theorem isNilpotent_bc_sub_one_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ_[p]} : IsNilpotent (bc M - 1) ↔ IsNilpotent (M - 1) := by
  rw [← IsNilpotent.map_iff (f := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix) (r := M - 1) (map_injective (algebraMap ℚ_[p] ℂ_[p]).injective), map_sub, map_one]; rfl
theorem isNilpotent_adjoint_subquotient_sub_one {n m : ℕ} {g g' : Matrix (Fin n) (Fin n) ℂ_[p]} (a : IsNilpotent (g - 1)) (b : IsNilpotent (g' - 1)) (U : Submodule ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p])) (π : _ →ₗ[ℂ_[p]] Fin m → ℂ_[p])
    (s : ∀ v, ∃ A ∈ U, π A = v) {M : Matrix (Fin m) (Fin m) ℂ_[p]} (h : ∀ A ∈ U, g * A * g' ∈ U ∧ π (g * A * g') = M *ᵥ π A) : IsNilpotent (M - 1) := by
  let T := LinearMap.mulLeft ℂ_[p] (g - 1) * LinearMap.mulRight ℂ_[p] g' + LinearMap.mulRight ℂ_[p] (g' - 1)
  have e : ∀ A, T A = g * A * g' - A := fun A => by simp [T, sub_mul, mul_sub, mul_assoc]
  obtain ⟨k, hk⟩ : IsNilpotent T := Commute.isNilpotent_add (LinearMap.ext fun A => by simp [sub_mul, mul_sub, mul_assoc])
    ((LinearMap.commute_mulLeft_right ..).isNilpotent_mul_right ((LinearMap.isNilpotent_mulLeft_iff ..).2 a)) ((LinearMap.isNilpotent_mulRight_iff ..).2 b)
  have : ∀ i, ∀ A ∈ U, π ((T ^ i) A) = (M - 1) ^ i *ᵥ π A := fun i => by
    induction i with
    | zero => simp
    | succ i q => intro A u; rw [pow_succ, End.mul_apply, e, q _ (U.sub_mem (h A u).1 u), map_sub, (h A u).2, pow_succ, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  refine ⟨k, toLin'.injective (LinearMap.ext fun v => ?_)⟩
  obtain ⟨A, u, rfl⟩ := s v
  rw [toLin'_apply, ← this k A u, hk]; simp
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {n : ℕ} (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p])
def padicComplexMatrixRep : Z.E →* Matrix (Fin n) (Fin n) ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ
theorem baseChange_eq_padicComplexMatrixRep (e) : bc (ρ e) = padicComplexMatrixRep ρ e := rfl
variable {ρ}
theorem hasPrimePowerDerivative_padicComplexMatrixRep_pow (c : Continuous ρ) (k : Z.κ.ker ≤ ρ.ker) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : hasPrimePowerDerivative p (padicComplexMatrixRep ρ e ^ p ^ ·) 1 (lm p (padicComplexMatrixRep ρ e)) := by
  obtain ⟨A, -, a, t⟩ := k_lm c k s
  exact (show lm p (padicComplexMatrixRep ρ e) = bc A from a) ▸ t
theorem padicComplexMatrixRep_conj_mem_log_span {D : Subgroup Z.E} {m : ℕ} (h : ∀ d ∈ D, (padicComplexMatrixRep ρ d - 1) ^ m = 0) {e} (c : ∀ d ∈ D, e * d * e⁻¹ ∈ D) {A} (a : A ∈ ul ρ D) : padicComplexMatrixRep ρ e * A * padicComplexMatrixRep ρ e⁻¹ ∈ ul ρ D := by
  induction a using Submodule.span_induction with
  | mem A a =>
    obtain ⟨d, u, rfl⟩ := a
    refine Submodule.subset_span ⟨_, c d u, ?_⟩
    have := ((hasPrimePowerDerivative.cst (padicComplexMatrixRep ρ e)).mul (hasPrimePowerDerivative_unipotentLog (p := p) (h d u))).mul (hasPrimePowerDerivative.cst (padicComplexMatrixRep ρ e⁻¹))
    simp only [← map_pow, ← map_mul, mul_one, mul_inv_cancel, map_one, zero_add, mul_zero, add_zero, ← conj_pow] at this
    simp only [baseChange_eq_padicComplexMatrixRep, (hasPrimePowerDerivative_unipotentLog (h d u)).lm]
    exact hasPrimePowerDerivative.lm (by simpa only [map_pow] using this)
  | zero => simp
  | add A B _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
  | smul t A _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ a
theorem mem_geometricInertiaClosure {P I : Subgroup Z.E} (i : I ∈ 𝓦) {e} (a : e ∈ P) (b : Z.pr e = 1) (c : e ∈ I) : e ∈ GeometricInertiaClosure 𝓦 P := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨a, b, I, i, c⟩)
theorem geometricInertiaClosure_induction {P : Subgroup Z.E} (C : Set Z.E) (c : IsClosed C) (o : 1 ∈ C) (h : ∀ I ∈ 𝓦, ∀ e ∈ I, e ∈ P → Z.pr e = 1 → ∀ y ∈ GeometricInertiaClosure 𝓦 P, y ∈ C → e * y ∈ C) : ∀ d ∈ GeometricInertiaClosure 𝓦 P, d ∈ C :=
  fun _ m => closure_minimal (fun _ u => Subgroup.closure_induction_left (p := fun x _ => x ∈ C) o (by rintro x ⟨a, b, I, i, w⟩ y v; exact h I i x w a b y (Subgroup.le_topologicalClosure _ v))
    (by rintro x ⟨a, b, I, i, w⟩ y v; exact h I i _ (inv_mem w) (inv_mem a) (by rw [map_inv, b, inv_one]) y (Subgroup.le_topologicalClosure _ v)) u) c m
theorem conj_mem_Dp {P : Subgroup Z.E} [N : P.Normal] (h : ∀ I ∈ 𝓦, ∀ e, I.map (MulAut.conj e).toMonoidHom ∈ 𝓦) (e) : ∀ d ∈ GeometricInertiaClosure 𝓦 P, e * d * e⁻¹ ∈ GeometricInertiaClosure 𝓦 P :=
  geometricInertiaClosure_induction {d | e * d * e⁻¹ ∈ GeometricInertiaClosure 𝓦 P} ((Subgroup.isClosed_topologicalClosure _).preimage (f := fun d => e * d * e⁻¹) (by fun_prop)) (by simp) fun I i x w a b y _ v => by
    simpa [mul_assoc] using mul_mem (mem_geometricInertiaClosure (h I i e) (N.conj_mem x a e) (by simp [b]) ⟨x, w, rfl⟩) v
theorem exists_pow_mem_geometricInertiaClosure (P : OpenNormalSubgroup Z.E) {I} (i : I ∈ 𝓦) {e} (b : Z.pr e = 1) (c : e ∈ I) : ∃ N : ℕ, N ≠ 0 ∧ e ^ N ∈ GeometricInertiaClosure 𝓦 P :=
  ⟨_, Subgroup.index_ne_zero_of_finite (hH := P.toOpenSubgroup.toSubgroup.quotient_finite_of_isOpen P.isOpen), mem_geometricInertiaClosure i (Subgroup.pow_index_mem _ e) (by simp [b]) (pow_mem c _)⟩
theorem hm_ch_of_h2 {e : Z.E} (h : Z.H2 e) : HasMultiplier₂ (Z.κ e) (ch e) := ⟨(k_con Z).comp (.prodMk_right e), (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul Y.a Y.b (Z.κ e) _).1 h⟩
theorem hasPrimePowerDerivative_character_pow (h : ∀ e, Z.H2 e) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : hasPrimePowerDerivative p (zC p (ch e) ^ p ^ ·) 1 (lm p (zC p (ch e))) := by
  let ρ : Z.E →* Matrix (Fin 1) (Fin 1) ℚ_[p] := ((scalar (Fin 1)).comp PadicInt.Coe.ringHom).toMonoidHom.comp ((Units.coeHom _).comp (padicCyclotomicChar.comp Z.pr))
  have := (hasPrimePowerDerivative_padicComplexMatrixRep_pow (ρ := ρ) (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtype_val.comp (padicCyclotomicChar_cont.comp Z.con.2.2))) (fun e m => by
    have : ((ch e : ℤ_[p]ˣ) : ℤ_[p]) = 1 := multiplier_unique_of_form_scaling (hm_ch_of_h2 (h e)) fun l l' _ _ => by rw [show Z.κ e = 1 from m, one_mul]; rfl
    exact (congrArg ((scalar (Fin 1)).comp PadicInt.Coe.ringHom) this).trans (map_one _)) s).lin (entryLinearMap ℂ_[p] _ 0 0) (LinearMap.continuous_of_finiteDimensional _)
  have t : hasPrimePowerDerivative p (zC p (ch e) ^ p ^ ·) 1 _ := this.congr fun j => by
    simp only [← map_pow, ← Units.val_pow_eq_pow_val]; rfl
  exact t.lm ▸ t
theorem exists_pow_projection_eq_of_eventually {I : Subgroup Z.E} (c : IsClosed (I : Set Z.E)) (o : ∀ᶠ σ : padicInertiaSubgroup p in 𝓝 1, σ.1 ∈ I.map Z.pr) {s} (m : Z.pr s ∈ padicInertiaSubgroup p) {R : Z.E × Z.E → Prop} (h : ∀ᶠ z in 𝓝 1, R z) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ t ∈ I, Z.pr (s ^ N) = Z.pr t ∧ R (s ^ N, t) := by
  obtain ⟨u, l, t⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_one_atTop_pow s)
  have t' : Tendsto (fun N => Z.pr (s ^ N)) u (𝓝 1) := map_one Z.pr ▸ (Z.con.2.2.tendsto 1).comp t
  have e := (tendsto_subtype_rng (f := fun N => (⟨Z.pr (s ^ N), map_pow Z.pr s N ▸ pow_mem m N⟩ : padicInertiaSubgroup p)) (x := (1 : padicInertiaSubgroup p))).2 t' o
  have : ∀ N, ∃ y ∈ I, Z.pr (s ^ N) ∈ I.map Z.pr → Z.pr y = Z.pr (s ^ N) := fun N => by
    by_cases a : Z.pr (s ^ N) ∈ I.map Z.pr
    · exact a.imp fun y b => ⟨b.1, fun _ => b.2⟩
    · exact ⟨1, one_mem _, fun b => (a b).elim⟩
  choose y yI hy using this
  have e' : ∀ᶠ N in u, Z.pr (y N) = Z.pr (s ^ N) := Eventually.mono e fun N a => hy N a
  obtain ⟨x, xI, a⟩ := c.isCompact.ultrafilter_le_nhds (u.map y) (le_principal_iff.2 (.of_forall yI : ∀ᶠ N in u, y N ∈ I))
  have a : Tendsto y u (𝓝 x) := a
  have x1 : Z.pr x = 1 := tendsto_nhds_unique_of_eventuallyEq ((Z.con.2.2.tendsto x).comp a) t' e'
  have b := a.mul_const x⁻¹
  rw [mul_inv_cancel] at b
  obtain ⟨N, n, d, f⟩ := (((eventually_ne_atTop 0).filter_mono l).and (e'.and ((t.prodMk_nhds b).eventually h))).exists
  exact ⟨N, n, _, mul_mem (yI N) (inv_mem xI), by rw [map_mul, map_inv, x1, d]; simp, f⟩
end ProPGrothendieck.SO.F
