import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Polynomial PadicInt ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
theorem bd_map {Q A B : Type} [Mul Q] [AddGroup A] [AddGroup B] (u : A →+ B) (f : Q → A) (l : List Q) (y) : IteratedDifference₂ l (u ∘ f) y = u (IteratedDifference₂ l f y) := by
  induction l generalizing y with
  | nil => rfl
  | cons x l i => simp only [IteratedDifference₂, i, map_sub]
theorem end_comm_iterated_difference {K Q : Type} [Field K] [Mul Q] (S : Module.End K (Q → K)) (F : Q → Q → K) (l : List Q) (x y) :
    S (fun v => IteratedDifference₂ l (F v) y) x = IteratedDifference₂ l (fun w => S (fun v => F v w) x) y := by
  induction l generalizing y with
  | nil => rfl
  | cons a l i => exact (congrFun (S.map_sub (fun v => IteratedDifference₂ l (F v) (a * y)) fun v => IteratedDifference₂ l (F v) y) x).trans (congrArg₂ (· - ·) (i _) (i _))
theorem bd_core {K Q : Type} [Field K] (M : Submodule K (Q → K)) [FiniteDimensional K M] (T : Module.End K (Q → K)) (F : Q → Q → K) (h : ∀ x, F x ∈ M)
    (z : K) (r : ∀ x y, z * F x y = T (fun v => F v y) x + T (F x) y) (q : K[X]) (x y) : aeval T q (F x) y = aeval T (q.comp (C z - X)) (fun v => F v y) x := by
  have pw (n : ℕ) : ∀ x y, (T ^ n) (F x) y = ((algebraMap K _ z - T) ^ n) (fun v => F v y) x := by
    induction n with
    | zero => intros; rfl
    | succ n i =>
      intro x y
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, show (T ^ n) (F x) = _ from funext (i x), ← end_apply_comm_of_finiteDimensional M F h]
      refine congrFun (congrArg _ (funext fun v => ?_)) x
      simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, r v y]; ring
  rw [aeval_comp, map_sub, aeval_C, aeval_X]
  induction q using Polynomial.induction_on' with
  | add q s i j => simp [i, j]
  | monomial n c => simp [aeval_monomial, pw]
theorem mem_of_isSemisimple_of_eigenvectors_mem {K n : Type} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n] {A : Matrix n n K} (h : Module.End.IsSemisimple (toLin' A)) (W : Submodule K (n → K))
    (e : ∀ (z : K) v, A *ᵥ v = z • v → v ∈ W) (v) : v ∈ W := by
  have : v ∈ ⨆ z, Module.End.maxGenEigenspace (toLin' A) z := by rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  refine (iSup_le fun z v g => e z v ?_ : _ ≤ W) this
  rw [h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at g
  exact Module.End.mem_eigenspace_iff.1 g
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem norm_aeval_mulVec_le (q : ℂ_[p][X]) : ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (T : Matrix n n ℂ_[p]) (B : ℝ), 1 ≤ B → (∀ v, ‖T *ᵥ v‖ ≤ B * ‖v‖) →
    ∀ v, ‖aeval T q *ᵥ v‖ ≤ C * B ^ A * ‖v‖ := by
  induction q using Polynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun n _ _ T B _ _ v => by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec, norm_smul]⟩
  | add f g i j =>
    obtain ⟨C, A, c, i⟩ := i
    obtain ⟨C', A', c', j⟩ := j
    refine ⟨C + C', A + A', by positivity, fun n _ _ T B b h v => ?_⟩
    rw [map_add, add_mulVec, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((i n T B b h v).trans ?_) ((j n T B b h v).trans ?_)) <;> gcongr <;> omega
  | monomial k a i =>
    obtain ⟨C, A, c, i⟩ := i
    refine ⟨C, A + 1, c, fun n _ _ T B b h v => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, pow_succ, ← mul_assoc, mul_assoc _ B]
    exact (i n T B b h _).trans (mul_le_mul_of_nonneg_left (h v) (by positivity))
theorem iterated_difference_eq_zero_of_layer {N : Subgroup X.Q} (nN : N.Normal) {L : ℕ} (ly : IsDifferenceNilpotentLayer N L) (c : ℕ) : ∀ h : X.Q → ZMod p, (∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ N) → IteratedDifference₂ l h = 0) →
    ∀ m : List X.Q, m.length = c * L → IteratedDifference₂ m h = 0 := by
  induction c with
  | zero => intro h K m a; rw [show h = 0 from K [] rfl (by simp), B.iteratedDifference_zero₅]
  | succ c i =>
    intro h K m a
    rw [← m.take_append_drop L, B.dl_append]
    refine ly _ (fun y q n => ?_) _ (by simp [a, add_mul])
    have := i ((fun v => h (v * q)) - h) (fun l u v => by
      rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃]
      funext y
      simpa [IteratedDifference₂] using congrFun (K (y * q * y⁻¹ :: l) (by simp [u]) (by simpa [nN.conj_mem q n y] using v)) y) (m.drop L) (by simp [a, add_mul])
    rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃] at this
    exact sub_eq_zero.1 (congrFun this y)
theorem bd_up {N : Subgroup X.Q} (nN : N.Normal) {L c : ℕ} (ly : IsDifferenceNilpotentLayer N L) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {x : ι → X.Q}
    (tf : TransformsBy ρ φ) (pl : ∀ v, SurfaceGroupOuterActions.IsKilledByAugmentationPower N c (cb φ v)) (hx : ∀ i j, φ i (x j) = if i = j then 1 else 0) (b : ∀ i q, ‖φ i q‖ ≤ 1) : C.Up ρ (c * L) := by
  refine ⟨fun s i j => by simpa [hx] using (congrArg norm ((tf.2 j).2 s (x i))).ge.trans (b j _), fun l n i j => ?_⟩
  have key (l : List X.E) : ∀ k, l.length + k = c * L → ∃ f : X.Q → ℤ_[p], Continuous f ∧ (∀ q, (f q : ℚ_[p]) = ∑ i, (l.map fun s => ρ s - 1).prod i j * φ i q) ∧
      ∀ m : List X.Q, m.length = k → IteratedDifference₂ m (toZMod ∘ f) = 0 := by
    induction l with
    | nil =>
      intro k n
      let f : X.Q → ℤ_[p] := fun q => ⟨φ j q, b j q⟩
      let u := (algebraMap ℚ_[p] ℂ_[p]).comp (Coe.ringHom (p := p))
      refine ⟨f, (tf.2 j).1.subtype_mk _, fun q => by simp [f, one_apply], fun m a => iterated_difference_eq_zero_of_layer nN ly c _ (fun l r s => funext fun y => ?_) m (by simpa [a] using n)⟩
      have := congrFun ((pl (Pi.single j 1)).2 l r s) y
      rw [show cb φ (Pi.single j 1) = u.toAddMonoidHom ∘ f by funext q; simp [cb, Pi.single_apply, Algebra.smul_def, u, f]; rfl, bd_map] at this
      refine (bd_map (toZMod (p := p)).toAddMonoidHom f l y).trans ?_
      rw [show IteratedDifference₂ l f y = 0 from Subtype.ext (show Coe.ringHom _ = 0 by simpa [u] using this)]
      simp
    | cons s l ih =>
      intro k n
      obtain ⟨f, c, v, K⟩ := ih (k + 1) (by simp at n; omega)
      refine ⟨f ∘ X.κ s⁻¹ - f, (c.comp (continuous_action_map _)).sub c, fun q => ?_, fun m a => ?_⟩
      · rw [List.map_cons, List.prod_cons, sub_mul, one_mul]
        simp only [Pi.sub_apply, Function.comp, PadicInt.coe_sub, v, (tf.2 _).2, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_left_comm]
      · rw [← iteratedDifference_comp_action_sub_eq_zero s⁻¹ k _ (isLocallyConstant_toZMod₃.comp_continuous c) K m a]
        congr 1
        exact funext fun y => map_sub _ _ _
  obtain ⟨f, -, v, K⟩ := key l 0 n
  have := toZMod_eq_zero_iff_norm_lt_one.1 (congrFun (K [] rfl) (x i))
  rw [PadicInt.norm_def, v] at this
  simpa [hx] using this
theorem bd_bas {N : Subgroup X.Q} (st : IsOpenActionStableSubgroup N) (c : ℕ) : ∃ (d : ℕ) (ρ : _) (φ : Fin d → _) (x : Fin d → X.Q), TransformsBy ρ φ ∧ (∀ i j, φ i (x j) = if i = j then 1 else 0) ∧ (∀ i q, ‖φ i q‖ ≤ 1) ∧
    (∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower N c f → ∃ v, f = cb φ v) ∧ ∀ v, SurfaceGroupOuterActions.IsKilledByAugmentationPower N c (cb φ v) := by
  obtain ⟨d, ρ, φ, t, -, h, h'⟩ := ((openImage_an_holds p X).2 N c st.1).2.2
  obtain ⟨d', ρ', φ', x, t', sp, hx, b⟩ := basisDualToPoints_holds p X (.span _ (Set.range φ)) (.span_of_finite _ (Set.finite_range _)) fun f m => by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
    refine ⟨by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (t.2 i).1.const_smul _, fun e => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨ρ e⁻¹ *ᵥ a, funext fun q => ?_⟩⟩
    have := congrArg (· ⬝ᵥ a) (vecMul_of_transformsBy t e⁻¹ q)
    simp only [← dotProduct_mulVec, inv_inv] at this
    simpa [dotProduct, mul_comm] using this
  have ch {m n : ℕ} (ψ : Fin m → X.Q → ℚ_[p]) (ψ' : Fin n → X.Q → ℚ_[p]) (e : Submodule.span ℚ_[p] (Set.range ψ) = .span _ (Set.range ψ')) (v) : ∃ w, cb ψ v = cb ψ' w := by
    choose a e using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (e ▸ Submodule.subset_span ⟨i, rfl⟩ : ψ i ∈ Submodule.span ℚ_[p] (Set.range ψ'))
    refine ⟨fun k => ∑ i, a i k • v i, funext fun q => ?_⟩
    simp only [cb, ← e, Finset.sum_apply, Finset.sum_smul, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm]
    exact Finset.sum_comm
  refine ⟨d', ρ', φ', x, t', hx, b, fun f m => ?_, fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := h f m
    exact ch _ _ sp.symm v
  · obtain ⟨w, e⟩ := ch _ _ sp v
    exact e ▸ h' st.2 w
end ProPGrothendieck.IR
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Polynomial ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def bdF (N : Subgroup X.Q) (f : X.F) (x : X.Q) : X.F := subgroupCharFunction N x • IteratedDifference₂ [x] f
section
variable {N : Subgroup X.Q} {c : ℕ} {f : X.F}
theorem bd_mem (h : SurfaceGroupOuterActions.IsKilledByAugmentationPower N (c + 1) f) (x) : bdF N f x ∈ evP N c := by
  by_cases m : x ∈ N
  · refine Submodule.smul_mem _ _ ⟨(h.1.comp (continuous_const.mul continuous_id)).sub h.1, fun l u v => ?_⟩
    rw [← B.dl_append]
    exact h.2 _ (by simp [u]) (by simpa [or_imp, forall_and, m] using v)
  · simp [bdF, subgroupCharFunction, m]
theorem bd_low (h : Continuous f) (e : ∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ N) → ∀ x y, IteratedDifference₂ l (bdF N f x) y = 0) : SurfaceGroupOuterActions.IsKilledByAugmentationPower N (c + 1) f := ⟨h, fun l u v => by
  obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at u)
  funext y
  simpa [bdF, subgroupCharFunction, v x (by simp), B.dl_append] using e l (by simpa using u) (fun z n => v z (by simp [n])) x y⟩
theorem bd_ho (o : IsOpen (N : Set X.Q)) (h : SurfaceGroupOuterActions.IsKilledByAugmentationPower N (c + 2) f) {l : List X.Q} (u : l.length = c) (v : ∀ x ∈ l, x ∈ N) (y) : IsZeroExtendedHom N fun x => IteratedDifference₂ l (bdF N f x) y := by
  refine ⟨?_, fun x m => by simp [bdF, subgroupCharFunction, m, B.iteratedDifference_zero₅], fun a m b n => ?_⟩
  · clear u v
    induction l generalizing y with
    | nil => exact (isLocallyConstant_subgroupCharFunction o).continuous.mul ((h.1.comp (continuous_id.mul continuous_const)).sub continuous_const)
    | cons x l i => exact (i _).sub (i _)
  have : IteratedDifference₂ [a * b] f = IteratedDifference₂ [b, a] f + (IteratedDifference₂ [a] f + IteratedDifference₂ [b] f) := funext fun y => by simp only [IteratedDifference₂, Pi.add_apply, mul_assoc]; ring
  simp only [bdF, subgroupCharFunction, m, n, N.mul_mem m n, if_true, one_smul]
  rw [this, B.iteratedDifference_add₄, B.iteratedDifference_add₄, ← B.dl_append, h.2 _ (by simp [u]) (by simpa [or_imp, forall_and, m, n] using v), zero_add, Pi.add_apply]
end
theorem bd_op {w ν} (nt : IsNaturalTensorDerivation X.χ w ν) : ∃ T : X.F →ₗ[ℂ_[p]] X.F, IsInducedOperator ν T ∧ ∀ N, IsOpenActionStableSubgroup N → (∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower N 1 f → T f = 0) ∧ ∀ c f, SurfaceGroupOuterActions.IsKilledByAugmentationPower N c f → Continuous (T f) ∧
    ∀ x y, bdF N (T f) x y = T (fun v => bdF N f v y) x + T (bdF N f x) y := by
  obtain ⟨T, oT, hT, -⟩ := inducedOperatorExists_holds p X w ν nt
  refine ⟨T, oT, fun N st => ?_⟩
  have o := st.1
  have z (f) (h : SurfaceGroupOuterActions.IsKilledByAugmentationPower N 1 f) : T f = 0 := (hT N 1 f f o h h).2.2 ((IsLocallyConstant.iff_exists_open _).2 fun y => ⟨(· * y⁻¹) ⁻¹' N, o.preimage (continuous_id.mul continuous_const), by simp,
    fun v m => by simpa [IteratedDifference₂, sub_eq_zero] using congrFun (h.2 [v * y⁻¹] rfl (by simpa using m)) y⟩)
  refine ⟨z, fun c f h => ⟨(hT N c f f o h h).1.1, fun x y => ?_⟩⟩
  obtain ⟨-, a, b⟩ := hT N (c + 1) (subgroupCharFunction N) (fun v => f (v * y)) o (degreeBelow_subgroupCharFunction o c) (polynomialOnSubgroup_mono (c := c) ⟨h.1.comp (continuous_id.mul continuous_const), fun l u v => by
    rw [B.iteratedDifference_mul_right₃, h.2 l u v]; rfl⟩ le_rfl (by omega))
  rw [show (fun v => bdF N f v y) = subgroupCharFunction N * (fun v => f (v * y)) - f y • subgroupCharFunction N by funext v; simp [bdF, IteratedDifference₂]; ring, map_sub, map_smul, a, b (isLocallyConstant_subgroupCharFunction o), bdF, bdF, map_smul,
    show IteratedDifference₂ [x] f = (fun v => f (x * v)) - f from rfl, map_sub]
  simp [IteratedDifference₂, (cm_of openImage_an_holds layerCohomology_holds p X w ν T N c f nt oT o h).2 x y]
  ring
theorem bd_holds : NilpotentOperatorBounded := by
  intro p _ X H s Θ ⟨oH, cs, _, nt, sn⟩ ν T0 np nv o0 k1 uu
  obtain ⟨T, oT, hT⟩ := bd_op nv
  obtain ⟨D, oD, hD⟩ := bd_op (w := 1 - 0) (ν := fun ι _ _ ρ => Θ ι ρ - ν ι ρ) ⟨fun ρ h => congrArg₂ (· - ·) (nt.1 ρ h) (nv.1 ρ h), fun ι κ _ _ _ _ ρ ρ' a b =>
    ⟨fun A e => by rw [Matrix.mul_sub, Matrix.sub_mul, tensorDerivation_intertwine nt a b A e, tensorDerivation_intertwine nv a b A e], fun r e => by
      beta_reduce
      rw [(nt.2 ι κ ρ ρ' a b).2 r e, (nv.2 ι κ ρ ρ' a b).2 r e]; ext; simp; ring⟩⟩
  have ss {d} {ρ : _} {φ : Fin d → _} (t : TransformsBy ρ φ) (g : ℂ_[p][X]) (e : ∀ (z : ℂ_[p]) v, (Θ _ ρ - ν _ ρ) *ᵥ v = z • v → D (cb φ v) = z • cb φ v → cb φ v ≠ 0 → g.IsRoot z) (v) :
      aeval D g (cb φ v) = 0 := mem_of_isSemisimple_of_eigenvectors_mem (np _ ρ).2.2 (LinearMap.ker (aeval D g ∘ₗ ntL φ)) (fun z v h => by
    have k : D (cb φ v) = z • cb φ v := (oD _ ρ φ t v).trans ((congrArg _ h).trans ((ntL φ).map_smul z v))
    by_cases n : cb φ v = 0
    · exact (congrArg (aeval D g) n).trans (map_zero _)
    · exact (Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 k, n⟩).trans (by rw [e z v h k n, zero_smul])) v
  obtain ⟨-, d', ρ', φ', t', m'⟩ := (layerCohomology_holds.1 p X ⊤).2 ⟨isOpen_univ, fun _ _ _ => trivial⟩
  have ho (N) (st : IsOpenActionStableSubgroup N) (f) (h : IsZeroExtendedHom N f) : T f = 0 ∧ aeval D (Θ _ ρ').charpoly f = 0 := by
    obtain ⟨-, d, ρ, φ, t, m⟩ := (layerCohomology_holds.1 p X N).2 st
    obtain ⟨-, -, -, -, -, inj, hh, -⟩ := layerCohomology_holds.2 p X _ ρ φ N t m
    obtain ⟨x, rfl⟩ := (hh f).2 h
    refine ⟨by rw [oT _ ρ φ t, ← o0 _ ρ φ t, k1 N _ st.1 h], ss t _ (fun z v e _ n => by_contra fun r => n ?_) x⟩
    rw [sub_mulVec, show ν _ ρ *ᵥ v = 0 from inj (by rw [← o0 _ ρ φ t, k1 N _ st.1 ((hh _).1 ⟨v, rfl⟩)]; exact (ntL φ).map_zero.symm), sub_zero] at e
    rw [(generalized_eigenvalue_descent_key layerCohomology_holds averaging_holds₂ nt uu t m t' m' z fun u g => by_contra fun n => r ?_).1 v (generalizedEigenvector_iff_mem_maxGenEigenspace.2 (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 e)))]
    · exact (ntL φ).map_zero
    rw [← charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact (Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (k := ⊤) (by simp)).1 ((Submodule.ne_bot_iff _).2 ⟨u, generalizedEigenvector_iff_mem_maxGenEigenspace.1 g, n⟩)
  have nil (N) (st : IsOpenActionStableSubgroup N) (c) : ∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower N (c + 1) f → SurfaceGroupOuterActions.IsKilledByAugmentationPower N c (T f) := by
    induction c with
    | zero => intro f h; rw [(hT N st).1 f h]; exact (evP N 0).zero_mem
    | succ c i =>
      intro f h
      refine bd_low ((hT N st).2 _ f h).1 fun l u v x y => ?_
      rw [show bdF N (T f) x = (fun y => T (fun v => bdF N f v y) x) + T (bdF N f x) from funext (((hT N st).2 _ f h).2 x), B.iteratedDifference_add₄, (i _ (bd_mem h x)).2 l u v, add_zero, ← end_comm_iterated_difference,
        (ho N st _ (bd_ho st.1 h u v y)).1, Pi.zero_apply]
  have kil (c) : ∃ g : ℂ_[p][X], g ≠ 0 ∧ ∀ N, IsOpenActionStableSubgroup N → ∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower N (c + 1) f → aeval D g f = 0 := by
    induction c with
    | zero => exact ⟨Polynomial.X, X_ne_zero, fun N st f h => by rw [aeval_X, (hD N st).1 f h]⟩
    | succ c i =>
      classical
      obtain ⟨g, g0, i⟩ := i
      refine ⟨g * ∏ t ∈ (Θ _ ρ').charpoly.roots.toFinset, g.comp (Polynomial.X - C t), mul_ne_zero g0 (Finset.prod_ne_zero_iff.2 fun t _ => by
        rw [sub_eq_add_neg, ← C_neg]; exact comp_X_add_C_ne_zero_iff.2 g0), fun N st f h => ?_⟩
      obtain ⟨d, ρ, φ, -, t, -, -, b, b'⟩ := bd_bas st (c + 2)
      obtain ⟨v, rfl⟩ := b f h
      refine ss t _ (fun z v _ e n => by_contra fun r => ?_) v
      have h := b' v
      generalize cb φ v = f at *
      simp only [IsRoot, eval_mul, eval_prod, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at r
      obtain ⟨a, a', co⟩ : IsCoprime (Θ _ ρ').charpoly (g.comp (C z - Polynomial.X)) := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ ℂ_[p] _ _).2 fun t => by
        by_contra! e
        exact r.2 t (by simpa [(charpoly_monic _).ne_zero] using e.1) (by simpa [eval_comp] using e.2)
      have : FiniteDimensional ℂ_[p] (evP N (c + 1)) := Submodule.finiteDimensional_of_le (S₂ := (ntL φ).range) fun f m => let ⟨x, e⟩ := b f (polynomialOnSubgroup_mono m le_rfl (by omega)); ⟨x, e.symm⟩
      refine (smul_ne_zero r.1 n) ((Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, n⟩).symm.trans (i N st f (bd_low h.1 fun l u v x y => ?_)))
      have k : aeval D (g.comp (C z - Polynomial.X)) (fun x => IteratedDifference₂ l (bdF N f x) y) = 0 := funext fun x => by
        rw [end_comm_iterated_difference]
        simp only [← bd_core _ D (bdF N f) (bd_mem h) z (fun x y => by rw [← ((hD N st).2 _ f h).2, e]; simp [bdF, IteratedDifference₂]; ring), i N st _ (bd_mem h x)]
        exact congrFun (B.iteratedDifference_zero₅ l) y
      simpa [k, (ho N st _ (bd_ho st.1 h u v y)).2] using (congrArg (fun q => aeval D q (fun x => IteratedDifference₂ l (bdF N f x) y) x) co).symm
  intro c
  obtain ⟨g, g0, kil⟩ := kil c
  obtain ⟨P, -, hP⟩ := exists_polynomial_isFunctionalCalculus id (pow_ne_zero c g0)
  obtain ⟨C', A', c0, nm⟩ := norm_aeval_mulVec_le (Polynomial.X - P)
  obtain ⟨C1, A, hC⟩ := lp_holds.1 p H X.odd oH
  refine ⟨C' * (|C1| * c ^ A + 1) ^ A', A * A', fun N L f st ly pl f1 y => ?_⟩
  obtain ⟨d, ρ, φ, x, t, hx, b, sp, b'⟩ := bd_bas st c
  obtain ⟨v, rfl⟩ := sp f pl
  have ex (v k) : cb φ v (x k) = v k := by simp [cb, hx]
  have pw (k) : ∀ v, SurfaceGroupOuterActions.IsKilledByAugmentationPower N k (cb φ v) → ν _ ρ ^ k *ᵥ v = 0 := by
    induction k with
    | zero => intro v h; funext k; simpa [IteratedDifference₂, ex] using congrFun (h.2 [] rfl (by simp)) (x k)
    | succ k i => intro v h; rw [pow_succ, ← mulVec_mulVec]; exact i _ (oT _ ρ φ t v ▸ nil N st k _ h)
  have ge (z : ℂ_[p]) (v) (e : (Θ _ ρ - ν _ ρ) *ᵥ v = z • v) : aeval (Θ _ ρ) ((Polynomial.X - C z) ^ c) *ᵥ v = 0 := by
    rw [← pw c v (b' v)]
    generalize c = k
    induction k with
    | zero => simp
    | succ k i =>
      rw [pow_succ', map_mul, ← mulVec_mulVec, i, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_smul, ← e, mulVec_mulVec,
        mulVec_mulVec, ((np _ ρ).2.1.pow_right k).eq, ← sub_mulVec, ← mul_sub, sub_sub_cancel, pow_succ]
  have q0 : aeval (Θ _ ρ) (g ^ c) = 0 := toLin'.injective (LinearMap.ext (mem_of_isSemisimple_of_eigenvectors_mem (np _ ρ).2.2 (LinearMap.eqLocus _ _) fun z v e => by
    obtain rfl | n := eq_or_ne v 0
    · exact Submodule.zero_mem _
    have n' : cb φ v ≠ 0 := fun h => n (funext fun k => (ex v k).symm.trans (congrFun h _))
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 ((smul_eq_zero_iff_left n').1 ((Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
      ((oD _ ρ φ t v).trans ((congrArg _ e).trans ((ntL φ).map_smul z v))), n'⟩).symm.trans (kil N st _ (polynomialOnSubgroup_mono (b' v) le_rfl (by omega)))))
    rw [LinearMap.mem_eqLocus, toLin'_apply, mul_comm, mul_pow, map_mul, ← mulVec_mulVec, ge z v e, mulVec_zero, map_zero, LinearMap.zero_apply]))
  have en : aeval (Θ _ ρ) P = Θ _ ρ - ν _ ρ := toLin'.injective (LinearMap.ext (mem_of_isSemisimple_of_eigenvectors_mem (np _ ρ).2.2 (LinearMap.eqLocus _ _) fun z v e => (hP _ _ q0 z v ⟨c, ge z v e⟩).trans e.symm))
  have U := bd_up ((layerCohomology_holds.1 p X N).2 st).1 ly t b' hx b
  have bd := hC _ (ρ.comp s) (c * L) _ (t.1.comp cs) ⟨fun e => U.1 _, fun l e i j => by simpa [Function.comp_def] using U.2 (l.map s) (by simpa using e) i j⟩ (sn _ ρ t.1)
  have l1 : (1 : ℝ) ≤ (L + 1) ^ A := one_le_pow₀ (by simp)
  have := nm _ (Θ _ ρ) ((|C1| * c ^ A + 1) * (L + 1) ^ A) (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) l1) (fun v => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => (norm_mul_le _ _).trans (mul_le_mul ((bd k l).trans (by
      push_cast
      rw [mul_pow, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)).trans ?_
      gcongr <;> simp)) (norm_le_pi_norm v l) (norm_nonneg _) (by positivity))) v
  rw [map_sub, en, aeval_X, sub_sub_cancel, mul_pow, ← mul_assoc, ← pow_mul] at this
  rw [o0 _ ρ φ t]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_smul]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (b k y)).trans (norm_le_pi_norm _ k)).trans (this.trans (mul_le_of_le_one_right (by positivity)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ex v k ▸ f1 _)))
end ProPGrothendieck.IR
