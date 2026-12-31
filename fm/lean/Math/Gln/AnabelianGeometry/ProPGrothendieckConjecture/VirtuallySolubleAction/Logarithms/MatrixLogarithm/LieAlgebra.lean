import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TangentMaps

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
section
variable {F C n X : Type} [Field F] [Field C] [Algebra F C] [Fintype n] [DecidableEq n] (φ : n → X → F)
def lgF : (n → C) →ₗ[C] X → C := Fintype.linearCombination C fun i q => algebraMap F C (φ i q)
def lgM : Matrix n n F →ₐ[F] End C (n → C) := (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars F).comp (Algebra.ofId F C).mapMatrix
omit [DecidableEq n] in
theorem scalarCombination_apply (x : n → C) (q) : lgF φ x q = ∑ i, x i * algebraMap F C (φ i q) := by simp [lgF, Fintype.linearCombination_apply]
theorem baseChangeMulVec_apply (B : Matrix n n F) (x : n → C) (k) : lgM B x k = ∑ i, algebraMap F C (B k i) * x i := rfl
theorem matrixLogarithm_scalar_aux (s : F) (B : Matrix n n F) : lgM (C := C) (s • B) = algebraMap F C s • lgM B := by rw [map_smul, algebraMap_smul]
theorem dual_apply_algebraMap_mul (τ : Dual F C) (a : F) (z : C) : τ (algebraMap F C a * z) = a * τ z := by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem scalarCombination_baseChangeMulVec_dual (τ : Dual F C) (B : Matrix n n F) (x : n → C) (q) : lgF φ (lgM B fun i => algebraMap F C (τ (x i))) q = algebraMap F C (τ (lgF φ (lgM B x) q)) := by
  simp only [scalarCombination_apply, baseChangeMulVec_apply, map_sum, mul_comm _ (algebraMap F C (φ _ q)), dual_apply_algebraMap_mul, map_mul]
omit [DecidableEq n] in
theorem eq_zero_of_scalarCombination_eq_zero (h : LinearIndependent F φ) {x : n → C} (e : lgF φ x = 0) : x = 0 := funext fun i => (forall_dual_apply_eq_zero_iff F _).1 fun τ => Fintype.linearIndependent_iff.1 h (fun i => τ (x i)) (funext fun q => by
  simpa [scalarCombination_apply, mul_comm (x _), dual_apply_algebraMap_mul, mul_comm (τ _)] using congrArg τ (congrFun e q)) i
theorem sum_algebraMap_dual_mul_eq_zero {s : Finset X} {a z : X → C} (h : ∀ τ : Dual F C, ∑ i ∈ s, a i * algebraMap F C (τ (z i)) = 0) (π : Dual F C) : ∑ i ∈ s, algebraMap F C (π (a i)) * z i = 0 :=
  (forall_dual_apply_eq_zero_iff F _).1 fun τ => by simpa [mul_comm (a _), dual_apply_algebraMap_mul, mul_comm (τ _)] using congrArg π (h τ)
theorem sum_smul_mem_of_forall_dual {M : Type} [AddCommGroup M] [Module C M] (T : Submodule C M) (s : Finset X) (a : X → C) (m : X → M) (h : ∀ π : Dual F C, ∑ i ∈ s, algebraMap F C (π (a i)) • m i ∈ T) : ∑ i ∈ s, a i • m i ∈ T := by
  classical
  let b := Basis.ofVectorSpace F C
  convert T.sum_mem (t := s.biUnion fun i => (b.repr (a i)).support) fun j _ => T.smul_mem (b j) (h (b.coord j)) using 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i o => ?_
  rw [← Finset.sum_smul]
  congr 1
  conv_lhs => rw [← b.linearCombination_repr (a i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (a i)).support) o) (fun j c => c • b j) fun _ _ => zero_smul _ _]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem logarithmCondition_mono {O O' : Subgroup Q} {c c' : ℕ} {f : Q → ℂ_[p]} (h : lgP O c f) (a : O' ≤ O) (b : c ≤ c') : lgP O' c' f := ⟨h.1, fun l u v => by
  rw [← l.take_append_drop (c' - c), SurfaceGroupOuterActions.A.iteratedDifference_append, h.2 (l.drop _) (by simp; omega) fun x m => a (v x (List.mem_of_mem_drop m))]
  exact (SurfaceGroupOuterActions.iteratedDifferenceLinearMap _).map_zero⟩
theorem matrixLog_ho {O : Subgroup Q} {f : Q → ℂ_[p]} (h : IsZeroExtendedHom O f) : lgP O 2 f := ⟨h.1, fun l u v => funext fun y => by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 u
  have ha := v a (by simp)
  have hb := v b (by simp)
  by_cases m : y ∈ O
  · simp [IteratedDifference₂, h.2.2 b hb, m, mul_mem ha m]
  · simp [IteratedDifference₂, h.2.1, m, O.mul_mem_cancel_left ha, O.mul_mem_cancel_left hb]⟩
theorem exists_log_of_tendsto_pow_one {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] {u : M} (h : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1)) : ∃ A, laL p u A := by
  obtain ⟨m, e⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
  obtain ⟨B, b⟩ := exists_isLog_of_norm_sub_one_le e
  refine ⟨((p : ℚ_[p]) ^ m)⁻¹ • B, (tendsto_add_atTop_iff_nat m).1 ((Tendsto.const_smul b _).congr fun k => ?_)⟩
  rw [smul_smul, ← mul_inv, ← pow_add, ← pow_mul, ← pow_add, add_comm]
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → Q} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q}
theorem exists_lieAlgebra_of_matrix_logarithms (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) (con : Continuous fun z : E × Q => κ z.1 z.2) (sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (κ e)) {O : Subgroup Q} (o : IsOpen (O : Set Q)) (st : ∀ e, ∀ q ∈ O, κ e q ∈ O) (c : ℕ) :
    ∃ (d : ℕ) (φ : Fin d → Q → ℚ_[p]) (r A : E → Matrix (Fin d) (Fin d) ℚ_[p]) (𝔤 : Submodule ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p])), LinearIndependent ℚ_[p] φ ∧ (∀ f : Q → ℂ_[p], lgP O c f ↔ ∃ x, lgF φ x = f) ∧
      (∀ e, A e ∈ 𝔤 ∧ ∀ x : _ → ℂ_[p], lgF φ (lgM (r e) x) = lgF φ x ∘ κ e ∧ lgF φ (lgM (A e) x) = lg (κ e) (lgF φ x) ∧ ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (lgF φ x ((κ e ^ p ^ n) y) - lgF φ x y)) atTop (𝓝 (lg (κ e) (lgF φ x) y))) ∧
      ∀ B ∈ 𝔤, (∀ B' ∈ 𝔤, B * B' - B' * B ∈ 𝔤) ∧ ∃ (s : ℚ_[p]) (e : _), B = s • A e ∧ ∀ S : NonUnitalSubalgebra ℚ_[p] _, B ∈ S → r e - 1 ∈ S := by
  obtain ⟨d, ρ, R, φ, cR, h, li, k⟩ := exists_basis_over_subfield (SurfaceGroupOuterActions.M.mk_dense hP sf) o ℚ_[p] ℂ_[p] κ (fun e => (sm e).1) c st
  let M := SenTheoryCharts.Mx (Fin d) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]))
  have cρ : Continuous ρ := (cR.comp (continuous_pi fun q => con.comp (continuous_inv.prodMk continuous_const))).congr fun e => (h e).1.symm
  have ex : ∀ e, ∃ A : M, laL p (M := M) (ρ e⁻¹) A := fun e => exists_log_of_tendsto_pow_one (by
    have := (cR.tendsto _).comp (tendsto_pi_nhds.2 (tendsto_aut_pow_apply hP sf (sm e)))
    rw [show (R fun y => y) = 1 by rw [← map_one ρ, (h 1).1, inv_one, map_one]; rfl] at this
    exact this.congr fun n => Eq.trans (by rw [(h _).1, inv_pow, inv_inv, map_pow]; rfl) (map_pow ρ e⁻¹ _))
  choose A hA using ex
  have ac : ∀ e (x : _ → ℂ_[p]), lgF φ (lgM (ρ e⁻¹) x) = lgF φ x ∘ κ e := fun e x => funext fun q => by
    have := (h e⁻¹).2
    rw [inv_inv] at this
    simp only [Function.comp, scalarCombination_apply, baseChangeMulVec_apply, this, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨d, φ, fun e => ρ e⁻¹, A, tangentConeSubmodule (M := M) p ρ, li, fun f => (k f).trans (exists_congr fun x => by rw [funext (scalarCombination_apply φ x)]), fun e => ⟨log_mem_tangentCone (M := M) cρ (hA e), fun x => ?_⟩, fun B m => ⟨fun B' => commutator_mem_tangentCone (M := M) cρ m, ?_⟩⟩
  · have t y : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (lgF φ x ((κ e ^ p ^ n) y) - lgF φ x y)) atTop (𝓝 (lgF φ (lgM (A e) x) y)) := by
      have ct : Continuous fun B : Matrix (Fin d) (Fin d) ℚ_[p] => lgF φ (lgM B x) y := by
        simp only [scalarCombination_apply, baseChangeMulVec_apply]
        exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ => ((continuous_algebraMap _ _).comp (continuous_apply_apply k i)).mul continuous_const).mul continuous_const
      refine ((ct.tendsto _).comp (hA e)).congr fun n => ?_
      show lgF φ (lgM (((p : ℚ_[p]) ^ n)⁻¹ • (ρ e⁻¹ ^ p ^ n - 1 : Matrix (Fin d) (Fin d) ℚ_[p]) : Matrix (Fin d) (Fin d) ℚ_[p]) x) y = _
      rw [matrixLogarithm_scalar_aux, ← map_pow, inv_pow, map_sub, map_one, LinearMap.smul_apply, map_smul, LinearMap.sub_apply, map_sub, ac, map_inv₀, map_pow, map_pow, map_natCast]
      rfl
    have u : lgF φ (lgM (A e) x) = lg (κ e) (lgF φ x) := funext fun y => (t y).limUnder_eq.symm
    exact ⟨ac e x, u, u ▸ t⟩
  · obtain ⟨s, x, s0, n, l⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (M := M) cρ m
    rw [← inv_inv x] at n l
    exact ⟨s⁻¹, x⁻¹, (eq_inv_smul_iff₀ s0).2 (tendsto_nhds_unique (X := M) l (hA _)), fun S o => sub_one_mem_of_log_mem (M := M) S n l (S.smul_mem s o)⟩
theorem nodalCurveReduction_holds₇ : LogarithmsOnPolynomialFunctions := by
  intro p _ Q _ _ _ _ _ _ g a b _ _ hP sf _ _ E _ _ _ _ κ con sm S hS
  classical
  obtain ⟨N, c, cr, hN⟩ : ∃ N c, IsOpenCharacteristicSubgroup N ∧ ∀ f ∈ S, lgP N c f := by
    induction S using Finset.induction_on with
    | empty => exact ⟨⊤, 0, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, by simp⟩
    | insert f S _ ih =>
      obtain ⟨⟨u, M, m, k, v⟩, w⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      obtain ⟨N, c, h, i⟩ := ih w
      exact ⟨N ⊓ M, c + m, ⟨h.1.inter k.1, fun f c u m => ⟨h.2 f c u m.1, k.2 f c u m.2⟩⟩, (Finset.forall_mem_insert _ _ _).2 ⟨logarithmCondition_mono ⟨u, v⟩ inf_le_right (by omega), fun f o => logarithmCondition_mono (i f o) inf_le_left (by omega)⟩⟩
  obtain ⟨d, φ, r, A, 𝔤, -, h1, h2, h3⟩ := exists_lieAlgebra_of_matrix_logarithms hP sf con sm cr.1 (fun e => cr.2 _ (sm e).1) c
  let W := LinearMap.range (lgF (C := ℂ_[p]) φ)
  obtain ⟨L, hL⟩ : ∃ L : κ.range → End ℂ_[p] W, ∀ k f, (L k f).1 = lg k.1 f.1 := by
    refine ⟨fun k => ⟨⟨fun f => ⟨lg k.1 f.1, ?_⟩, ?_⟩, ?_⟩, fun _ _ => rfl⟩ <;> obtain ⟨_, e, rfl⟩ := k
    · obtain ⟨_, x, rfl⟩ := f
      exact ⟨_, ((h2 e).2 x).2.1⟩
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
      exact Subtype.ext (show lg _ (_ + _) = lg _ _ + lg _ _ by simp only [← map_add, ← fun x => ((h2 e).2 x).2.1])
    · rintro t ⟨_, x, rfl⟩
      exact Subtype.ext (show lg _ (t • _) = t • lg _ _ by simp only [← map_smul, ← fun x => ((h2 e).2 x).2.1])
  refine ⟨W, fun k => (LinearMap.funLeft _ _ k.1).restrict ?_, L, fun f m => (h1 f).1 (hN f m), inferInstance, fun f m => ⟨((h1 f).2 m).1, N, c, cr, ((h1 f).2 m).2⟩, ?_, ?_, fun O θ o z => ?_⟩
  · obtain ⟨_, e, rfl⟩ := k
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ((h2 e).2 x).1⟩
  · rintro ⟨_, e, rfl⟩ ⟨_, x, rfl⟩
    exact ⟨rfl, hL _ _, ((h2 e).2 x).2.2⟩
  · rintro ⟨_, e, rfl⟩ ⟨_, e', rfl⟩
    obtain ⟨s, u, k, -⟩ := (h3 _ ((h3 _ (h2 e).1).1 _ (h2 e').1)).2
    refine Set.mem_of_eq_of_mem (LinearMap.ext ?_) (Submodule.smul_mem _ s (Submodule.subset_span ⟨⟨_, u, rfl⟩, rfl⟩))
    rintro ⟨_, x, rfl⟩
    refine Subtype.ext (Eq.trans ?_ (funext fun y => (Algebra.smul_def s ((L _ _).1 y)).symm))
    have := congrArg (fun B => lgF φ (lgM B x)) k
    simp only [matrixLogarithm_scalar_aux, map_sub, map_mul, LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply, map_smul (lgF φ), fun e x => ((h2 e).2 x).2.1] at this
    simp only [LinearMap.sub_apply, End.mul_apply, Submodule.coe_sub, hL]
    exact this
  let O' : Subgroup Q := ⨅ e, (O ⊓ N).comap (κ e).toMonoidHom
  have m : ∀ q, q ∈ O' ↔ ∀ e, κ e q ∈ O ⊓ N := fun q => Subgroup.mem_iInf
  have le : O' ≤ O ⊓ N := fun q h => by simpa using (m q).1 h 1
  obtain ⟨d, ψ, r, A, 𝔤, li, k1, k2, k3⟩ := exists_lieAlgebra_of_matrix_logarithms hP sf con sm (O := O') (O'.isOpen_of_mem_nhds (g := 1) ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun q e => κ e q ∈ O ⊓ N) fun e _ =>
    (con.comp continuous_swap).continuousAt.eventually_mem ((o.inter cr.1).mem_nhds (by simp))).mono fun q h => (m q).2 fun e => h e trivial)) (fun e q h => (m _).2 fun e' => by simpa using (m q).1 h (e' * e)) (c + 2)
  choose ε hε using fun k : κ.range => k.2
  have cl : IsClopen (O : Set Q) := ⟨O.isClosed_of_isOpen o, o⟩
  obtain ⟨x₀, i₀⟩ := (k1 ((O : Set Q).indicator 1)).1 (logarithmCondition_mono (c := 1) ⟨cl.continuous_indicator continuous_one, fun l u v => funext fun y => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 u
    simp [IteratedDifference₂, Set.indicator, O.mul_mem_cancel_left (v a (by simp))]⟩ (le.trans inf_le_left) (by omega))
  let T : NonUnitalSubalgebra ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]) :=
    { carrier := {B | ∀ x : _ → ℂ_[p], IsZeroExtendedHom O (lgF ψ x) ∨ x = x₀ → lgM B x = 0}
      add_mem' := fun a b v m => by rw [map_add, LinearMap.add_apply, a v m, b v m, add_zero]
      zero_mem' := fun v _ => by rw [map_zero, LinearMap.zero_apply]
      mul_mem' := fun _ b v m => by rw [map_mul, End.mul_apply, b v m, map_zero]
      smul_mem' := fun t _ b v m => by rw [matrixLogarithm_scalar_aux, LinearMap.smul_apply, b v m, smul_zero] }
  refine sum_smul_mem_of_forall_dual (F := ℚ_[p]) _ _ _ _ fun π => ?_
  obtain ⟨s, u, e, t⟩ := (k3 _ (𝔤.sum_mem (t := θ.support) fun k _ => 𝔤.smul_mem (π (θ k)) (k2 (ε k)).1)).2
  have ev (x : _ → ℂ_[p]) : lgF ψ (lgM (∑ k ∈ θ.support, π (θ k) • A (ε k)) x) = ∑ k ∈ θ.support, algebraMap _ ℂ_[p] (π (θ k)) • lgF ψ (lgM (A (ε k)) x) := by
    simp only [map_sum, matrixLogarithm_scalar_aux, LinearMap.sum_apply, LinearMap.smul_apply, map_smul (lgF ψ)]
  have fx : ∀ x : _ → ℂ_[p], IsZeroExtendedHom O (lgF ψ x) ∨ x = x₀ → lgF ψ x ∘ κ u = lgF ψ x := fun x h => by
    have : lgM _ x = 0 := t T (fun x h => eq_zero_of_scalarCombination_eq_zero ψ li ((ev x).trans (funext fun y => ?_))) x h
    · rw [map_sub, map_one, LinearMap.sub_apply, sub_eq_zero] at this
      rw [← ((k2 u).2 x).1, this]
      rfl
    rw [Finset.sum_apply]
    obtain h | rfl := h
    · refine sum_algebraMap_dual_mul_eq_zero (fun τ => ?_) π
      have w : ∀ q, lgF ψ (fun i => algebraMap _ ℂ_[p] (τ (x i))) q = algebraMap _ ℂ_[p] (τ (lgF ψ x q)) := by simpa only [map_one, End.one_apply] using scalarCombination_baseChangeMulVec_dual ψ τ 1 x
      have := congrFun (z _ ⟨((k1 _).2 ⟨fun i => algebraMap _ ℂ_[p] (τ (x i)), rfl⟩).1, fun q m => by rw [w, h.2.1 q m, map_zero, map_zero], fun q m v n => by rw [w, w, w, h.2.2 q m v n, map_add, map_add]⟩) y
      rw [Finsupp.sum, Finset.sum_apply] at this
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
      rw [← scalarCombination_baseChangeMulVec_dual, ((k2 _).2 _).2.1, hε]
      rfl
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right (algebraMap _ ℂ_[p] (π (θ k))) (b := lgF ψ (lgM (A (ε k)) x) y) ?_
    rw [((k2 _).2 _).2.1]
    refine tendsto_nhds_unique (((k2 _).2 _).2.2 y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(tendsto_aut_pow_apply hP sf (sm (ε k)) y).eventually (((IsLocallyConstant.iff_eventually_eq _).1 ((LocallyConstant.charFn ℂ_[p] cl).isLocallyConstant)) y)] with n h
    rw [i₀]
    exact (mul_eq_zero_of_right _ (sub_eq_zero.2 h)).symm
  refine Set.mem_of_eq_of_mem (LinearMap.ext fun f => Subtype.ext ?_) (Submodule.smul_mem _ (algebraMap _ ℂ_[p] s) (Submodule.subset_span ⟨⟨_, u, rfl⟩, ⟨⟨u, rfl⟩, Subgroup.subset_closure ⟨fun y => ?_, fun l h => ?_⟩⟩, rfl⟩))
  · obtain ⟨x, hx⟩ := (k1 f.1).1 (logarithmCondition_mono ((h1 _).2 f.2) (le.trans inf_le_right) (by omega))
    have := ev x
    rw [e] at this
    simp only [matrixLogarithm_scalar_aux, LinearMap.smul_apply, map_smul (lgF ψ), fun e x => ((k2 e).2 x).2.1, hε, hx] at this
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, hL]
    exact this.symm
  · have := congrFun (fx x₀ (.inr rfl)) y
    rw [i₀] at this
    exact (Set.indicator_eq_one_iff_mem ℂ_[p]).symm.trans ((iff_of_eq (congrArg (· = 1) this)).trans (Set.indicator_eq_one_iff_mem ℂ_[p]))
  · obtain ⟨x, rfl⟩ := (k1 l).1 (logarithmCondition_mono (matrixLog_ho h) (le.trans inf_le_left) (by omega))
    exact fx x (.inl h)
end ProPGrothendieck.VirtuallySolubleAction
