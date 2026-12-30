import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismsExtend
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {N : Subgroup X.Q} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {ρ' : X.E →* Matrix κ κ ℚ_[p]} {φ' : κ → X.Q → ℚ_[p]} {x : κ → X.Q}
theorem vecMul_of_transformsBy (h : TransformsBy ρ φ) (e q) : (φ · q) ᵥ* ρ e = (φ · (X.κ e⁻¹ q)) := funext fun i => by
  rw [(h.2 i).2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
omit [Fintype ι] [DecidableEq ι] in
theorem isZeroExtendedHom_of_isHomBasisExtendedByZero (h : IsHomBasisExtendedByZero N φ) (i) : IsZeroExtendedHom N (φ i) := (h.2.2 _).1 (Submodule.subset_span ⟨i, rfl⟩)
omit [DecidableEq ι] in
theorem eq_zero_of_dotProduct_homBasis_eq_zero (h : IsHomBasisExtendedByZero N φ) {c : ι → ℚ_[p]} (e : ∀ n ∈ N, (φ · n) ⬝ᵥ c = 0) : c = 0 :=
  funext (Fintype.linearIndependent_iff.1 h.2.1 c (funext fun q => by
    by_cases m : q ∈ N
    · simpa [dotProduct, mul_comm] using e q m
    · simp [(isZeroExtendedHom_of_isHomBasisExtendedByZero h _).2.1 q m]))
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem matrix_eq_of_vecMul_eq_on (h : IsHomBasisExtendedByZero N φ) {M M' : Matrix ι κ ℚ_[p]} (e : ∀ n ∈ N, (φ · n) ᵥ* M = (φ · n) ᵥ* M') : M = M' := by
  ext i k
  exact sub_eq_zero.1 (congrFun (eq_zero_of_dotProduct_homBasis_eq_zero h (c := (M · k) - (M' · k)) fun n m => by rw [dotProduct_sub]; exact sub_eq_zero.2 (congrFun (e n m) k)) i)
variable (sp : Submodule.span ℚ_[p] (Set.range φ') = leftAdditiveFunctions N ℚ_[p]) (hx : ∀ i j, φ' i (x j) = if i = j then 1 else 0)
omit [Fintype κ] [DecidableEq κ] in
include sp in
theorem mem_leftAdditiveFunctions (k) : φ' k ∈ leftAdditiveFunctions N ℚ_[p] := sp ▸ Submodule.subset_span ⟨k, rfl⟩
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
include sp in
theorem exists_matrix_vecMul_extension (h : IsHomBasisExtendedByZero N φ) : ∃ A : Matrix ι κ ℚ_[p], ∀ n ∈ N, (φ · n) ᵥ* A = (φ' · n) := by
  classical
  have : ∀ k, ∃ c : ι → ℚ_[p], ∑ i, c i • φ i = (N : Set X.Q).indicator (φ' k) := fun k => (Submodule.mem_span_range_iff_exists_fun _).1 ((h.2.2 _).2
    ⟨IsClopen.continuous_indicator ⟨N.isClosed_of_isOpen h.1, h.1⟩ (mem_leftAdditiveFunctions sp k).1, fun y m => Set.indicator_of_notMem m _, fun y m z o => by
      rw [Set.indicator_of_mem (mul_mem m o), Set.indicator_of_mem m, Set.indicator_of_mem o, (mem_leftAdditiveFunctions sp k).2 y m]⟩)
  choose c e using this
  refine ⟨of fun i k => c k i, fun n m => funext fun k => ?_⟩
  simpa [Set.indicator_of_mem m, vecMul, dotProduct, mul_comm] using congrFun (e k) n
include hx
omit [Fintype ι] [DecidableEq ι] in
theorem vecMul_dual_point_eq_row (M : Matrix κ ι ℚ_[p]) (k) : (φ' · (x k)) ᵥ* M = M k := funext fun i => by simp [vecMul, dotProduct, hx]
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_eq_of_vecMul_dual_points_eq {M M' : Matrix κ ι ℚ_[p]} (e : ∀ k, (φ' · (x k)) ᵥ* M = (φ' · (x k)) ᵥ* M') : M = M' := funext fun k => (vecMul_dual_point_eq_row hx M k).symm.trans ((e k).trans (vecMul_dual_point_eq_row hx M' k))
include sp
theorem dotProduct_values_eq_of_mem_leftAdditiveFunctions {f} (h : f ∈ leftAdditiveFunctions N ℚ_[p]) (y) : (φ' · y) ⬝ᵥ (fun k => f (x k)) = f y := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp ▸ h)
  simp [dotProduct, hx, mul_comm]
variable [N.Normal]
omit [Fintype ι] [DecidableEq ι] in
theorem exists_matrix_vecMul_restriction (h : IsHomBasisExtendedByZero N φ) : ∃ S : Matrix κ ι ℚ_[p], ∀ n ∈ N, (φ' · n) ᵥ* S = (φ · n) := by
  choose s m e using fun i => exists_leftAdditiveFunctions_extension h.1 (isZeroExtendedHom_of_isHomBasisExtendedByZero h i).1 (isZeroExtendedHom_of_isHomBasisExtendedByZero h i).2.2
  exact ⟨of fun k i => s i (x k), fun n u => funext fun i => (dotProduct_values_eq_of_mem_leftAdditiveFunctions sp hx (m i) n).trans (e i n u)⟩
theorem exists_translation_matrix : ∃ R : X.Q ⧸ N → Matrix κ κ ℚ_[p], ∀ q y : X.Q, (φ' · y) ᵥ* R q = (φ' · (q⁻¹ * y)) - (φ' · q⁻¹) :=
  ⟨fun q => of fun k i => φ' i (q⁻¹.out * x k) - φ' i q⁻¹.out, fun _ y => funext fun i =>
    (dotProduct_values_eq_of_mem_leftAdditiveFunctions sp hx (translate_sub_mem_leftAdditiveFunctions (mem_leftAdditiveFunctions sp i) _) y).trans (sub_eq_sub_of_coset_eq_of_leftAdditive (mem_leftAdditiveFunctions sp i) (QuotientGroup.out_eq' _) y)⟩
omit [DecidableEq ι] in
theorem card_add_card_quotient_le [Fintype (X.Q ⧸ N)] (h : IsHomBasisExtendedByZero N φ) : Fintype.card ι + Fintype.card (X.Q ⧸ N) ≤ Fintype.card κ + 1 := by
  obtain ⟨S, s⟩ := exists_matrix_vecMul_restriction sp hx h
  let Ψ : ((ι → ℚ_[p]) × (X.Q ⧸ N → ℚ_[p])) →ₗ[ℚ_[p]] (κ → ℚ_[p]) × ℚ_[p] := .prod (S.mulVecLin.coprod (.pi fun k => .proj (x k : X.Q ⧸ N) - .proj 1)) (.proj 1 ∘ₗ .snd _ _ _)
  simpa using LinearMap.finrank_le_finrank_of_injective (f := Ψ) ((injective_iff_map_eq_zero _).2 fun ⟨c, t⟩ e => by
    have e1 : t 1 = 0 := congrArg Prod.snd e
    have e2 : S *ᵥ c + (fun k => t (x k) - t 1) = 0 := congrArg Prod.fst e
    have m : (fun y : X.Q => t y) ∈ leftAdditiveFunctions N ℚ_[p] := ⟨((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N h.1).comp t).continuous, fun n u y => by
      simp only [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 u, one_mul, e1, zero_add]⟩
    have e3 : ∀ y, ((φ' · y) ᵥ* S) ⬝ᵥ c + t y = 0 := fun y => by
      rw [← dotProduct_mulVec, ← dotProduct_values_eq_of_mem_leftAdditiveFunctions sp hx m y, ← dotProduct_add, ← dotProduct_zero (φ' · y), ← e2]; simp only [e1, sub_zero]
    obtain rfl := eq_zero_of_dotProduct_homBasis_eq_zero h (c := c) fun n u => by simpa [s n u, (QuotientGroup.eq_one_iff n).2 u, e1] using e3 n
    exact Prod.ext rfl (funext fun y => y.inductionOn fun y => by simpa using e3 y))
omit sp hx [N.Normal] in
theorem eventually_action_inv_div_mem (o : IsOpen (N : Set X.Q)) (q) : ∀ᶠ e in nhds (1 : X.E), X.κ e⁻¹ q / q ∈ N :=
  (((X.con.2.2.comp (continuous_inv.prodMk continuous_const)).div_const q).tendsto' 1 1 (by simp)).eventually (o.mem_nhds N.one_mem)
theorem commute_and_trace_mul_pow_eq (t : TransformsBy ρ φ) (h : IsHomBasisExtendedByZero N φ) (t' : TransformsBy ρ' φ') (st : IsOpenActionStableSubgroup N) {w Θ} (nt : IsNaturalTensorDerivation X.χ w Θ) {R : X.Q ⧸ N → Matrix κ κ ℚ_[p]}
    (r : ∀ q y : X.Q, (φ' · y) ᵥ* R q = (φ' · (q⁻¹ * y)) - (φ' · q⁻¹)) (q : X.Q) : Commute (bc (R q)) (Θ κ ρ') ∧
    ∀ j ≥ 1, (bc (ρ (X.j q)) * Θ ι ρ ^ j).trace = (bc (R q) * Θ κ ρ' ^ j).trace := by
  obtain ⟨S, s⟩ := exists_matrix_vecMul_restriction sp hx h
  obtain ⟨A, a⟩ := exists_matrix_vecMul_extension sp h
  have law : ∀ n ∈ N, ∀ y, (φ' · (n * y)) = (φ' · n) + (φ' · y) := fun n m y => funext fun k => (mem_leftAdditiveFunctions sp k).2 n m y
  refine ⟨tensorDerivation_intertwine nt t'.1 t'.1 _ ((eventually_action_inv_div_mem h.1 q).mono fun e m => matrix_eq_of_vecMul_dual_points_eq hx fun k => ?_), fun j o => ?_⟩
  · rw [← vecMul_vecMul, ← vecMul_vecMul, r, sub_vecMul, vecMul_of_transformsBy t', vecMul_of_transformsBy t', vecMul_of_transformsBy t', ← QuotientGroup.eq_iff_div_mem.2 m, r, map_mul, map_inv (X.κ e⁻¹)]
  have a1 : bc A * Θ κ ρ' = Θ ι ρ * bc A := tensorDerivation_intertwine nt t'.1 t.1 _ (.of_forall fun e => matrix_eq_of_vecMul_eq_on h fun n m => by
    rw [← vecMul_vecMul, ← vecMul_vecMul, a n m, vecMul_of_transformsBy t, vecMul_of_transformsBy t', a _ (st.2 _ n m)])
  have a2 : A * R q = ρ (X.j q) * A := matrix_eq_of_vecMul_eq_on h fun n m => by
    rw [← vecMul_vecMul, ← vecMul_vecMul, a n m, r, vecMul_of_transformsBy t, a _ (st.2 _ n m), sub_eq_iff_eq_add, ← law _ (st.2 _ n m), ← map_inv, (X.inn 1 _).2.1]
    simp
  have a3 : A * S = 1 := matrix_eq_of_vecMul_eq_on h fun n m => by rw [← vecMul_vecMul, a n m, s n m, vecMul_one]
  have a4 := tensorDerivation_intertwine nt (ρ := (1 : X.E →* Matrix κ κ _)) continuous_const t'.1 (1 - S * A) ((eventually_all.2 fun k => eventually_action_inv_div_mem h.1 (x k)).mono fun e m => matrix_eq_of_vecMul_dual_points_eq hx fun k => by
    rw [MonoidHom.one_apply, mul_one, ← vecMul_vecMul, vecMul_of_transformsBy t', ← div_mul_cancel (X.κ _ _) (x k), law _ (m k), add_vecMul,
      eq_comm, add_eq_right, vecMul_sub, ← vecMul_vecMul, s _ (m k), a _ (m k), vecMul_one, sub_self])
  rw [tensorDerivation_eq_zero_of_eventually_one nt (ρ := (1 : X.E →* Matrix κ κ _)) continuous_const (.of_forall fun _ => rfl), Matrix.mul_zero, bc, Matrix.map_sub _ (map_sub _), ← bc, ← bc, bc_one₂, bc_mul₂, mul_sub, mul_one, eq_comm, sub_eq_zero] at a4
  have a5 : ∀ j : ℕ, bc A * Θ κ ρ' ^ j = Θ ι ρ ^ j * bc A := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, i, Matrix.mul_assoc, a1, Matrix.mul_assoc]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' o
  rw [show Θ κ ρ' ^ (j + 1) = Θ κ ρ' ^ (j + 1) * bc S * bc A by rw [Matrix.mul_assoc, pow_succ, mul_assoc, ← a4], ← Matrix.mul_assoc, trace_mul_comm _ (bc A), ← Matrix.mul_assoc,
    ← bc_mul₂, a2, bc_mul₂, Matrix.mul_assoc, ← Matrix.mul_assoc (bc A), a5, Matrix.mul_assoc, ← bc_mul₂, a3, bc_one₂, mul_one]
end
theorem layerTraceBound_of_padicSimpsonCocycles : BasisFreeInertiaBound → HS → BasisDualToPoints → LayerCohomology → LayerTraceBound := by
  intro lp hs pb ha p _ X H s Θ ⟨oH, cs, _, nt, sn⟩
  obtain ⟨C, A, hC⟩ := lp p H X.odd oH
  refine ⟨|C|, A, fun ι _ _ ρ φ N _ L t h ly => ?_⟩
  obtain ⟨st, -, -, cd, -⟩ := ha.2 p X ι ρ φ N t h
  have := Subgroup.quotient_finite_of_isOpen N h.1
  have := Fintype.ofFinite (X.Q ⧸ N)
  obtain ⟨d, ρ', φ', x, t', sp, hx, b⟩ := pb p X (leftAdditiveFunctions N ℚ_[p]) finiteDimensional_leftAdditiveFunctions fun f m => ⟨m.1, fun e => ⟨m.1.comp (X.con.2.2.comp (.prodMk_right e)), fun n u y => by
    simp only [Function.comp, map_mul, m.2 _ (st.2 e n u)]⟩⟩
  have U := unipotent_of_dual_basis_norm_le_one ly t' (fun k => (mem_leftAdditiveFunctions sp k).2) hx b
  have bd := hC _ (ρ'.comp s) (L + 1) _ (t'.1.comp cs) ⟨fun e => U.1 _, fun l e i j => by simpa [Function.comp_def] using U.2 (l.map s) (by simpa using e) i j⟩ (sn _ ρ' t'.1)
  obtain ⟨R, r⟩ := exists_translation_matrix sp hx
  obtain ⟨u, v, gen, tel⟩ := fox_exists_relation_difference_sum_eq_zero X.a X.b X.sf.2.1
  have m : ∀ c, cb φ' c ∈ leftAdditiveFunctions N ℂ_[p] := fun c => ⟨continuous_combination_of_transformsBy t' c, fun n o y => by simp only [cb, (mem_leftAdditiveFunctions sp _).2 n o, add_smul, Finset.sum_add_distrib]⟩
  let i := cosetDifferenceMap N ℂ_[p] ∘ₗ ntL φ'
  have i1 : ∀ c (y : X.Q) k, i c (y, k) = cb φ' c (y * X.z k) - cb φ' c y := fun c => cosetDifferenceMap_apply (m c)
  have i2 : ∀ c, ‖c‖ ≤ ‖i c‖ := fun c => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => le_of_eq_of_le (by simp [cb, hx]) (norm_le_norm_cosetDifferenceMap (m c) (x k))
  have i3 : ∀ c y, ‖cb φ' c y‖ ≤ ‖c‖ := fun c y => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => by
    rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b k y)).trans (norm_le_pi_norm c k)
  have i4 : ∀ c, ‖i c‖ ≤ ‖c‖ := fun c => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ⟨y, k⟩ => y.inductionOn fun y => by
    rw [i1, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (i3 _ _) ((norm_neg _).trans_le (i3 _ _)))
  have inj : Function.Injective i := (injective_iff_map_eq_zero _).2 fun c e => norm_le_zero_iff.1 ((i2 c).trans_eq (norm_eq_zero.2 e))
  have g : Subgroup.closure (Set.range fun k => (u k : X.Q ⧸ N) * (v k : X.Q ⧸ N)⁻¹) = ⊤ := (Subgroup.eq_top_iff' _).2 fun y => y.inductionOn
    (mem_of_isClosed_of_generators_mem₄ (Subgroup.comap (QuotientGroup.mk' N) (.closure (Set.range fun k => (u k : X.Q ⧸ N) * (v k : X.Q ⧸ N)⁻¹))) (Subgroup.isClosed_of_isOpen _ (by rw [Subgroup.coe_comap]; exact ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N h.1 _))
      (gen _ fun k => Subgroup.mem_comap.2 (Subgroup.subset_closure ⟨k, rfl⟩)) :)
  have r1 : ∀ (q : X.Q) c y, cb φ' (bc (R q) *ᵥ c) y = cb φ' c (q⁻¹ * y) - cb φ' c q⁻¹ := fun q c y => by
    simp only [cb, bc_mulVec_apply, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_smul]; exact congrArg (· • c k) (congrFun (r q y) k)
  have B0 : 0 ≤ |C| * (L + 1 : ℝ) ^ A := by positivity
  obtain ⟨ε, e⟩ := hs p (X.Q ⧸ N) X.I (Fin d) (fun k => u k) (fun k => v k) (fun q => bc (R q)) (Θ _ ρ') i _ g inj (mem_range_iff_second_differential_eq_zero _ _ g i inj (fun c y => y.inductionOn fun y => by
      simpa only [← QuotientGroup.mk_mul, i1, mul_assoc, Fr.z] using tel _ fun w => cb φ' c (y * w)) (by
      have := card_add_card_quotient_le sp hx h
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at cd
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, ← two_mul]; omega))
    (fun q c y k => q.inductionOn fun q => y.inductionOn fun y => by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, i1, i1, r1, r1, mul_assoc]; ring)
    (fun q => q.inductionOn fun q => (commute_and_trace_mul_pow_eq sp hx t h t' st nt r q).1) B0 fun c => (i4 _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => (norm_mul_le _ _).trans (mul_le_mul ((bd k l).trans (by
        push_cast; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) ((norm_le_pi_norm c l).trans (i2 c)) (norm_nonneg _) B0))
  exact ⟨ε, fun q j o => (commute_and_trace_mul_pow_eq sp hx t h t' st nt r q).2 j o ▸ e q j⟩
end ProPGrothendieck.SurfaceGroupOuterActions.C
