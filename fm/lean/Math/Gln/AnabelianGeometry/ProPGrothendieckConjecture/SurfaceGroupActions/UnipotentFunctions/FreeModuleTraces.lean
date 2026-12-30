import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.AdditiveFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.LeftTranslation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.CyclotomicDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.PrincipalUnits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.LeftMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TriangularForm

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom leftTranslationMap leftTranslationMap_apply exists_equivariant_extension_norm_le trace_eq_add_of_exact₂ norm_trace_leftTranslationMap_comp_pow_le)
theorem norm_trace_mul_pow_le_card_centralizer {K F I ι : Type} [NormedField K] [IsUltrametricDist K] [Group F] [Fintype F] [Fintype I] [Fintype ι] [DecidableEq ι] (r : F → Matrix ι ι K) (θ : Matrix ι ι K)
    (i : (ι → K) →ₗ[K] F × I → K) {B : ℝ} (hi : Function.Injective i) (hr : i.range = ⊤) (hq : ∀ q w, i (r q *ᵥ w) = leftTranslationMap K I q (i w)) (hθ : ∀ q, Commute (r q) θ) (hB : 0 ≤ B)
    (hn : ∀ w, ‖i (θ *ᵥ w)‖ ≤ B * ‖i w‖) (q) (j : ℕ) : ‖(r q * θ ^ j).trace‖ ≤ ‖(Nat.card (Subgroup.centralizer {q}) : K)‖ * B ^ j := by
  obtain ⟨e, a, b, c⟩ := exists_equivariant_extension_norm_le i (i ∘ₗ toLin' θ) (fun q w => r q *ᵥ w) B hB hq (fun q w => by
    show i (θ *ᵥ (r q *ᵥ w)) = leftTranslationMap K I q (i (θ *ᵥ w))
    rw [← hq, mulVec_mulVec, mulVec_mulVec, (hθ q).eq]) hn
  have H : ∀ w, (e ^ j) (i w) = i (θ ^ j *ᵥ w) := by
    induction j with
    | zero => simp
    | succ j ih => exact fun w => by rw [pow_succ', pow_succ', Module.End.mul_apply, ih, a, ← mulVec_mulVec]; rfl
  have t := trace_eq_add_of_exact₂ (W := Unit) i 0 hi (fun _ => ⟨0, rfl⟩) (by simp [hr]) (toLin' (r q * θ ^ j)) (leftTranslationMap K I q ∘ₗ e ^ j) 0
    (fun w => by rw [LinearMap.comp_apply, H, ← hq, mulVec_mulVec]; rfl) fun _ => rfl
  rw [trace_toLin'_eq, map_zero, add_zero] at t
  exact t ▸ norm_trace_leftTranslationMap_comp_pow_le e B hB b c q j
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {N : Subgroup X.Q} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {ρ' : X.E →* Matrix κ κ ℚ_[p]} {φ' : κ → X.Q → ℚ_[p]} {x : κ → X.Q}
theorem vecMul_rep_eq_action_inv (h : TransformsBy₂ ρ φ) (e q) : (φ · q) ᵥ* ρ e = (φ · (X.κ e⁻¹ q)) := funext fun i => by
  rw [(h.2 i).2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
omit [Fintype ι] [DecidableEq ι] in
theorem additive_of_isHomomorphismBasis (h : IsHomomorphismBasis N φ) (i) : IsZeroExtendedHom N (φ i) := (h.2.2 _).1 (Submodule.subset_span ⟨i, rfl⟩)
omit [DecidableEq ι] in
theorem eq_zero_of_dotProduct_homomorphismBasis (h : IsHomomorphismBasis N φ) {c : ι → ℚ_[p]} (e : ∀ n ∈ N, (φ · n) ⬝ᵥ c = 0) : c = 0 :=
  funext (Fintype.linearIndependent_iff.1 h.2.1 c (funext fun q => by
    by_cases m : q ∈ N
    · simpa [dotProduct, mul_comm] using e q m
    · simp [(additive_of_isHomomorphismBasis h _).2.1 q m]))
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem matrix_eq_of_vecMul_eq_on (h : IsHomomorphismBasis N φ) {M M' : Matrix ι κ ℚ_[p]} (e : ∀ n ∈ N, (φ · n) ᵥ* M = (φ · n) ᵥ* M') : M = M' := by
  ext i k
  exact sub_eq_zero.1 (congrFun (eq_zero_of_dotProduct_homomorphismBasis h (c := (M · k) - (M' · k)) fun n m => by rw [dotProduct_sub]; exact sub_eq_zero.2 (congrFun (e n m) k)) i)
variable (sp : Submodule.span ℚ_[p] (Set.range φ') = leftAdditiveFunctions N ℚ_[p]) (hx : ∀ i j, φ' i (x j) = if i = j then 1 else 0)
omit [Fintype κ] [DecidableEq κ] in
include sp in
theorem mem_leftAdditiveFunctions (k) : φ' k ∈ leftAdditiveFunctions N ℚ_[p] := sp ▸ Submodule.subset_span ⟨k, rfl⟩
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
include sp in
theorem exists_matrix_vecMul_extension (h : IsHomomorphismBasis N φ) : ∃ A : Matrix ι κ ℚ_[p], ∀ n ∈ N, (φ · n) ᵥ* A = (φ' · n) := by
  classical
  have : ∀ k, ∃ c : ι → ℚ_[p], ∑ i, c i • φ i = (N : Set X.Q).indicator (φ' k) := fun k => (Submodule.mem_span_range_iff_exists_fun _).1 ((h.2.2 _).2
    ⟨IsClopen.continuous_indicator ⟨N.isClosed_of_isOpen h.1, h.1⟩ (mem_leftAdditiveFunctions sp k).1, fun y m => Set.indicator_of_notMem m _, fun y m z o => by
      rw [Set.indicator_of_mem (mul_mem m o), Set.indicator_of_mem m, Set.indicator_of_mem o, (mem_leftAdditiveFunctions sp k).2 y m]⟩)
  choose c e using this
  refine ⟨of fun i k => c k i, fun n m => funext fun k => ?_⟩
  simpa [Set.indicator_of_mem m, vecMul, dotProduct, mul_comm] using congrFun (e k) n
include hx
omit [Fintype ι] [DecidableEq ι] in
theorem dualPoint_vecMul_eq_row (M : Matrix κ ι ℚ_[p]) (k) : (φ' · (x k)) ᵥ* M = M k := funext fun i => by simp [vecMul, dotProduct, hx]
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_ext_of_dualPoint_vecMul {M M' : Matrix κ ι ℚ_[p]} (e : ∀ k, (φ' · (x k)) ᵥ* M = (φ' · (x k)) ᵥ* M') : M = M' := funext fun k => (dualPoint_vecMul_eq_row hx M k).symm.trans ((e k).trans (dualPoint_vecMul_eq_row hx M' k))
include sp
theorem dotProduct_values_eq_of_leftAdditive {f} (h : f ∈ leftAdditiveFunctions N ℚ_[p]) (y) : (φ' · y) ⬝ᵥ (fun k => f (x k)) = f y := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp ▸ h)
  simp [dotProduct, hx, mul_comm]
variable [N.Normal]
omit [Fintype ι] [DecidableEq ι] in
theorem exists_matrix_vecMul_restriction (h : IsHomomorphismBasis N φ) : ∃ S : Matrix κ ι ℚ_[p], ∀ n ∈ N, (φ' · n) ᵥ* S = (φ · n) := by
  choose s m e using fun i => exists_leftAdditive_extension h.1 (additive_of_isHomomorphismBasis h i).1 (additive_of_isHomomorphismBasis h i).2.2
  exact ⟨of fun k i => s i (x k), fun n u => funext fun i => (dotProduct_values_eq_of_leftAdditive sp hx (m i) n).trans (e i n u)⟩
theorem exists_translation_matrix : ∃ R : X.Q ⧸ N → Matrix κ κ ℚ_[p], ∀ q y : X.Q, (φ' · y) ᵥ* R q = (φ' · (q⁻¹ * y)) - (φ' · q⁻¹) :=
  ⟨fun q => of fun k i => φ' i (q⁻¹.out * x k) - φ' i q⁻¹.out, fun _ y => funext fun i =>
    (dotProduct_values_eq_of_leftAdditive sp hx (translate_sub_mem_leftAdditiveFunctions₂ (mem_leftAdditiveFunctions sp i) _) y).trans (leftAdditive_sub_eq_of_coset_eq (mem_leftAdditiveFunctions sp i) (QuotientGroup.out_eq' _) y)⟩
omit sp hx [N.Normal] in
theorem eventually_action_inv_div_mem₂ (o : IsOpen (N : Set X.Q)) (q) : ∀ᶠ e in nhds (1 : X.E), X.κ e⁻¹ q / q ∈ N :=
  (((X.con.2.2.comp (continuous_inv.prodMk continuous_const)).div_const q).tendsto' 1 1 (by simp)).eventually (o.mem_nhds N.one_mem)
theorem commute_and_trace_mul_pow_eq₂ {i : X.Q →* X.J} (fu : IsFibreMap X i) (t : TransformsBy₂ ρ φ) (h : IsHomomorphismBasis N φ) (t' : TransformsBy₂ ρ' φ') (st : IsOpenStableSubgroup₂ N) {w Θ} (nt : IsNaturalTensorDerivation X.χ w Θ) {R : X.Q ⧸ N → Matrix κ κ ℚ_[p]}
    (r : ∀ q y : X.Q, (φ' · y) ᵥ* R q = (φ' · (q⁻¹ * y)) - (φ' · q⁻¹)) (q : X.Q) : Commute (bc (R q)) (Θ κ ρ') ∧
    ∀ j ≥ 1, (bc (ρ (X.j (i q))) * Θ ι ρ ^ j).trace = (bc (R q) * Θ κ ρ' ^ j).trace := by
  obtain ⟨S, s⟩ := exists_matrix_vecMul_restriction sp hx h
  obtain ⟨A, a⟩ := exists_matrix_vecMul_extension sp h
  have law : ∀ n ∈ N, ∀ y, (φ' · (n * y)) = (φ' · n) + (φ' · y) := fun n m y => funext fun k => (mem_leftAdditiveFunctions sp k).2 n m y
  refine ⟨tensorDerivation_intertwine nt t'.1 t'.1 _ ((eventually_action_inv_div_mem₂ h.1 q).mono fun e m => matrix_ext_of_dualPoint_vecMul hx fun k => ?_), fun j o => ?_⟩
  · rw [← vecMul_vecMul, ← vecMul_vecMul, r, sub_vecMul, vecMul_rep_eq_action_inv t', vecMul_rep_eq_action_inv t', vecMul_rep_eq_action_inv t', ← QuotientGroup.eq_iff_div_mem.2 m, r, map_mul, map_inv (X.κ e⁻¹)]
  have a1 : bc A * Θ κ ρ' = Θ ι ρ * bc A := tensorDerivation_intertwine nt t'.1 t.1 _ (.of_forall fun e => matrix_eq_of_vecMul_eq_on h fun n m => by
    rw [← vecMul_vecMul, ← vecMul_vecMul, a n m, vecMul_rep_eq_action_inv t, vecMul_rep_eq_action_inv t', a _ (st.2 _ n m)])
  have a2 : A * R q = ρ (X.j (i q)) * A := matrix_eq_of_vecMul_eq_on h fun n m => by
    rw [← vecMul_vecMul, ← vecMul_vecMul, a n m, r, vecMul_rep_eq_action_inv t, a _ (st.2 _ n m), sub_eq_iff_eq_add, ← law _ (st.2 _ n m), map_inv, (fu.2.2 1 _).2]
    simp
  have a3 : A * S = 1 := matrix_eq_of_vecMul_eq_on h fun n m => by rw [← vecMul_vecMul, a n m, s n m, vecMul_one]
  have a4 := tensorDerivation_intertwine nt (ρ := (1 : X.E →* Matrix κ κ _)) continuous_const t'.1 (1 - S * A) ((eventually_all.2 fun k => eventually_action_inv_div_mem₂ h.1 (x k)).mono fun e m => matrix_ext_of_dualPoint_vecMul hx fun k => by
    rw [MonoidHom.one_apply, mul_one, ← vecMul_vecMul, vecMul_rep_eq_action_inv t', ← div_mul_cancel (X.κ _ _) (x k), law _ (m k), add_vecMul,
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
theorem freeModuleTraces_of_PB_HA : PointDualBasis → LayerCohomologyBasis → FreeLayerTraceBound := by
  intro pb ha p _ X H s Θ ⟨oH, cs, _, nt, sn⟩ i0 fu
  obtain ⟨C, A, hC⟩ := (C.lp_of se_holds₂ C.adaptedBasisExists_holds₂ (C.lc_of C.l1_holds)).1 p H X.odd oH
  refine ⟨|C|, A, fun ι _ _ ρ φ N _ L t h ly q j o => ?_⟩
  have st := (ha.2 p X ι ρ φ N t h).1
  have := Subgroup.quotient_finite_of_isOpen N h.1
  have := Fintype.ofFinite (X.Q ⧸ N)
  obtain ⟨d, ρ', φ', x, t', sp, hx, b⟩ := pb p X (leftAdditiveFunctions N ℚ_[p]) finiteDimensional_leftAdditiveFunctions₂ fun f m => ⟨m.1, fun e => ⟨m.1.comp (X.con.2.2.comp (.prodMk_right e)), fun n u y => by
    simp only [Function.comp, map_mul, m.2 _ (st.2 e n u)]⟩⟩
  have U := unipotent_of_leftAdditive_dual_basis ly t' (fun k => (mem_leftAdditiveFunctions sp k).2) hx b
  have bd := hC _ (ρ'.comp s) (L + 1) _ (t'.1.comp cs) ⟨fun e => U.1 _, fun l e i j => by simpa [Function.comp_def] using U.2 (l.map s) (by simpa using e) i j⟩ (sn _ ρ' t'.1)
  obtain ⟨R, r⟩ := exists_translation_matrix sp hx
  have m : ∀ c, cb φ' c ∈ leftAdditiveFunctions N ℂ_[p] := fun c => ⟨continuous_combination_of_transformsBy₂ t' c, fun n o y => by simp only [cb, (mem_leftAdditiveFunctions sp _).2 n o, add_smul, Finset.sum_add_distrib]⟩
  let i := cosetDifferenceMap N ℂ_[p] ∘ₗ ntL φ'
  have i1 : ∀ c (y : X.Q) k, i c (y, k) = cb φ' c (y * X.z k) - cb φ' c y := fun c => cosetDifferenceMap_apply (m c)
  have i2 : ∀ c, ‖c‖ ≤ ‖i c‖ := fun c => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => le_of_eq_of_le (by simp [cb, hx]) (norm_le_norm_cosetDifferenceMap₂ (m c) (x k))
  have i3 : ∀ c y, ‖cb φ' c y‖ ≤ ‖c‖ := fun c y => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => by
    rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b k y)).trans (norm_le_pi_norm c k)
  have i4 : ∀ c, ‖i c‖ ≤ ‖c‖ := fun c => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ⟨y, k⟩ => y.inductionOn fun y => by
    rw [i1, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (i3 _ _) ((norm_neg _).trans_le (i3 _ _)))
  have inj : Function.Injective i := (injective_iff_map_eq_zero _).2 fun c e => norm_le_zero_iff.1 ((i2 c).trans_eq (norm_eq_zero.2 e))
  have sj : i.range = ⊤ := by
    classical
    rw [eq_top_iff, ← (Pi.basisFun ℂ_[p] _).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨f, f1, f2, f3⟩ := exists_leftAdditive_generator_differences h.1 (Pi.single w 1)
    have e (y) : cb φ' (fun k => (f (x k) : ℚ_[p]) • 1) y = (f y : ℚ_[p]) • 1 := by
      rw [← dotProduct_values_eq_of_leftAdditive sp hx (f := fun y => f y) ⟨continuous_subtype_val.comp f1, fun n a y => congrArg Subtype.val (f2 n a y)⟩ y]
      simp only [cb, dotProduct, smul_smul, Finset.sum_smul]
    refine ⟨_, funext fun ⟨y, k⟩ => y.inductionOn fun y => (i1 _ y k).trans ((congrArg₂ _ (e _) (e _)).trans ?_)⟩
    rw [← sub_smul, f3, PadicInt.coe_add, add_sub_cancel_left, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have r1 : ∀ (q : X.Q) c y, cb φ' (bc (R q) *ᵥ c) y = cb φ' c (q⁻¹ * y) - cb φ' c q⁻¹ := fun q c y => by
    simp only [cb, bc_mulVec_apply, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_smul]; exact congrArg (· • c k) (congrFun (r q y) k)
  have B0 : 0 ≤ |C| * (L + 1 : ℝ) ^ A := by positivity
  rw [(commute_and_trace_mul_pow_eq₂ sp hx fu t h t' st nt r q).2 j o]
  exact norm_trace_mul_pow_le_card_centralizer (fun q => bc (R q)) (Θ _ ρ') i inj sj (fun q c => funext fun ⟨y, k⟩ => q.inductionOn fun q => y.inductionOn fun y => by
      rw [leftTranslationMap_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, i1, i1, r1, r1, mul_assoc]; ring)
    (fun q => q.inductionOn fun q => (commute_and_trace_mul_pow_eq₂ sp hx fu t h t' st nt r q).1) B0 (fun c => (i4 _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => (norm_mul_le _ _).trans (mul_le_mul ((bd k l).trans (by
        push_cast; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) ((norm_le_pi_norm c l).trans (i2 c)) (norm_nonneg _) B0))) _ j
end ProPGrothendieck.SurfaceGroupOuterActions.K
