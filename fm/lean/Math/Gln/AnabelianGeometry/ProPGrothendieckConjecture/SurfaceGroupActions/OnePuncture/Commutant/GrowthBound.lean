import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TranslatedFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.A (iteratedDifference_addMonoidHom_comp iteratedDifference_comp_of_equivariant iteratedDifference_append exists_length_iteratedDifference_mem_addSubgroup padicComplex_p_ne_zero_and_norm_lt_one padicComplex_norm_sub_le_of_le₂)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type}
def idealPowBoundedFunctions (N : Subgroup X.Q) (s M : ℝ) (h : 0 ≤ s ∧ 0 ≤ M) : AddSubgroup X.F := ⨅ c, anB N c (M * s ^ c) (mul_nonneg h.2 (pow_nonneg h.1 c))
theorem exists_An_of_iteratedDifference_bound (N : OpenNormalSubgroup X.Q) {s : ℝ} (s1 : s < 1) (sp : ‖(p : ℂ_[p])‖ ≤ s) : ∃ δ < 1, ∀ M (f : X.F), Continuous f →
    (∀ l : List X.Q, (∀ x ∈ l, x ∈ N) → ∀ y, ‖IteratedDifference₂ l f y‖ ≤ M * s ^ l.length) → HasAugmentationDecay (M / s) δ f := by
  obtain ⟨n, e⟩ := X.pro N.toSubgroup N.isOpen N.isNormal'
  obtain ⟨m, k⟩ := exists_length_iteratedDifference_mem_addSubgroup N.toSubgroup e
  have r0 : 0 < s := (norm_pos_iff.2 padicComplex_p_ne_zero_and_norm_lt_one.1).trans_le sp
  have d := Real.rpow_inv_natCast_pow r0.le m.succ_ne_zero
  set δ := s ^ ((m.succ : ℕ) : ℝ)⁻¹
  have d0 : 0 ≤ δ := by positivity
  have d1 : δ < 1 := lt_of_pow_lt_pow_left₀ m.succ zero_le_one (by rwa [d, one_pow])
  refine ⟨δ, d1, fun M f c h => ⟨c, fun l y => ?_⟩⟩
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (h [] (by simp) 1)
  have t : ∀ j (l : List X.Q), j * (m + 1) ≤ l.length → IteratedDifference₂ l f ∈ idealPowBoundedFunctions N.toSubgroup s (s ^ j * M) ⟨r0.le, by positivity⟩ := fun j => by
    induction j with
    | zero => exact fun l _ => AddSubgroup.mem_iInf.2 fun c => iteratedDifference_mem_anB (fun l u v y => (h l v y).trans_eq (by simp [u])) l
    | succ j i =>
      intro l u
      rw [add_mul] at u
      have b := AddSubgroup.mem_iInf.1 (i (l.drop m) (by simp; omega))
      rw [← l.take_append_drop m, iteratedDifference_append]
      generalize IteratedDifference₂ (l.drop m) f = g at b
      refine AddSubgroup.mem_iInf.2 fun c => ?_
      convert k X.F (anB N.toSubgroup c _ _) (fun x y => g (x * y)) (fun x l u v y => ?_) (fun u w x => ?_) (l.take m) (by simp; omega) 1 using 1
      · funext y
        refine Eq.trans ?_ (iteratedDifference_addMonoidHom_comp (Pi.evalAddMonoidHom (fun _ => ℂ_[p]) y) _ _ 1)
        simpa using (iteratedDifference_comp_of_equivariant id (· * y) (fun _ _ => mul_assoc _ _ _) g (l.take m) 1).symm
      · rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul, pow_succ', mul_assoc s, mul_assoc s]
        exact mul_le_mul sp (translate_mem_anB (b c) x l u v y) (norm_nonneg _) r0.le
      · have : IteratedDifference₂ [u] g ∈ anB N.toSubgroup c (s ^ (j + 1) * M * s ^ c) (by positivity) := fun l z t y => (congrArg (‖· y‖) (iteratedDifference_append l [u] g).symm).trans_le ((b (c + 1) _ (by simp [z]) (by
          intro j hj; rcases List.mem_append.1 hj with hj | hj; exacts [t j hj, List.mem_singleton.1 hj ▸ w]) y).trans_eq (by ring))
        convert translate_mem_anB this x using 1
        funext y; simp [IteratedDifference₂, mul_assoc]
  refine (AddSubgroup.mem_iInf.1 (t _ l (Nat.div_mul_le_self _ _)) 0 [] rfl (by simp) y).trans ?_
  rw [pow_zero, mul_one, div_mul_eq_mul_div, le_div_iff₀ r0, mul_right_comm, ← pow_succ, mul_comm, ← d, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d0 d1.le (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le) M0
theorem norm_coeff_mul_le_of_bounds {f g : PS p σ} {a b c : (σ →₀ ℕ) → ℝ} (u : ∀ I, ‖f I‖ ≤ a I) (v : ∀ I, ‖g I‖ ≤ b I) (w : ∀ I J, a I * b J ≤ c (I + J)) (I) : ‖(f * g) I‖ ≤ c I := by
  classical
  change ‖MvPowerSeries.coeff I (f * g)‖ ≤ _
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by simpa using (mul_nonneg ((norm_nonneg _).trans (u I)) ((norm_nonneg _).trans (v 0))).trans (w I 0)) fun x h => ?_
  rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 h]
  exact (mul_le_mul (u _) (v _) (norm_nonneg _) ((norm_nonneg _).trans (u _))).trans (w _ _)
theorem norm_coeff_add_le_of_bounds {f g : PS p σ} {c : ℝ} {I} (u : ‖f I‖ ≤ c) (v : ‖g I‖ ≤ c) : ‖(f + g) I‖ ≤ c := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
theorem norm_coeff_C_le_one {a : ℂ_[p]} (h : ‖a‖ ≤ 1) (I) : ‖(MvPowerSeries.C a : PS p σ) I‖ ≤ 1 := by
  classical
  rw [B.mvPowerSeries_C_apply_ite]; split_ifs <;> simp [h]
variable {V : Subgroup X.Q}
theorem extend_apply_coe_subgroup (f : V → ℂ_[p]) (v : V) : ex V f v = f v := dif_pos v.2
theorem continuous_extend_of_isOpen (o : IsOpen (V : Set X.Q)) {f : V → ℂ_[p]} (c : Continuous f) : Continuous (ex V f) := continuous_iff_continuousAt.2 fun q => by
  by_cases h : q ∈ V
  · exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 (c.congr fun v => (extend_apply_coe_subgroup f v).symm)) (o.mem_nhds h)
  · exact (continuousAt_const (y := 0)).congr (((V.isClosed_of_isOpen o).isOpen_compl.eventually_mem h).mono fun x (h : x ∉ V) => by simp [ex, h])
variable {y : σ → V} {ch : V →* PS p σ} {c : σ → V → PS p σ} (u : IsUniversalCharacterData y ch c)
include u
theorem IsUniversalCharacterData.mem_closed_submonoid_of_generators (D : Submonoid V) (k : IsClosed (D : Set V)) (a : ∀ i, y i ∈ D) (v) : v ∈ D :=
  have := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen u.1).isCompact
  mem_closed_submonoid_of_generators₂ (isFreeProPOn_open_subgroup X V u.1).1 u.2.1 D k a v
theorem IsUniversalCharacterData.universal_cocycle_apply_one (k) : c k 1 = 0 := by simpa using (u.2.2.2.2.2 k).1 1 1
theorem IsUniversalCharacterData.exists_openNormal_constantCoeff_eq_one : ∃ N : OpenNormalSubgroup X.Q, ∀ x ∈ N, ∃ h : x ∈ V, ch ⟨x, h⟩ 0 = 1 := by
  obtain ⟨N, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (u.1.isOpenMap_subtype_val _ (u.2.2.2.2.1.isOpen_fiber 1)) ⟨(1 : V), by
    show MvPowerSeries.coeff 0 (ch 1) = 1
    rw [map_one, MvPowerSeries.coeff_zero_one], rfl⟩
  exact ⟨N, fun x m => let ⟨v, a, b⟩ := h m; b ▸ ⟨v.2, a⟩⟩
theorem IsUniversalCharacterData.norm_character_constantCoeff_sub_one_lt (v) : ‖ch v 0 - 1‖ < 1 := by
  obtain ⟨N, h⟩ := u.exists_openNormal_constantCoeff_eq_one
  obtain ⟨n, e⟩ := X.pro N.toSubgroup N.isOpen N.isNormal'
  obtain ⟨_, a⟩ := h _ (e ▸ N.toSubgroup.pow_index_mem v.1)
  refine ProPGrothendieck.PadicSimpsonCocycles.rw_root n ?_
  rw [show ch v 0 ^ p ^ n = 1 from ((map_pow MvPowerSeries.constantCoeff _ _).symm.trans (congrArg _ (map_pow ch v _).symm)).trans a]
  simp
theorem IsUniversalCharacterData.norm_character_cocycle_coeff_le_one (v) : ∀ I, ‖ch v I‖ ≤ 1 ∧ ∀ k, ‖c k v I‖ ≤ 1 := by
  classical
  refine u.mem_closed_submonoid_of_generators ⟨⟨{v | ∀ I, ‖ch v I‖ ≤ 1 ∧ ∀ k, ‖c k v I‖ ≤ 1}, fun {v w} a b I => ⟨?_, fun k => ?_⟩⟩, fun I => ⟨?_, fun k => ?_⟩⟩ ?_ (fun i I => ⟨?_, fun k => ?_⟩) v
  · exact map_mul ch v w ▸ norm_coeff_mul_le_of_bounds (c := fun _ => 1) (fun I => (a I).1) (fun I => (b I).1) (fun _ _ => (one_mul _).le) I
  · exact (u.2.2.2.2.2 k).1 v w ▸ norm_coeff_add_le_of_bounds ((a I).2 k) (norm_coeff_mul_le_of_bounds (c := fun _ => 1) (fun I => (a I).1) (fun I => (b I).2 k) (fun _ _ => (one_mul _).le) I)
  · simpa using norm_coeff_C_le_one (a := 1) (by simp) I
  · simpa [u.universal_cocycle_apply_one] using norm_coeff_C_le_one (a := 0) (by simp) I
  · change IsClosed {v | _}
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun I => (isClosed_le (u.2.2.2.1 I).1.norm continuous_const).inter (isClosed_iInter fun k => isClosed_le ((u.2.2.2.1 I).2 k).norm continuous_const)
  · rw [u.2.2.1]
    refine norm_coeff_add_le_of_bounds (norm_coeff_C_le_one (by simpa using padicComplex_norm_sub_le_of_le₂ (u.norm_character_constantCoeff_sub_one_lt (y i)).le (show ‖(-1 : ℂ_[p])‖ ≤ 1 by simp)) I) ?_
    change ‖MvPowerSeries.coeff I (.X i)‖ ≤ _
    rw [MvPowerSeries.coeff_X]; split_ifs <;> simp
  · rw [(u.2.2.2.2.2 k).2]
    split_ifs
    · simpa using norm_coeff_C_le_one (a := 1) (by simp) I
    · simpa using norm_coeff_C_le_one (a := 0) (by simp) I
open scoped Classical in
theorem IsUniversalCharacterData.exists_Bo_sub_scalar_of_smul {s t : PS p σ} {Z : Matrix σ σ (PS p σ)} [Fintype σ] (s0 : s ≠ 0) (h : ColumnsAreCoboundaryMultiples y ch (s • Z - Matrix.scalar σ t)) : ∃ t, ColumnsAreCoboundaryMultiples y ch (Z - Matrix.scalar σ t) := by
  obtain _ | ⟨k, l, n⟩ := subsingleton_or_nontrivial σ
  · exact ⟨0, fun k l m => by rw [Subsingleton.elim k l]⟩
  have a : ∀ {k l}, k ≠ l → ∃ A, s * A = t * (ch (y l) - 1) := fun {k l} n => ⟨Z k k * (ch (y l) - 1) - Z l k * (ch (y k) - 1), by
    have := h k l k
    simp [n.symm] at this
    linear_combination this⟩
  have b : ∀ {k l}, k ≠ l → s ∣ t ∨ ch (y l) - 1 = .X l := fun {k l} n => by
    by_cases z : ch (y l) 0 = 1
    · rw [u.2.2.1, z]; simp
    · exact .inl ((MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [map_sub, map_one]; exact (sub_ne_zero.2 z).isUnit)).dvd_mul_right.1 ((a n).imp fun _ => Eq.symm))
  obtain ⟨t, rfl⟩ : s ∣ t := (b n).elim id fun e => (b n.symm).elim id fun f => M.exists_eq_mul_of_prime_not_dvd s0 (a n).choose_spec (a n.symm).choose_spec (e ▸ M.mk_prime l) (e ▸ f ▸ M.not_X_dvd_X_of_ne n)
  rw [map_mul, Matrix.scalar_apply s, ← Matrix.smul_eq_diagonal_mul, ← smul_sub] at h
  exact ⟨t, fun k l m => mul_left_cancel₀ s0 (by simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc] using h k l m)⟩
theorem IsUniversalCharacterData.exists_An_cocycle_coeff_growth (r : ℝ) (r1 : r < 1) (r0 : 0 < r) : ∃ M, ∃ δ < 1, ∀ k (I : σ →₀ ℕ), HasAugmentationDecay (M * r⁻¹ ^ I.degree) δ (ex V fun v => c k v I) := by
  obtain ⟨N, h⟩ := u.exists_openNormal_constantCoeff_eq_one
  obtain ⟨δ, d, a⟩ := exists_An_of_iteratedDifference_bound N (max_lt r1 padicComplex_p_ne_zero_and_norm_lt_one.2) (le_max_right _ _)
  have s1 := (max_lt r1 (padicComplex_p_ne_zero_and_norm_lt_one (p := p)).2).le
  have rs := le_max_left r ‖(p : ℂ_[p])‖
  generalize max r _ = s at *
  have s0 := r0.trans_le rs
  have i1 : ∀ I : σ →₀ ℕ, 1 ≤ r⁻¹ ^ I.degree := fun _ => one_le_pow₀ ((one_le_inv₀ r0).2 r1.le)
  refine ⟨s⁻¹ / s, δ, d, fun k I => div_mul_eq_mul_div s⁻¹ s _ ▸ a _ _ (continuous_extend_of_isOpen u.1 ((u.2.2.2.1 I).2 k)) fun l m q => ?_⟩
  obtain ⟨P, A, e, f, g⟩ : ∃ P A : PS p σ, (∀ I, ‖P I‖ ≤ r⁻¹ ^ I.degree * s ^ l.length) ∧ ‖A I‖ ≤ s⁻¹ * r⁻¹ ^ I.degree * s ^ l.length ∧ IteratedDifference₂ l (ex V fun v => c k v I) = ex V fun v => (A + P * c k v) I := by
    induction l with
    | nil => exact ⟨1, 0, fun I => by simpa using (norm_coeff_C_le_one (a := 1) (by simp) I).trans (i1 I), (norm_zero).trans_le (by positivity), by simp [IteratedDifference₂]⟩
    | cons x l i =>
      obtain ⟨P, A, e, -, g⟩ := i fun z b => m z (by simp [b])
      obtain ⟨b, o⟩ := h x (m x (by simp))
      refine ⟨P * (ch ⟨x, b⟩ - 1), P * c k ⟨x, b⟩, norm_coeff_mul_le_of_bounds e (b := fun I => r⁻¹ ^ I.degree * s) (fun I => ?_) fun I J => le_of_eq (by rw [map_add, List.length_cons]; ring),
        norm_coeff_mul_le_of_bounds e (fun I => ((u.norm_character_cocycle_coeff_le_one _ I).2 k).trans (i1 I)) (c := fun I => _ * r⁻¹ ^ I.degree * _) (fun I J => le_of_eq (by rw [map_add, List.length_cons, pow_add, pow_succ]; field_simp)) I, funext fun q => ?_⟩
      · obtain rfl | z := eq_or_ne I 0
        · exact (norm_eq_zero.2 (show MvPowerSeries.constantCoeff (ch _ - 1) = 0 by rw [map_sub, map_one]; exact sub_eq_zero.2 o)).trans_le (mul_nonneg (zero_le_one.trans (i1 0)) s0.le)
        refine (padicComplex_norm_sub_le_of_le₂ (u.norm_character_cocycle_coeff_le_one _ I).1 (by simpa using norm_coeff_C_le_one (a := 1) (by simp) I)).trans ?_
        rw [← inv_mul_cancel₀ r0.ne']
        exact mul_le_mul (le_self_pow₀ ((one_le_inv₀ r0).2 r1.le) (_root_.mt (Finsupp.degree_eq_zero_iff _).1 z)) rs r0.le (by positivity)
      rw [IteratedDifference₂, g]
      by_cases z : q ∈ V
      · refine (congrArg₂ (· - ·) (extend_apply_coe_subgroup _ (⟨x, b⟩ * ⟨q, z⟩)) (extend_apply_coe_subgroup _ ⟨q, z⟩)).trans (.trans ?_ (extend_apply_coe_subgroup _ ⟨q, z⟩).symm)
        exact congrFun (show A + P * c k _ - (A + P * c k _) = _ by rw [(u.2.2.2.2.2 k).1]; ring) I
      · simp [ex, z, V.mul_mem_cancel_left b]
  rw [g, ex]
  split_ifs
  · refine norm_coeff_add_le_of_bounds f ((norm_coeff_mul_le_of_bounds e (fun I => ((u.norm_character_cocycle_coeff_le_one _ I).2 k).trans (i1 I)) (c := fun I => r⁻¹ ^ I.degree * s ^ l.length) (fun I J => le_of_eq (by rw [map_add]; ring)) I).trans ?_)
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) ((one_le_inv₀ s0).2 s1)
  · rw [norm_zero]; positivity
end ProPGrothendieck.SurfaceGroupOuterActions.K
