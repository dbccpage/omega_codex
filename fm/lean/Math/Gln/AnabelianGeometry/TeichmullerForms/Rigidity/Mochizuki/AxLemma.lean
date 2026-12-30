import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.GaussNorm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open IntermediateField Polynomial AbsoluteValues

variable {k : Type} [NormedField k] [IsUltrametricDist k] [IsAlgClosed k] {Ω L : Type} [Field Ω] [Algebra k Ω]
  [Field L] [Algebra k L]

namespace GaussPoint

theorem exists_approximation [IsFunctionField k L] {t : L} [ht : IsParameter k t]
    (h : ∀ v : {v // IsGaussValuation k t v}, v.1.IsNontrivial) (y : {v // IsGaussValuation k t v} → L) {δ : ℝ}
    (hδ : 0 < δ) : ∃ z, ∀ v : {v // IsGaussValuation k t v}, v.1 (y v - z) < δ := by
  have distinct : Pairwise fun v w : {v // IsGaussValuation k t v} => ¬v.1.IsEquiv w.1 := fun v w hvw e =>
    hvw <| Subtype.ext <| AbsoluteValue.ext fun x => by
      obtain ⟨s, hs⟩ := exists_finset_apply_eq k t x
      obtain ⟨c, -, hc⟩ := hs v.1 v.2
      rw [← hc, ← w.2.2, ← e.eq_iff_eq, v.2.2, hc]
  have : Finite {v // IsGaussValuation k t v} := by
    by_contra! infinite
    have := IsFunctionField.finiteDimensional_adjoin ht.1
    let v := (Fin.valEmbedding (n := Module.finrank k⟮t⟯ L + 1)).trans (Infinite.natEmbedding {v // IsGaussValuation k t v})
    choose a large small using AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (fun i => h (v i))
      (distinct.comp_of_injective v.injective)
    suffices LinearIndependent k⟮t⟯ a by simpa using this.fintype_card_le_finrank
    refine Fintype.linearIndependent_iff.2 fun g hg j => by_contra fun hj => ?_
    choose c hc using fun i => exists_forall_apply_eq (g i).2
    obtain ⟨i, max⟩ := Finite.exists_max (‖c ·‖)
    have pos : 0 < ‖c i‖ := (hc j _ (v i).2 ▸ (v i).1.pos (by simpa)).trans_le (max j)
    have value (j) : (v i).1 (g j • a j) = ‖c j‖ * (v i).1 (a j) := hc j _ (v i).2 ▸ map_mul _ (g j).1 _
    have := (v i).2.1.apply_sum_eq_of_lt (g := fun j => g j • a j) (v i).1.map_neg (Finset.mem_univ i) fun j _ hj => by
      grw [value, value, max j]
      exact mul_lt_mul_of_pos_left ((small j i hj.symm).trans (large i)) pos
    rw [hg, map_zero, value] at this
    exact (mul_pos pos (one_pos.trans (large i))).ne this
  let := Fintype.ofFinite {v // IsGaussValuation k t v}
  obtain ⟨z, hz⟩ := (AbsoluteValue.denseRange_algebraMap_pi h distinct).exists_dist_lt (fun v => WithAbs.toAbs v.1 (y v)) hδ
  exact ⟨z, fun v => (dist_eq_norm _ _).ge.trans_lt ((dist_pi_lt_iff hδ).1 hz v)⟩

omit [IsUltrametricDist k] [IsAlgClosed k] in
theorem isGaussValuation_root {z : Ω} {n : ℕ} {v : AbsoluteValue Ω ℝ} (hv : IsGaussValuation k (z ^ (n + 1)) v) :
    IsGaussValuation k z v := by
  have hz : v z = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg z) n.succ_ne_zero).1 (map_pow v z _ ▸ apply_self hv)
  refine ⟨hv.1, hv.2, fun c => le_antisymm (by simpa [hz, hv.2, sub_eq_add_neg] using hv.1 z (-algebraMap k Ω c)) ?_⟩
  have bound (n) : v (z ^ (n + 1) - algebraMap k Ω c ^ (n + 1)) ≤ max 1 ‖c‖ ^ n * v (z - algebraMap k Ω c) := by
    rw [← geom_sum₂_mul, map_mul]
    gcongr
    refine (hv.1.apply_sum_le_sup Finset.nonempty_range_add_one).trans (Finset.sup'_le _ _ fun i _ => ?_)
    simp only [map_mul, map_pow, hz, hv.2, one_pow, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg c) (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left ..) (by omega))
  refine le_of_mul_le_mul_left (le_trans ?_ (bound n)) (by positivity)
  rw [← map_pow, hv.3, ← pow_succ]
  obtain h | h := max_choice 1 ‖c‖ <;> simp [h]

theorem natDegree_minpoly_le {K : Type} [Field K] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra.IsAlgebraic K Ω] (a : PowerBasis K L) {z y : Ω} (hy : y ∈ L⟮z⟯) :
    (minpoly K⟮z⟯ y).natDegree ≤ (minpoly K (algebraMap L Ω a.gen)).natDegree := by
  let E := K⟮z⟯⟮algebraMap L Ω a.gen⟯
  have ha := Algebra.IsIntegral.isIntegral (R := K) (algebraMap L Ω a.gen)
  have : FiniteDimensional K⟮z⟯ E := adjoin.finiteDimensional ha.tower_top
  have le : L⟮z⟯.toSubfield ≤ E.toSubfield := by
    refine adjoin_le_subfield _ _ ?_ (Set.singleton_subset_iff.2 (E.algebraMap_mem (AdjoinSimple.gen K z)))
    rintro _ ⟨c, rfl⟩
    exact Algebra.adjoin_le (S := (E.restrictScalars K).toSubalgebra.comap (IsScalarTower.toAlgHom K L Ω))
      (Set.singleton_subset_iff.2 (mem_adjoin_simple_self K⟮z⟯ _)) (a.adjoin_gen_eq_top.ge trivial)
  have := minpoly.natDegree_le (A := K⟮z⟯) (⟨y, le hy⟩ : E)
  rw [minpoly_eq, adjoin.finrank ha.tower_top] at this
  exact this.trans <| (natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower K K⟮z⟯ _)
    (Polynomial.map_ne_zero (minpoly.ne_zero ha))).trans natDegree_map_le

variable [IsAlgClosed Ω] [Algebra L Ω] [IsScalarTower k L Ω] [Algebra.IsAlgebraic L Ω]

theorem exists_near [CharZero k] [IsFunctionField k L] {p : ℕ} [Fact p.Prime] (hp : ‖(p : k)‖ < 1) (t : L) [IsParameter k t]
    {x : Ω} {δ : ℝ} (hδ : 0 < δ) (h : ∀ r, aeval r (minpoly L x) = 0 → gaussNorm k (algebraMap L Ω t) (r - x) ≤ δ) :
    ∃ y, gaussNorm k (algebraMap L Ω t) (x - algebraMap L Ω y) ≤ (‖(p : k)‖⁻¹ ^ 4 + 4) * δ := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have prime (v : {v // IsGaussValuation k t v}) : v.1 p = ‖(p : k)‖ := by simpa using v.2.2 p
  have nontrivial (v : {v // IsGaussValuation k t v}) : v.1.IsNontrivial :=
    ⟨p, by simpa using (Fact.out : p.Prime).ne_zero, prime v ▸ hp.ne⟩
  have hx := Algebra.IsIntegral.isIntegral (R := L) x
  let f := (minpoly L x).map (algebraMap L Ω)
  have monic : f.Monic := (minpoly.monic hx).map _
  have roots {w r} (hw : IsGaussValuation k (algebraMap L Ω t) w) (hr : f.IsRoot r) : w (r - x) ≤ δ :=
    (hw.le_gaussNorm _).trans (h r (by simpa [f] using hr))
  have (v : {v // IsGaussValuation k t v}) : ∃ y, ∀ z, v.1 (y - z) < δ →
      v.1 ((minpoly L x).eval z) ≤ ((‖(p : k)‖⁻¹ ^ 4 + 3) * δ) ^ f.natDegree := by
    obtain ⟨F, E, _, _, _, _, _, _, _, _, _, _, _, dense, hE⟩ := exists_closure v.2.1 (nontrivial v)
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
    let φ : Ω →ₐ[L] E := IsAlgClosed.lift
    let w := (NormedField.toAbsoluteValue E).comp φ.toRingHom.injective
    have norm (y) : w y = ‖φ y‖ := rfl
    have above (y) : w (algebraMap L Ω y) = v.1 y := by rw [norm, φ.commutes, hE]
    have hw : IsGaussValuation k (algebraMap L Ω t) w := (isGaussValuation_algHom (IsScalarTower.toAlgHom k L Ω)
      (isNonarchimedean_comp (v := NormedField.toAbsoluteValue E) IsUltrametricDist.isNonarchimedean_norm _) above).2 v.2
    have hpE : ‖(p : E)‖ = ‖(p : k)‖ := by simpa [prime] using hE p
    obtain ⟨a, ha⟩ := exists_algebraMap_near (F := F) (x := φ x) (hpE ▸ hp) hδ fun σ => by
      obtain ⟨r, hr, e⟩ := ((IsAlgClosed.splits f).image_rootSet φ).ge
        (mem_rootSet.2 ⟨minpoly.ne_zero hx, minpoly.aeval_algHom L ((σ.toAlgHom.restrictScalars L).comp φ) x⟩)
      simpa [norm, e] using roots (r := r) hw (by simpa [f] using (mem_rootSet.1 hr).2)
    obtain ⟨y, hy⟩ := dense.exists_dist_lt a hδ
    rw [← (algebraMap_isometry F E).dist_eq, ← IsScalarTower.algebraMap_apply] at hy
    refine ⟨y, fun z hz => ?_⟩
    rw [← above, ← eval_map_apply]
    refine apply_eval_le w monic fun r hr => ?_
    have hr := roots hw hr
    simp only [norm, ← hE, map_sub, φ.commutes, ← dist_eq_norm, hpE] at hr hz ha ⊢
    linarith [dist_triangle4 (φ r) (φ x) (algebraMap F E a) (algebraMap L E y),
      dist_triangle (φ r) (algebraMap L E y) (algebraMap L E z), dist_comm (φ r) (algebraMap L E z)]
  choose y hy using this
  obtain ⟨z, hz⟩ := exists_approximation nontrivial y hδ
  refine ⟨z, le_of_forall fun w hw => ?_⟩
  obtain ⟨r, hr, near⟩ := exists_root_near w (f := f) (x := algebraMap L Ω z) (δ := (‖(p : k)‖⁻¹ ^ 4 + 3) * δ)
    (by simpa [f] using (minpoly.natDegree_pos hx).ne') (by positivity) (by
      rw [monic.leadingCoeff, map_one, one_mul, eval_map_apply]
      exact hy ⟨w.comp (algebraMap L Ω).injective,
        (isGaussValuation_algHom (IsScalarTower.toAlgHom k L Ω) hw.1 fun _ => rfl).1 hw⟩ z (hz _))
  linarith [w.sub_le (algebraMap L Ω z) r x, w.map_sub x (algebraMap L Ω z), roots hw hr]

variable [CharZero L]

variable (k) in
omit [IsUltrametricDist k] in
include k in
theorem normalizedTrace_radical (v : AbsoluteValue Ω ℝ) {u : Ω} {a : L} {n : ℕ} (h : u ^ (n + 1) = algebraMap L Ω a) :
    v (algebraMap L Ω (Algebra.normalizedTrace L Ω u)) ≤ v u := by
  have : IsAlgClosure L Ω := ⟨‹_›, ‹_›⟩
  by_cases! fixed : ∀ γ : Ω ≃ₐ[L] Ω, γ u = u
  · obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed u).2 fixed
    simp
  obtain ⟨γ, hγ⟩ := fixed
  have hu : u ≠ 0 := fun h => by simp [h] at hγ
  have : (γ u / u) ^ (n + 1) = 1 := by rw [div_pow, ← map_pow, h, γ.commutes, ← h, div_self (pow_ne_zero _ hu)]
  obtain ⟨c, hc⟩ := not_not.1 <| (transcendental_iff_notMem_range (k := k)).not.1 <| not_not.2 <|
    IsAlgebraic.of_pow n.succ_pos (this ▸ isAlgebraic_one)
  rw [eq_div_iff hu, ← Algebra.smul_def] at hc
  have : (c - 1) • Algebra.normalizedTrace L Ω u = 0 := by
    rw [sub_smul, one_smul, ← LinearMap.map_smul_of_tower, hc, sub_eq_zero]
    exact Algebra.normalizedTrace_map L Ω γ.toAlgHom u
  simp [(smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hγ (by simp [← hc, h]))]

theorem normalizedTrace_le_of_rational {t : L} (ht : ∀ a : L, ∃ P Q : k[X], a = aeval t P / aeval t Q) {z : Ω} {n : ℕ}
    (hz : z ^ (n + 1) = algebraMap L Ω t) {v : AbsoluteValue Ω ℝ} (hv : IsGaussValuation k (algebraMap L Ω t) v)
    {y : Ω} (hy : y ∈ L⟮z⟯) : v (algebraMap L Ω (Algebra.normalizedTrace L Ω y)) ≤ v y := by
  replace hv := isGaussValuation_root (hz ▸ hv)
  have comp (P : k[X]) : aeval z (P.comp (X ^ (n + 1))) = algebraMap L Ω (aeval t P) := by
    simp [aeval_comp, hz, aeval_algebraMap_apply]
  obtain ⟨P, Q, hQ, h⟩ : ∃ P Q : k[X], aeval t Q ≠ 0 ∧ algebraMap L Ω (aeval t Q) * y = aeval z P := by
    replace hy := (adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := L) z)).le hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨X, 1, by simp, by simpa using hx⟩
    | algebraMap a =>
      obtain ⟨P, Q, rfl⟩ := ht a
      by_cases hQ : aeval t Q = 0
      · exact ⟨0, 1, by simp [hQ]⟩
      · exact ⟨P.comp (X ^ (n + 1)), Q, hQ, by rw [← map_mul, mul_div_cancel₀ _ hQ, comp]⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨P, Q, hQ, h⟩, P', Q', hQ', h'⟩ := And.intro hx hy
      exact ⟨P * Q'.comp (X ^ (n + 1)) + P' * Q.comp (X ^ (n + 1)), Q * Q', by simp [hQ, hQ'], by
        simp only [map_add, map_mul, comp, ← h, ← h']; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨P, Q, hQ, h⟩, P', Q', hQ', h'⟩ := And.intro hx hy
      exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by simp only [map_mul, ← h, ← h']; ring⟩
  refine le_of_mul_le_mul_left ?_ (v.pos ((_root_.map_ne_zero (algebraMap L Ω)).2 hQ))
  rw [← map_mul, ← map_mul, ← map_mul, ← smul_eq_mul, ← map_smul, Algebra.smul_def, h, apply_aeval hv,
    aeval_eq_sum_range, map_sum, map_sum]
  refine (hv.1.apply_sum_le_sup Finset.nonempty_range_add_one).trans (Finset.sup'_le _ _ fun i _ => ?_)
  grw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, hv.2,
    normalizedTrace_radical k v (a := t ^ i) (n := n) (by rw [pow_right_comm, hz, map_pow]), map_pow, apply_self hv,
    le_polynomialNorm one_pos]

end GaussPoint
open GaussPoint

variable [CharZero k] [IsAlgClosed Ω]

theorem exists_invariant_near {p : ℕ} [Fact p.Prime] (hp : ‖(p : k)‖ < 1) (t : Ω) [IsParameter k t] :
    ∃ K > 0, ∀ S : Set (Ω ≃ₐ[k] Ω), (∀ γ ∈ S, γ t = t) → ∀ (x : Ω), ∀ δ > 0,
      (∀ γ ∈ S, gaussNorm k t (γ x - x) ≤ δ) → ∃ y, (∀ γ ∈ S, γ y = y) ∧ gaussNorm k t (x - y) ≤ K * δ := by
  classical
  refine ⟨‖(p : k)‖⁻¹ ^ 4 + 4, by positivity, fun S ht x δ hδ h => ?_⟩
  have := ‹IsParameter k t›.2
  have := isFunctionField_adjoin k t
  have linear (γ) (hγ : γ ∈ S) : ∃ γ' : Ω →ₐ[k⟮t⟯] Ω, ⇑γ' = γ :=
    ⟨⟨γ.toRingHom, AlgHom.congr_fun (adjoin_algHom_ext k (φ₁ := γ.toAlgHom.comp k⟮t⟯.val) (φ₂ := k⟮t⟯.val)
      (by rintro _ rfl; exact ht γ hγ))⟩, rfl⟩
  let R := {r ∈ ((minpoly k⟮t⟯ x).rootSet Ω).toFinset | gaussNorm k t (r - x) ≤ δ}
  let f := ∏ r ∈ R, (X - C r)
  have roots (r) : f.eval r = 0 ↔ r ∈ R := by simp [f, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have fixed (γ) (hγ : γ ∈ S) : f.map (γ : Ω →+* Ω) = f := by
    have : R.map γ.toEquiv.toEmbedding = R := Finset.map_eq_of_subset <| Finset.forall_mem_map.2 fun r hr => by
      obtain ⟨γ', e⟩ := linear γ hγ
      simp only [R, Finset.mem_filter, Set.mem_toFinset] at hr ⊢
      refine ⟨show γ r ∈ _ from e ▸ rootSet_mapsTo γ' hr.1, ?_⟩
      simpa using (gaussNorm_add_le k t _ _).trans
        (max_le ((algHom_eq k t γ.toAlgHom (ht γ hγ) _).trans_le hr.2) (h γ hγ))
    conv_rhs => unfold f; rw [← this]
    simp [f, Polynomial.map_prod]
  let L := adjoin k⟮t⟯ (f.coeffs : Set Ω)
  have : FiniteDimensional k⟮t⟯ L := finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have := IsFunctionField.of_finite k k⟮t⟯ L
  have : IsScalarTower k L Ω := .of_algebraMap_eq' rfl
  let s := algebraMap k⟮t⟯ L (AdjoinSimple.gen k t)
  have := isParameter_of_eq k t (s := s) rfl
  obtain ⟨P, hP⟩ := (mem_lifts f).1 <| (lifts_iff_coeffs_subset_range (f := algebraMap L Ω) f).2
    fun c hc => ⟨⟨c, subset_adjoin _ _ hc⟩, rfl⟩
  simp only [← hP, eval_map_algebraMap] at roots
  obtain ⟨y, hy⟩ := exists_near hp s (x := x) hδ fun r hr => (Finset.mem_filter.1 <| (roots r).1 <|
    aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd L x <| (roots x).2 <| by
      simp [R, mem_rootSet, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := k⟮t⟯) x),
        (gaussNorm_eq_zero k t).2, hδ.le]) hr).2
  refine ⟨y, fun γ hγ => ?_, hy⟩
  obtain ⟨γ', e⟩ := linear γ hγ
  refine e ▸ AlgHom.congr_fun (adjoin_algHom_ext k⟮t⟯ (φ₁ := γ'.comp L.val) (φ₂ := L.val) fun c hc => ?_) y
  obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hc
  simpa [e] using congrArg (coeff · i) (fixed γ hγ)

variable [CharZero L] [IsFunctionField k L] [Algebra L Ω] [IsScalarTower k L Ω] [Algebra.IsAlgebraic L Ω]

variable (k Ω) in
theorem exists_normalizedTrace_le (t : L) [IsParameter k t] :
    ∃ K > 0, ∀ (n : ℕ) (z : Ω), z ^ n = algebraMap L Ω t → ∀ x ∈ L⟮z⟯,
      gaussNorm k t (Algebra.normalizedTrace L Ω x) ≤ K * gaussNorm k (algebraMap L Ω t) x := by
  have tr := ‹IsParameter k t›.1
  have := IsFunctionField.finiteDimensional_adjoin tr
  have := Algebra.IsAlgebraic.trans k⟮t⟯ L Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have norm (y : L) : gaussNorm k (algebraMap L Ω t) (algebraMap L Ω y) = gaussNorm k t y :=
    algHom_eq k t (IsScalarTower.toAlgHom k L Ω) (t' := algebraMap L Ω t) rfl y
  let a := Field.powerBasisOfFiniteOfSeparable k⟮t⟯ L
  let b := Module.finBasis k⟮t⟯ L
  obtain ⟨K, hK, bound⟩ := (Set.finite_range fun i => ‖(Module.finrank k⟮t⟯ L : k)‖ *
    (gaussNorm k t (b.traceDual i) * (‖((minpoly k⟮t⟯ (algebraMap L Ω a.gen)).natDegree.factorial : k)‖⁻¹ *
      gaussNorm k t (b i)))).bddAbove.exists_ge 1
  refine ⟨K, by positivity, ?_⟩
  rintro (_ | n) z hz x hx
  · obtain rfl : t = 1 := (algebraMap L Ω).injective (by simp [← hz])
    exact (tr isAlgebraic_one).elim
  have key (y) (hy : y ∈ L⟮z⟯) : gaussNorm k t (Algebra.normalizedTrace k⟮t⟯ Ω y).1 ≤
      ‖((minpoly k⟮t⟯ (algebraMap L Ω a.gen)).natDegree.factorial : k)‖⁻¹ * gaussNorm k (algebraMap L Ω t) y := by
    let F := k⟮t⟯⟮z⟯
    have : IsScalarTower k F Ω := .of_algebraMap_eq' rfl
    rw [← norm, ← Algebra.normalizedTrace_trans_apply k⟮t⟯ F Ω, ← Algebra.normalizedTrace_intermediateField]
    refine le_trans (le_of_forall fun v hv => le_trans ?_ (hv.le_gaussNorm _))
      (normalizedTrace_le k (algebraMap L Ω t) (s := algebraMap k⟮t⟯ F (AdjoinSimple.gen k t)) rfl (natDegree_minpoly_le a hy))
    refine normalizedTrace_le_of_rational (k := k) (t := AdjoinSimple.gen k t) (fun c => ?_) hz hv (Subtype.prop _)
    obtain ⟨P, Q, h⟩ := (mem_adjoin_simple_iff k c.1).1 c.2
    exact ⟨P, Q, Subtype.ext (by simpa using h)⟩
  have := gaussNorm_nonneg k (algebraMap L Ω t) x
  rw [← b.traceDual.sum_repr (Algebra.normalizedTrace L Ω x)]
  refine sum_le k t (by positivity) fun i _ => ?_
  have coord : b.traceDual.repr (Algebra.normalizedTrace L Ω x) i =
      Module.finrank k⟮t⟯ L * Algebra.normalizedTrace k⟮t⟯ Ω (algebraMap L Ω (b i) * x) := by
    rw [← Algebra.normalizedTrace_trans_apply k⟮t⟯ L Ω, ← Algebra.smul_def, map_smul,
      Algebra.normalizedTrace_eq_of_finiteDimensional_apply k⟮t⟯, smul_eq_mul,
      mul_inv_cancel_left₀ (by simpa using Module.finrank_pos.ne')]
    simp [mul_comm]
  have := gaussNorm_nonneg k t (b.traceDual i)
  rw [coord, mul_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul k, gaussNorm_smul, IntermediateField.smul_def,
    smul_eq_mul, mul_comm _ (b.traceDual i)]
  grw [gaussNorm_mul_le, key _ (mul_mem (IntermediateField.algebraMap_mem ..) hx), gaussNorm_mul_le, norm,
    ← bound _ ⟨i, rfl⟩]
  simp only [mul_assoc, le_rfl]

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
