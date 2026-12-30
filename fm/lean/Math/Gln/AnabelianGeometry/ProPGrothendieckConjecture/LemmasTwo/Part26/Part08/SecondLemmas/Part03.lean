import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.S
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F] {u : F} {L : IntermediateField k F} [Algebra.IsAlgebraic k⟮u⟯ F]
open scoped algebraAdjoinAdjoin in
theorem exists_fg_submodule_integral_elements (ht : Transcendental k u) (m : u ∈ L) (fg : L.FG) : subsetConditionOverSubfield k⟮u⟯ L ∧ ∃ M : Submodule (Algebra.adjoin k {u}) F, M.FG ∧ ∀ z, z ∈ M ↔ z ∈ L ∧ IsIntegral (Algebra.adjoin k {u}) z := by
  obtain ⟨S, rfl⟩ := fg
  let A := Algebra.adjoin k {u}
  let E := adjoin k⟮u⟯ (S : Set F)
  have hE : ∀ z, z ∈ adjoin k (S : Set F) ↔ z ∈ E := fun z => by
    simp only [E]; rw [← extendScalars_adjoin (adjoin_simple_le_iff.2 m)]; rfl
  have : FiniteDimensional k⟮u⟯ E := finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have : IsPrincipalIdealRing A := .of_surjective _ (Polynomial.algEquivOfTranscendental k u ht).surjective
  have : CharZero k⟮u⟯ := algebraRat.charZero _
  have : IsScalarTower A (integralClosure A E) E := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite A (integralClosure A E) := IsIntegralClosure.finite A k⟮u⟯ E _
  let v : E →ₐ[A] F := E.val.restrictScalars A
  let w : integralClosure A E →ₗ[A] F := (v.comp (integralClosure A E).val).toLinearMap
  refine ⟨(p1_D E).imp fun d h g o => h g fun i => (hE _).1 (o i), Submodule.map w ⊤, Module.Finite.fg_top.map w, fun z => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨a, -, rfl⟩
    exact ⟨(hE _).2 a.1.2, IsIntegral.map v a.2⟩
  · exact ⟨⟨⟨z, (hE z).1 h.1⟩, (isIntegral_algHom_iff v Subtype.val_injective).1 h.2⟩, trivial, rfl⟩
theorem exists_parameter_generating_of_totally_ramified [IsAlgClosed k] (ht : Transcendental k u) (m : u ∈ L) (fg : L.FG) (h : ∀ V V', IsPlaceTrivialOnConstants k V → IsPlaceTrivialOnConstants k V' → V.valuation u < 1 → V'.valuation u < 1 → ∀ a ∈ L, a ∈ V ↔ a ∈ V') :
    ∃ (π : F) (e : ℕ) (c : k), 0 < e ∧ c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {u}) ((π ^ e / u - algebraMap k F c) ^ e / u) ∧
      ∀ N : Submodule k F, (∀ y ∈ N, u * y ∈ N) → (∀ i < e, π ^ i ∈ N) → ∀ a ∈ L, ∃ q ∈ k⟮u⟯, q ≠ 0 ∧ q * a ∈ N := by
  classical
  obtain ⟨d, M, fM, hM⟩ := exists_fg_submodule_integral_elements ht m fg
  simp only [p1_int] at hM ⊢
  obtain ⟨V, v0, v1, l⟩ := FinitelyGeneratedFields.exists_valuationSubring_valuation_sub_const_lt_one u ht (0 : k)
  have v := place_of_ne_top_of_isAlgClosed v0 v1
  have u0 : u ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have up : 0 < V.valuation u := by simpa [pos_iff_ne_zero] using u0
  obtain ⟨s, s1, s2, s3⟩ := exists_max_valuation_lt_one_mem v l d (by simpa using m)
  obtain ⟨j, f, f1, f2⟩ := p1_den u s (0 : k)
  simp only [map_zero, sub_zero] at l f1 f2
  have uV := (V.valuation_le_one_iff _).1 l.le
  have kB : ∀ a ∈ L, V.valuation a ≤ 1 → (∀ W, IsPlaceTrivialOnConstants k W → u ∈ W → ¬ W.valuation u < 1 → a ∈ W) → a ∈ regularWhereRegularSubring k u := fun a o r g =>
    p1_R.2 fun W w n => by_cases (fun q => (h V W v w l q a o).1 ((V.valuation_le_one_iff _).1 r)) (g W w n)
  have dv : ∀ b ∈ L, b ∈ regularWhereRegularSubring k u → V.valuation b ≤ V.valuation u → b / u ∈ regularWhereRegularSubring k u := fun b o r g =>
    kB _ (div_mem o m) (by rwa [map_div₀, div_le_one₀ up]) fun W w n q => by rw [div_eq_mul_inv]; exact mul_mem (p1_R.1 r W w n) (p1_inv q)
  have cB : ∀ c, algebraMap k F c ∈ regularWhereRegularSubring k u := fun c => p1_R.2 fun W w _ => place_algebraMap_mem w c
  obtain ⟨π, p1, p2, p3, p4⟩ : ∃ π ∈ L, π ∈ regularWhereRegularSubring k u ∧ V.valuation π < 1 ∧ ∀ a ∈ L, V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
    have a : V.valuation (aeval u f) = 1 := by simpa using V.valuation.map_one_add_of_lt (f1 V v l).1
    have b : aeval u f * s ∈ L := mul_mem (adjoin_simple_le_iff.2 m (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton k u))) s1
    have c : V.valuation (aeval u f * s) = V.valuation s := by rw [map_mul, a, one_mul]
    exact ⟨_, b, kB _ b (c ▸ s2.le) f2, c ▸ s2, c ▸ s3⟩
  have pp : 0 < V.valuation π := up.trans_le (p4 u m l)
  have st : ∀ a ∈ L, ∀ i, V.valuation (a / π ^ i) < 1 → V.valuation a ≤ V.valuation π ^ (i + 1) := fun a o i r => by
    have := p4 _ (div_mem o (pow_mem p1 i)) r
    rwa [map_div₀, map_pow, div_le_iff₀ (pow_pos pp i), ← pow_succ'] at this
  have ex : ∃ n, V.valuation π ^ n ≤ V.valuation u := (p1_arc u u⁻¹ v p3).imp fun n o => by
    have := o n le_rfl
    rwa [← V.valuation_le_one_iff, ← div_eq_mul_inv, map_div₀, div_le_one₀ up, map_pow] at this
  obtain ⟨e, e0, he⟩ : ∃ e, 0 < e ∧ V.valuation π ^ e = V.valuation u := by
    have a := Nat.find_spec ex
    have b := @Nat.find_min _ _ ex
    generalize Nat.find ex = n at a b
    obtain _ | n := n
    · exact (l.not_ge (by simpa using a)).elim
    exact ⟨_, n.succ_pos, a.antisymm (st u m n (by rw [map_div₀, map_pow, div_lt_one₀ (pow_pos pp n)]; exact not_le.1 (b n.lt_succ_self)))⟩
  have η1 : V.valuation (π ^ e / u) = 1 := by rw [map_div₀, map_pow, he, div_self up.ne']
  obtain ⟨c, hc⟩ := place_exists_residue u v ((V.valuation_le_one_iff _).1 η1.le)
  have yL := sub_mem (div_mem (pow_mem p1 e) m) (L.algebraMap_mem c)
  refine ⟨π, e, c, e0, fun o => by simp [o, η1] at hc, dv _ (pow_mem yL e) (pow_mem (sub_mem (dv _ (pow_mem p1 e) (pow_mem p2 e) (by rw [map_pow, he])) (cB c)) e)
    (by rw [map_pow, ← he]; exact pow_le_pow_left' (p4 _ yL hc) e), fun N n1 n2 a aL => ?_⟩
  have xp : ∀ b ∈ L, b ∈ regularWhereRegularSubring k u → ∀ i ≤ e, ∃ n ∈ N, n ∈ L ∧ n ∈ regularWhereRegularSubring k u ∧ V.valuation (b - n) ≤ V.valuation π ^ i := fun b o r i => by
    induction i with
    | zero => exact fun _ => ⟨0, zero_mem _, zero_mem _, zero_mem _, by simpa using p1_R.1 r V v uV⟩
    | succ i ih =>
      intro g
      obtain ⟨n, a1, a2, a3, a4⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := place_exists_residue u v (x := (b - n) / π ^ i) (by rwa [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos pp i)])
      have q : n + algebraMap k F z * π ^ i ∈ L := add_mem a2 (mul_mem (L.algebraMap_mem z) (pow_mem p1 i))
      have π0 : π ≠ 0 := fun o => by simp [o] at pp
      refine ⟨_, add_mem a1 (by rw [← Algebra.smul_def]; exact N.smul_mem z (n2 i g)), q, add_mem a3 (mul_mem (cB z) (pow_mem p2 i)), st _ (sub_mem o q) i ?_⟩
      convert hz using 2
      field_simp; ring
  let A := Algebra.adjoin k {u}
  have sN : ∀ r ∈ A, ∀ y ∈ N, r * y ∈ N := fun r o => by
    induction o using Algebra.adjoin_induction with
    | mem x o => exact o ▸ n1
    | algebraMap r => exact fun y o => by rw [← Algebra.smul_def]; exact N.smul_mem r o
    | add x z _ _ a b => exact fun y o => by rw [add_mul]; exact add_mem (a y o) (b y o)
    | mul x z _ _ a b => exact fun y o => by rw [mul_assoc]; exact a _ (b y o)
  let N' : Submodule A F := { N.toAddSubmonoid with smul_mem' := fun r y o => sN r r.2 y o }
  let U : A := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  obtain ⟨r, r1, r2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := Ideal.span {U}) (N := N') fM le_rfl fun b o => by
    rw [hM] at o
    obtain ⟨n, a1, a2, a3, a4⟩ := xp b o.1 o.2 e le_rfl
    refine Submodule.mem_sup.2 ⟨n, a1, U • ((b - n) / u), Submodule.smul_mem_smul (Ideal.mem_span_singleton_self U)
      ((hM _).2 ⟨div_mem (sub_mem o.1 a2) m, dv _ (sub_mem o.1 a2) (sub_mem o.2 a3) (he ▸ a4)⟩), ?_⟩
    change n + u * ((b - n) / u) = b
    field_simp; ring
  have : Algebra.IsAlgebraic A F := isAlgebraic_adjoin_iff_top.1 inferInstance
  obtain ⟨b, b0, i⟩ := (this.1 a).exists_integral_multiple
  have AK : ∀ z : A, z.1 ∈ k⟮u⟯ := fun z => algebra_adjoin_le_adjoin _ _ z.2
  refine ⟨(r * b).1, AK _, fun o => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 r1
    rw [(mul_eq_zero.1 (show r * b = 0 from Subtype.ext o)).resolve_right b0] at ht
    have := valuation_mul_lt_one_of_mem₈ l (p1_R.1 (p1_int.1 (isIntegral_algebraMap (x := t))) V v uV)
    rw [show algebraMap A F t * u = 0 - 1 from congrArg Subtype.val ht] at this
    simp at this
  · have := r2 (Submodule.smul_mem_pointwise_smul _ r M ((hM _).2 ⟨mul_mem (adjoin_simple_le_iff.2 m (AK b)) aL, p1_int.1 i⟩))
    rw [MulMemClass.coe_mul, mul_assoc]; exact this
end
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w w' : AbsoluteValue F ℝ} {u x t : F}
theorem exists_val_bound_of_isIntegral_adjoin {z : F} (h : IsIntegral (Algebra.adjoin (Qb p) {u}) z) : ∃ C : ℝ, 0 < C ∧ ∀ w, NormalizedValueCondition p w → w u ≤ 1 → w z ≤ C := by
  have a : ∀ r ∈ Algebra.adjoin (Qb p) {u}, ∃ C : ℝ, ∀ w, NormalizedValueCondition p w → w u ≤ 1 → w r ≤ C := fun r o => by
    induction o using Algebra.adjoin_induction with
    | mem x o => exact ⟨1, fun w _ l => o ▸ l⟩
    | algebraMap r => exact ⟨_, fun w n _ => (n.2 r).le⟩
    | add x z _ _ a b => exact a.elim fun c a => b.elim fun d b => ⟨c + d, fun w n l => (w.add_le x z).trans (add_le_add (a w n l) (b w n l))⟩
    | mul x z _ _ a b => exact a.elim fun c a => b.elim fun d b => ⟨c * d, fun w n l => (map_mul w x z).trans_le (mul_le_mul (a w n l) (b w n l) (w.nonneg _) ((w.nonneg _).trans (a w n l)))⟩
  choose C hC using a
  obtain ⟨P, mo, e⟩ := h
  obtain ⟨D, hD⟩ := (insert 1 ((Finset.range P.natDegree).image fun i => C _ (P.coeff i).2)).exists_le
  have d1 := hD 1 (by simp)
  refine ⟨D, by linarith, fun w n l => not_lt.1 fun g => ?_⟩
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have z0 : 0 < w z := by linarith
  obtain ⟨i, o, b⟩ := n.1.finset_image_add_of_nonempty (fun i => algebraMap _ F (P.coeff i) * z ^ i) (s := Finset.range P.natDegree) (Finset.nonempty_iff_ne_empty.2 fun o => by
    rw [o, Finset.sum_empty, zero_eq_neg] at e
    exact (pow_pos z0 _).ne' (by rw [← map_pow, e, map_zero]))
  rw [e, w.map_neg, map_mul, map_pow, map_pow] at b
  have c : w (algebraMap _ F (P.coeff i)) < w z := ((hC _ (P.coeff i).2 w n l).trans (hD _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ o)))).trans_lt g
  refine ((mul_lt_mul_of_pos_right c (pow_pos z0 i)).trans_le ?_).not_ge b
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (Finset.mem_range.1 o)
set_option synthInstance.maxSize 640 in
theorem liesOverDiscBoundary_of_val_eq_one (n : NormalizedValueCondition p w) (a : w t = 1) (b : ∀ c : Qb p, ‖c‖ = 1 → ¬ w (t - algebraMap _ F c) < 1) : LiesOverDiscBoundary p w t := ⟨n, fun c => by
  have d : w (-algebraMap _ F c) = ‖c‖ := by rw [w.map_neg, n.2]
  by_cases o : ‖c‖ = 1
  · refine le_antisymm ?_ (by rw [o, max_self]; exact not_lt.1 (b c o))
    rw [sub_eq_add_neg, ← a, ← d]; exact n.1 _ _
  · rw [sub_eq_add_neg, n.1.add_eq_max_of_ne w.map_neg (by rw [a, d]; exact Ne.symm o), a, d]⟩
theorem nonarchimedean_pow_sub_pow_lt_one (n : IsNonarchimedean w) (a : w x ≤ 1) (b : w t ≤ 1) (c : w (x - t) < 1) (i : ℕ) : w (x ^ i - t ^ i) < 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show x ^ (i + 1) - t ^ (i + 1) = (x ^ i - t ^ i) * x + (x - t) * t ^ i by ring]
    refine (n _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) ih a
    · exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) c (by rw [map_pow]; exact pow_le_one₀ (w.nonneg _) b)
theorem val_aeval_eq_of_liesOverDiscBoundary (g : LiesOverDiscBoundary p w x) (g' : LiesOverDiscBoundary p w' t) (P : (Qb p)[X]) : w' (aeval t P) = w (aeval x P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, aeval_C, g.1.2, g'.1.2, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, aeval_X, g.2, g'.2]
theorem val_sum_smul_eq_val_aeval (g : LiesOverDiscBoundary p w x) (h : ∀ P : (Qb p)[X], w (aeval x P) < 1 → ∀ i, ‖P.coeff i‖ < 1) (g' : LiesOverDiscBoundary p w' t) {f : ℕ → F} (s : ∀ i, w' (f i - t ^ i) < 1) (P : (Qb p)[X]) :
    w' (P.sum fun i c => c • f i) = w (aeval x P) := by
  obtain rfl | P0 := eq_or_ne P 0
  · simp
  obtain ⟨i, o, b⟩ := g'.1.1.finset_image_add_of_nonempty (fun i => P.coeff i • (f i - t ^ i)) (support_nonempty.2 P0)
  have c0 := norm_pos_iff.2 (mem_support_iff.1 o)
  have c : ‖P.coeff i‖ ≤ w (aeval x P) := not_lt.1 fun l => by
    have := h (C (P.coeff i)⁻¹ * P) (by rwa [map_mul, aeval_C, map_mul, g.1.2, norm_inv, inv_mul_lt_one₀ c0]) i
    rw [coeff_C_mul, inv_mul_cancel₀ (mem_support_iff.1 o), norm_one] at this
    exact this.false
  rw [← val_aeval_eq_of_liesOverDiscBoundary g g'] at c ⊢
  rw [Algebra.smul_def, map_mul, g'.1.2] at b
  rw [← g'.1.1.add_eq_right_of_lt w'.map_neg (b.trans_lt ((mul_lt_of_lt_one_right c0 (s i)).trans_le c)), aeval_def, eval₂_eq_sum, Polynomial.sum, Polynomial.sum, ← Finset.sum_add_distrib]
  simp only [Algebra.smul_def, mul_sub, sub_add_cancel]
end
set_option synthInstance.maxSize 640 in
theorem t1h_h3 : H3 := by
  intro p _ F _ _ u L ht al m fg h
  obtain ⟨π, e, c, e0, c0, hi, hN⟩ := exists_parameter_generating_of_totally_ramified ht m fg h
  obtain ⟨C, C0, hC⟩ := exists_val_bound_of_isIntegral_adjoin hi
  have cp := norm_pos_iff.2 c0
  obtain ⟨ρ, ρ0, ρ1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min one_pos (div_pos (pow_pos cp e) C0))
  rw [lt_min_iff, lt_div_iff₀ C0] at ρ1
  have r0 := norm_pos_iff.1 ρ0
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (ρ * c) e0
  have β0 : β ≠ 0 := fun o => mul_ne_zero r0 c0 (by rw [← hβ, o, zero_pow e0.ne'])
  have nz : ∀ {a : Qb p}, a ≠ 0 → algebraMap _ F a ≠ 0 := (_root_.map_ne_zero _).2
  obtain ⟨x, rfl⟩ : ∃ x, u = algebraMap _ F ρ * x := ⟨_, (mul_inv_cancel_left₀ (nz r0) u).symm⟩
  obtain ⟨t, rfl⟩ : ∃ t, π = algebraMap _ F β * t := ⟨_, (mul_inv_cancel_left₀ (nz β0) π).symm⟩
  have hx : Transcendental (Qb p) x := fun o => ht ((isAlgebraic_algebraMap ρ).mul o)
  have x0 : x ≠ 0 := fun o => hx (o ▸ isAlgebraic_zero)
  have K : (Qb p)⟮algebraMap _ F ρ * x⟯ = (Qb p)⟮x⟯ := le_antisymm (adjoin_simple_le_iff.2 (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)))
    (adjoin_simple_le_iff.2 (by simpa [nz r0] using mul_mem (inv_mem (IntermediateField.algebraMap_mem _ ρ)) (mem_adjoin_simple_self (Qb p) (algebraMap _ F ρ * x))))
  have KL := adjoin_simple_le_iff.2 m
  rw [K] at al hN KL ⊢
  obtain ⟨w, w1, w2, w3, w4⟩ := CurveTowers.M.cm_abs hx al
  have g : LiesOverDiscBoundary p w x := liesOverDiscBoundary_of_val_eq_one ⟨w1, w2⟩ w3 fun c _ l => (w4 (X - Polynomial.C c) (by simpa using l) 1).ne (by rw [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, norm_one])
  have key : ∀ w', LiesOverDiscBoundary p w' x → ∀ P : (Qb p)[X], w' (P.sum fun i c => c • (x ^ (i / e) * t ^ (i % e))) = w (aeval x P) := fun w' g' => by
    have x1 : w' x = 1 := by simpa using g'.2 0
    have a := hC w' g'.1 (by rw [map_mul, x1, g'.1.2, mul_one]; exact ρ1.1.le)
    rw [show (algebraMap _ F β * t) ^ e / (algebraMap _ F ρ * x) - algebraMap _ F c = algebraMap _ F c * (t ^ e - x) / x by
      have := nz r0
      rw [mul_pow, ← map_pow, hβ, map_mul]; field_simp, map_div₀, map_pow, map_div₀, map_mul, map_mul, x1, g'.1.2, g'.1.2, mul_one, div_one, div_le_iff₀' ρ0] at a
    have b : w' (t ^ e - x) < 1 := (mul_lt_iff_lt_one_right cp).1 (lt_of_pow_lt_pow_left₀ e cp.le (a.trans_lt ρ1.2))
    have t1 : w' t = 1 := (pow_eq_one_iff_of_nonneg (w'.nonneg _) e0.ne').1 (by
      rw [← map_pow, ← sub_add_cancel (t ^ e) x, g'.1.1.add_eq_right_of_lt w'.map_neg (b.trans_eq x1.symm), x1])
    refine val_sum_smul_eq_val_aeval g w4 (t := t) (liesOverDiscBoundary_of_val_eq_one g'.1 t1 fun d d1 l => ?_) fun i => ?_
    · have := g'.1.1 (t ^ e - algebraMap _ F d ^ e) (x - t ^ e)
      rw [add_comm, sub_add_sub_cancel, ← map_pow, g'.2, map_pow, w'.map_sub x] at this
      exact (max_lt (nonarchimedean_pow_sub_pow_lt_one g'.1.1 t1.le (by rw [g'.1.2, d1]) l e) b).not_ge ((le_max_left _ _).trans this)
    · rw [show x ^ (i / e) * t ^ (i % e) - t ^ i = -((t ^ e) ^ (i / e) - x ^ (i / e)) * t ^ (i % e) by rw [neg_sub, sub_mul, ← pow_mul, ← pow_add, Nat.div_add_mod], map_mul, map_pow, t1, one_pow, mul_one, w'.map_neg]
      exact nonarchimedean_pow_sub_pow_lt_one g'.1.1 (by rw [map_pow, t1, one_pow]) x1.le b _
  have wu : w (algebraMap _ F ρ * x) < 1 := by rw [map_mul, w3, w2, mul_one]; exact ρ1.1
  refine ⟨w, ⟨wu, ‖ρ‖, g.1, wu.le, ρ0, fun d => ?_⟩, fun w' n => ⟨fun o => ⟨w, Finset.mem_singleton_self w, fun a aL => ?_⟩, fun ⟨_, o, r⟩ a aK => Finset.mem_singleton.1 o ▸ r a (KL aK)⟩⟩
  · rw [← mul_inv_cancel_left₀ r0 d, map_mul, ← mul_sub, map_mul, w2, g.2]
    exact le_mul_of_one_le_right ρ0.le (le_max_left _ _)
  have g' : LiesOverDiscBoundary p w' x := ⟨n, fun d => (o _ (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))).trans (g.2 d)⟩
  obtain ⟨q, qK, q0, hq⟩ := hN (Submodule.span _ (Set.range fun i => x ^ (i / e) * t ^ (i % e))) (fun y o => by
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    induction o using Submodule.span_induction with
    | mem y o =>
      obtain ⟨i, rfl⟩ := o
      exact Submodule.subset_span ⟨i + e, by simp only [Nat.add_div_right _ e0, Nat.add_mod_right]; ring⟩
    | zero => simp
    | add y z _ _ a b => rw [mul_add]; exact add_mem a b
    | smul r y _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a) (fun i l => by
    rw [mul_pow, ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp [Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]⟩)) a aL
  obtain ⟨P, hP⟩ : ∃ P : (Qb p)[X], (P.sum fun i c => c • (x ^ (i / e) * t ^ (i % e))) = q * a := by
    generalize q * a = y at hq
    induction hq using Submodule.span_induction with
    | mem y o => exact o.elim fun i o => ⟨monomial i 1, by rw [sum_monomial_index _ _ (by simp), one_smul]; exact o⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ a b => exact a.elim fun P a => b.elim fun Q b => ⟨P + Q, by rw [sum_add_index _ _ _ (by simp) (by simp [add_smul]), a, b]⟩
    | smul r y _ a => exact a.elim fun P a => ⟨r • P, by rw [sum_smul_index _ _ _ (by simp), ← a, Polynomial.sum, Polynomial.sum, Finset.smul_sum]; simp only [mul_smul]⟩
  have := (key w' g' P).trans (key w g P).symm
  rw [hP, map_mul, map_mul, o q qK] at this
  exact mul_left_cancel₀ (w.ne_zero q0) this
theorem h3_holds : H3 := t1h_h3
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
