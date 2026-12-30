import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.Decomposition.SmallElements

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology Module Matrix ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [hp : Fact p.Prime]
theorem y_det {m : Type} [Fintype m] [DecidableEq m] {u X : Matrix m m ℂ_[p]} (h : Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (u ^ p ^ k - 1)) atTop (𝓝 X)) : laL p u.det X.trace := by
  obtain ⟨g, o⟩ : ∃ g : C(ℂ_[p] × Matrix m m ℂ_[p], ℂ_[p]), ∀ r M, (1 + r • M).det = 1 + M.trace * r + g (r, M) * r ^ 2 := ⟨_, fun r M => by
    have := congrArg (ContinuousMap.evalAlgHom ℂ_[p] ℂ_[p] (r, M)) (det_one_add_smul .fst (of fun i j => ⟨fun z => z.2 i j, by fun_prop⟩))
    rw [AlgHom.map_det, map_add, map_one] at this
    exact this.trans (by simp [trace]; exact .inl rfl)⟩
  have t : Tendsto (fun k : ℕ => algebraMap ℚ_[p] ℂ_[p] (p ^ k)) atTop (𝓝 0) := ((continuous_algebraMap _ _).tendsto' 0 0 (map_zero _)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
  refine (by simpa only [mul_zero, add_zero, id] using ((continuous_id.matrix_trace.tendsto X).comp h).add (((g.continuous.tendsto _).comp (t.prodMk_nhds h)).mul t) : Tendsto _ _ _).congr fun k => (eq_inv_smul_iff₀ (pow_ne_zero k padic_prime_ne_zero)).2 ?_
  have := o (algebraMap ℚ_[p] _ (p ^ k)) (((p : ℚ_[p]) ^ k)⁻¹ • (u ^ p ^ k - 1))
  rw [algebraMap_smul, smul_inv_smul₀ (pow_ne_zero k padic_prime_ne_zero), add_sub_cancel, det_pow] at this
  rw [this, Algebra.smul_def]; simp only [Function.comp_apply]; ring
theorem y_lm {u v A B : ℂ_[p]} (a : laL p u A) (b : laL p v B) : laL p (u * v) (A + B) := (mul_one A ▸ (a.mul (tendsto_pow_prime_pow_one_of_isLog b)).add b :).congr fun k => by simp only [Algebra.smul_def]; ring
theorem y_u {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] {u v A B : M} (a : laL p u A) (b : laL p v B) (e : u = v) : A = B := by subst e; exact tendsto_nhds_unique a b
theorem y_s {C V : Type} [Field C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (S : Submodule C V) : ∃ Ψ : End C V →ₗ[C] Matrix (Fin (finrank C S)) (Fin (finrank C S)) C, Ψ 1 = 1 ∧
    ∀ (X : End C V) (h : ∀ v ∈ S, X v ∈ S), (X.restrict h).trace C S = (Ψ X).trace ∧ ∀ Y : End C V, (∀ v ∈ S, Y v ∈ S) → Ψ (X * Y) = Ψ X * Ψ Y := by
  obtain ⟨Φ, hΦ⟩ := exists_linear_extension_restrict S
  exact ⟨(LinearMap.toMatrix (finBasis C S) (finBasis C S)).toLinearMap ∘ₗ Φ, (congrArg _ (hΦ 1 fun _ => id)).trans (LinearMap.toMatrix_one _), fun X h => ⟨hΦ X h ▸ LinearMap.trace_eq_matrix_trace C _ _, fun Y k =>
    (congrArg _ (show Φ (X * Y) = Φ X * Φ Y by rw [hΦ X h, hΦ Y k]; exact hΦ _ fun v m => h (Y v) (k v m))).trans (LinearMap.toMatrix_mul ..)⟩⟩
theorem y_c {c : ℤ_[p]ˣ} (c0 : ¬ IsOfFinOrder c) : ∃ (N : ℕ) (μ : ℂ_[p]), μ ≠ 0 ∧ laL p (zC p c ^ N) μ := by
  let κ := PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom ℤ_[p])
  have κi : Function.Injective κ := fun _ _ o => Units.ext (Subtype.ext o)
  have : TotallyDisconnectedSpace ℤ_[p]ˣ := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨W, hW⟩ := HyperbolicCurves.exists_openSubgroup_of_eventually_nhds_one₂ ((((show Continuous κ from continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[p]))).sub (continuous_const (y := 1))).norm.tendsto' 1 0 (by simp)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2)))
  have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
  obtain ⟨μ, hμ⟩ := exists_isLog_of_norm_sub_one_le (hW _ (W.toSubgroup.pow_index_mem c))
  have μ0 : μ ≠ 0 := fun o => by
    have := norm_log_sub_log_sub_le_half (hW _ (W.toSubgroup.pow_index_mem c)) (v := 1) (by simp) hμ log_one_eq_zero
    rw [o, sub_self, zero_sub, norm_neg] at this
    exact c0 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, W.toSubgroup.index_ne_zero_of_finite.bot_lt, κi ((sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).trans (map_one κ).symm)⟩)
  exact ⟨W.toSubgroup.index, _, (map_ne_zero _).2 μ0, (((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto μ).comp hμ).congr fun k => by simp [κ, zC, Algebra.smul_def]⟩
theorem y_b {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ] [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] {ρ' : Γ →* M} (c : Continuous ρ') {G : OpenNormalSubgroup Γ} {T : M →ₗ[ℚ_[p]] ℚ_[p]} (t1 : T 1 ≠ 0) {y}
    (y1 : y ∈ tangentConeSubmodule p (ρ'.comp G.toSubgroup.subtype)) (y2 : ∀ e : G.toSubgroup, T (y * ρ' e) = T (ρ' e)) : ∃ g ∈ G, ∃ c : ℤ_[p]ˣ, ¬ IsOfFinOrder c ∧ ∀ g' i, T (((ρ' (g * g') - (c.1 : ℚ_[p]) • ρ' g') ^ G.toSubgroup.index) ^ (i + 1)) = 0 := by
  have : CompactSpace G.toSubgroup := isCompact_iff_compactSpace.1 G.isClosed.isCompact
  let r := ρ'.comp G.toSubgroup.subtype
  have cr : Continuous r := c.comp continuous_subtype_val
  let A := Submodule.span ℚ_[p] (Set.range r)
  have ar e : r e ∈ A := Submodule.subset_span ⟨e, rfl⟩
  have a1 : 1 ∈ A := map_one r ▸ ar 1
  have am {x y} (a : x ∈ A) (b : y ∈ A) : x * y ∈ A := ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono (by rintro _ ⟨_, ⟨e, rfl⟩, _, ⟨e', rfl⟩, rfl⟩; exact ⟨_, map_mul ..⟩))) (Submodule.mul_mem_mul a b)
  obtain ⟨s, g, s0, g1, g2⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule cr y1
  obtain ⟨-, u, hu⟩ := sub_one_mem_of_log_mem
    { carrier := {x ∈ A | ∃ c, ∀ a ∈ A, T (x * a) = c * T a}
      add_mem' := fun ⟨a, c, u⟩ ⟨b, d, v⟩ => ⟨add_mem a b, c + d, fun x m => by simp only [add_mul, map_add, u x m, v x m]⟩
      zero_mem' := ⟨zero_mem _, 0, by simp⟩
      mul_mem' := fun ⟨a, c, u⟩ ⟨b, d, v⟩ => ⟨am a b, c * d, fun x m => by rw [mul_assoc, u _ (am b m), v x m, mul_assoc]⟩
      smul_mem' := fun c _ ⟨a, d, u⟩ => ⟨A.smul_mem c a, c * d, fun x m => by rw [smul_mul_assoc, map_smul, u x m, mul_assoc]; rfl⟩ } g1 g2
    ⟨log_mem_of_pow_sub_one_mem g2 A fun k => sub_mem (map_pow r g k ▸ ar _) a1, s, fun a m => by
      rw [smul_mul_assoc, map_smul]; exact congrArg _ (LinearMap.eqOn_span' (f := T ∘ₗ LinearMap.mulLeft _ y) (g := T) (Set.forall_mem_range.2 y2) m)⟩
  replace hu a (m : a ∈ A) : T (r g * a) = (u + 1) * T a := by simpa [sub_mul, add_mul, sub_eq_iff_eq_add] using hu a m
  have tp (k : ℕ) : T (r g ^ k) = (u + 1) ^ k * T 1 := k.rec (by simp) fun k i => by rw [pow_succ', hu _ (map_pow r g k ▸ ar _), i, pow_succ', mul_assoc]
  have lu : laL p (u + 1) s := by
    have := ((T.continuous_of_finiteDimensional.tendsto _).comp g2).div_const (T 1)
    rw [map_smul, show T y = T 1 by simpa using y2 1, smul_eq_mul, mul_div_cancel_right₀ _ t1] at this
    exact this.congr fun k => by simp only [Function.comp_apply, map_smul, map_sub, tp, smul_eq_mul]; field
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog lu)).eventually_lt_const one_pos).exists
  have n1 : ‖u + 1‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp.out.pos k).ne').1 (by simpa using Padic.norm_eq_of_norm_sub_lt_right (hk.trans_eq norm_one.symm))
  refine ⟨g, g.2, PadicInt.mkUnits n1, fun o => ?_, fun g' => ?_⟩
  · obtain ⟨j, j0, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
    exact smul_ne_zero j0.ne' s0 (y_u (isLog_pow lu j) log_one_eq_zero ((map_pow (PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom ℤ_[p])) (PadicInt.mkUnits n1) j).symm.trans ((congrArg _ o).trans (map_one _))))
  let x : M := r g - (u + 1) • 1
  have cj {a} (m : a ∈ A) : ρ' g' * (a * ρ' g'⁻¹) ∈ A := (Submodule.span_le (p := A.comap (LinearMap.mulLeft _ (ρ' g') ∘ₗ LinearMap.mulRight _ (ρ' g'⁻¹)))).2
    (Set.range_subset_iff.2 fun e => Submodule.subset_span ⟨⟨_, G.isNormal'.conj_mem _ e.2 g'⟩, (map_mul ρ' ..).trans ((congrArg (· * _) (map_mul ρ' ..)).trans (mul_assoc ..))⟩) m
  have q j : (x * ρ' g') ^ (j + 1) * ρ' g'⁻¹ ^ (j + 1) = x * (ρ' g' * ((x * ρ' g') ^ j * ρ' g'⁻¹ ^ j * ρ' g'⁻¹)) := by rw [pow_succ', pow_succ]; simp only [mul_assoc]
  have w (j : ℕ) : (x * ρ' g') ^ j * ρ' g'⁻¹ ^ j ∈ A := j.rec (by simpa) fun j i => q j ▸ am (sub_mem (ar g) (A.smul_mem _ a1)) (cj i)
  have := G.toSubgroup.quotient_finite_of_isOpen G.isOpen
  rw [PadicInt.mkUnits_eq, show ρ' (g * g') - _ = x * ρ' g' from (congrArg₂ _ (map_mul ρ' ..) (smul_one_mul ..).symm).trans (sub_mul ..).symm]
  intro i
  obtain ⟨j, o⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero G.toSubgroup.index_ne_zero_of_finite i.succ_ne_zero)
  have m := am (cj (w j)) (ar ⟨g' ^ (j + 1), o ▸ pow_mul g' _ _ ▸ pow_mem (G.toSubgroup.pow_index_mem g') _⟩)
  have : T (x * _) = 0 := (congrArg T ((sub_mul ..).trans (congrArg _ (smul_one_mul ..)))).trans ((map_sub ..).trans (sub_eq_zero.2 ((hu _ m).trans (map_smul T (u + 1) _).symm)))
  rw [← mul_assoc, ← q, mul_assoc, ← map_pow, show ρ' (g'⁻¹ ^ (j + 1)) * r ⟨g' ^ (j + 1), _⟩ = 1 from (map_mul ρ' ..).symm.trans (by simp), mul_one, ← o, pow_mul] at this
  exact this
set_option maxHeartbeats 400000 in
theorem y_g {Γ M X : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ] [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] [Fintype X] {ρ : Γ →* M} (cρ : Continuous ρ) {T : M →ₗ[ℚ_[p]] ℚ_[p]} (t1 : T 1 ≠ 0)
    (β : M →ₐ[ℚ_[p]] End ℂ_[p] (X → ℂ_[p])) (tβ : ∀ x, (β x).trace _ _ = algebraMap _ _ (T x)) {F : Submodule ℂ_[p] (Γ → ℂ_[p])} (hF : ∀ φ : Dual ℂ_[p] _, (φ <| β <| ρ ·) ∈ F) (kw : ∀ G : OpenSubgroup Γ, ∃ (d : ℕ) (t : Fin d → G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧
      ∀ (a : ℕ) (θ : G →* ℂ_[p]), Continuous θ → (∃ f ∈ F ^ a, ∀ e : G, θ e = f e) → IsOfFinOrder ((∏ i, θ (t i)) ^ 2 * zC p (c ^ (-a : ℤ) : ℤ_[p]ˣ))) {V} (v : V ∈ 𝓝 (1 : Γ)) :
    ∃ g ∈ V, ∃ c : ℤ_[p]ˣ, ¬ IsOfFinOrder c ∧ ∃ N, ∀ g' i, T (((ρ (g * g') - (c.1 : ℚ_[p]) • ρ g') ^ N) ^ (i + 1)) = 0 := by
  have sm {M : Type} [NormedRing M] {G : Type} [Group G] [TopologicalSpace G] {r : G →* M} (c : Continuous r) := ((c.sub (continuous_const (y := 1))).norm.tendsto' 1 0 (by simp)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))
  obtain ⟨B, b1, b2, b3⟩ := mem_nhds_iff.1 ((sm (M := M) cρ).and v)
  obtain ⟨G, hG⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b2 b3
  have : CompactSpace G.toSubgroup := isCompact_iff_compactSpace.1 G.isClosed.isCompact
  let r : G.toSubgroup →* M := ρ.comp G.toSubgroup.subtype
  have cr : Continuous r := cρ.comp continuous_subtype_val
  choose l hl using fun e : G.toSubgroup => exists_isLog_of_norm_sub_one_le (u := r e) (b1 (hG e.2)).1
  let L := Submodule.span ℂ_[p] (β '' tangentConeSubmodule p r)
  have lm e : β (l e) ∈ L := Submodule.subset_span ⟨_, log_mem_tangentCone cr (hl e), rfl⟩
  have rm (A : Subalgebra ℂ_[p] _) (h : ∀ y ∈ L, y ∈ A) e : β (r e) ∈ A := by simpa using add_mem (show β (r e - 1) ∈ A from sub_one_mem_of_log_mem ((A.restrictScalars ℚ_[p]).comap β).toNonUnitalSubalgebra (b1 (hG e.2)).1 (hl e) (h _ (lm e))) A.one_mem
  obtain ⟨d, t, c, c0, kw⟩ := kw G.toOpenSubgroup
  obtain ⟨N, μ, μ0, hμ⟩ := y_c c0
  obtain ⟨z, z1, z2⟩ := a_y2 (L := L) (fun x a y b => ((Submodule.map₂_span_span ..).trans_le (Submodule.span_mono (by
    rintro _ ⟨_, ⟨x, a, rfl⟩, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨_, commutator_mem_tangentCone cr a b, by simp⟩))) (Submodule.apply_mem_map₂ (LinearMap.mul ℂ_[p] _ - (LinearMap.mul ℂ_[p] _).flip) a b)) (L.smul_mem (2 * N / μ) (sum_mem fun i (_ : i ∈ Finset.univ) => lm (t i))) fun S k => by
    obtain ⟨Ψ, p1, p2⟩ := y_s S
    have st := rm { carrier := {y | ∀ v ∈ S, y v ∈ S}, mul_mem' := fun a b v m => a _ (b v m), add_mem' := fun a b v m => add_mem (a v m) (b v m), algebraMap_mem' := fun c _ => S.smul_mem c } k
    obtain ⟨σ, e1⟩ : ∃ σ : G.toSubgroup →* Matrix _ _ ℂ_[p], ∀ e, σ e = Ψ (β (r e)) := ⟨⟨⟨fun e => Ψ (β (r e)), by simp [p1]⟩, fun a b => by simp only [map_mul, (p2 _ (st a)).2 _ (st b)]⟩, fun _ => rfl⟩
    have cΨ : Continuous (Ψ <| β ·) := (Ψ.restrictScalars ℚ_[p] ∘ₗ β.toLinearMap).continuous_of_finiteDimensional
    obtain ⟨j, j0, o⟩ := isOfFinOrder_iff_pow_eq_one.1 (kw _ (detMonoidHom.comp σ) ((cΨ.comp cr).congr fun e => (e1 e).symm).matrix_det ⟨_, a_det fun i j => hF (entryLinearMap _ _ i j ∘ₗ Ψ), fun e => congrArg det (e1 e)⟩)
    have q (s : Finset (Fin d)) : laL p (∏ i ∈ s, (σ (t i)).det) (∑ i ∈ s, (Ψ (β (l (t i)))).trace) := by
      induction s using Finset.cons_induction with
      | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact log_one_eq_zero
      | cons i s _ h =>
        rw [Finset.prod_cons, Finset.sum_cons]
        exact y_lm (y_det (((cΨ.tendsto _).comp (hl _)).congr fun k => by rw [← map_pow σ, e1, ← p1]; simp)) h
    rw [_root_.zpow_neg, map_units_inv, ← div_eq_mul_inv, div_pow, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, Fintype.card_fin] at o
    have := y_u (isLog_pow (isLog_pow (isLog_pow (q .univ) 2) j) N) (isLog_pow (isLog_pow hμ (finrank ℂ_[p] S)) j) ((congrArg (· ^ N) (eq_of_div_eq_one o)).trans (by ring))
    rw [(p2 _ _).1, map_smul, map_sum, trace_smul, trace_sum, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff μ0]
    simp only [nsmul_eq_mul] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 j0.ne') (.trans (by push_cast; ring) this)
  obtain ⟨τ, hτ⟩ := a_tau (p := p)
  obtain ⟨y, y1, y2⟩ : ∃ y ∈ tangentConeSubmodule p r, ∀ e, T (y * r e) = T (r e) := by
    obtain ⟨k, a, x, rfl⟩ := Submodule.mem_span_set'.1 z1
    choose y y1 y2 using fun i => (x i).2
    refine ⟨∑ i, τ (a i) • y i, sum_mem fun i _ => Submodule.smul_mem _ _ (y1 i), fun e => ?_⟩
    have := congrArg τ (LinearMap.isNilpotent_trace_of_isNilpotent (z2 _ (rm _ (fun _ => (Algebra.subset_adjoin ·)) e))).eq_zero
    simp only [← y2, sub_mul, one_mul, Finset.sum_mul, smul_mul_assoc, ← map_mul, map_sub, map_sum, map_smul, tβ, hτ, map_zero, sub_eq_zero, smul_eq_mul, mul_comm (a _), ← Algebra.smul_def] at this
    rw [← this, Finset.sum_mul]
    simp only [map_sum, smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨g, m, c, c0, h⟩ := y_b cρ t1 y1 y2
  exact ⟨g, (b1 (hG m)).2, c, c0, _, h⟩
theorem exists_scalar_isNilpotent_sub_smul {Γ : Type} {n : ℕ} [Group Γ] [TopologicalSpace Γ] [Pf Γ] {ρ : Γ →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]} (cρ : Continuous ρ) (kw : ∀ G : OpenSubgroup Γ, ∃ (d : ℕ) (t : Fin d → G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ ∀ (a : ℕ) (θ : G →* ℂ_[p]), Continuous θ →
    (∃ f ∈ MatrixEntrySpan (bc <| ρ ·) ^ a, ∀ e : G, θ e = f e) → IsOfFinOrder ((∏ i, θ (t i)) ^ 2 * zC p (c ^ (-a : ℤ) : ℤ_[p]ˣ))) {V} (v : V ∈ 𝓝 (1 : Γ)) : ∃ g ∈ V, ∃ c : ℤ_[p]ˣ, ¬ IsOfFinOrder c ∧ ∀ g', IsNilpotent (ρ (g * g') - (c.1 : ℚ_[p]) • ρ g') :=
  have : FiniteDimensional ℚ_[p] (SenTheoryCharts.Mx (Fin (n + 1)) ℚ_[p]) := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix _ _ ℚ_[p]))
  let ⟨g, m, c, c0, _, h⟩ := y_g (M := SenTheoryCharts.Mx _ _) cρ (T := traceLinearMap _ _ _) ((trace_one (n := Fin (n + 1)) (R := ℚ_[p])).trans_ne (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) ((toLinAlgEquiv'.toAlgHom.restrictScalars ℚ_[p]).comp (Algebra.ofId _ ℂ_[p]).mapMatrix)
    (fun x => (trace_toLin'_eq _).trans (AddMonoidHom.map_trace (algebraMap ℚ_[p] ℂ_[p]) x).symm) (fun φ => linear_comp_mem_matrixCoeff (bc <| ρ ·) (φ ∘ₗ toLin'.toLinearMap)) kw v
  ⟨g, m, c, c0, fun g' => .of_pow (a_nil (h g'))⟩
open ProPGrothendieck.IR in
theorem exists_common_scalar_not_isOfFinOrder : SO.ForallSurfaceGroups fun p _ Y => ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G] (α : G →* MulAut Y.Q), (Continuous fun z : G × Y.Q => α z.1 z.2) → Kw p α → ∀ T : Finset (Y.Q →* ℂ_[p]), (∀ ψ ∈ T, IsOpen (ψ.ker : Set Y.Q)) →
    ∃ (g : G) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ ∀ ψ ∈ T, S.IsScalarOnSimpleParts ψ α g (algebraMap ℚ_[p] ℂ_[p] c.1) := by
  intro p _ Y G _ _ _ α cα kw T hT
  have : Pf Y.Q := {}
  let O : OpenSubgroup Y.Q := ⟨⨅ e, ⨅ ψ ∈ T, ψ.ker.comap (α e).toMonoidHom, Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (isCompact_univ.eventually_forall_of_forall_eventually (P := fun y e => ∀ ψ ∈ T, α e y ∈ ψ.ker) fun e _ =>
    T.eventually_all.2 fun ψ m => ((hT ψ m).preimage (cα.comp continuous_swap)).mem_nhds (by simp)) fun y o => by simpa using o)⟩
  have hO y : y ∈ O ↔ ∀ e, ∀ ψ ∈ T, ψ (α e y) = 1 := show y ∈ O.toSubgroup ↔ _ by simp [O]
  obtain ⟨n, x, b, ρ, R, cρ, h⟩ := exists_basis_bc_eq_transpose_toMatrix cα ⟨Y.pro, _, _, _, Y.sf⟩ O fun e y m => (hO _).2 fun e' => by simpa using (hO y).1 m (e' * e)
  obtain ⟨g, g1, c, c0, nl⟩ := exists_scalar_isNilpotent_sub_smul cρ (fun G' => (kw G').imp fun d => .imp fun t => .imp fun c => .imp_right fun k a θ ct ⟨f, m, o⟩ => k a θ ct ⟨f, (show MatrixEntrySpan (bc <| ρ ·) ^ a ≤ CoefficientGermsOfWeight p α a from (Submodule.span_pow ..).trans_le (Submodule.span_mono fun f m => by
    obtain ⟨u, rfl⟩ := Set.mem_pow.1 m
    choose z hz using fun i => (u i).2
    choose l l1 l2 using fun i => a_ex O (b i).2
    exact ⟨a, fun _ => O, (l <| z · |>.1), (x <| z · |>.2), 1, fun _ => l1 _, by simp, .of_forall fun e => by simp [List.prod_ofFn, ← hz, (h e).2.2, ← l2, -map_apply]⟩)) m, o⟩) (eventually_act_mul_inv_mem_openSubgroup cα O)
  refine ⟨g, c, c0, fun ψ m => ?_⟩
  have o1 y (o : y ∈ O) : ψ y = 1 := by simpa using (hO y).1 o 1 ψ m
  have kg : ψ ∘ α g = ψ := funext fun y => by simpa [mul_inv_eq_one₀ ((Group.isUnit y).map ψ).ne_zero] using o1 _ (g1 y)
  let r : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] additiveMapsSubmodule p (∅ : Set O) := (LinearMap.funLeft _ _ Subtype.val).restrict fun c m => ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp continuous_subtype_val, fun y z => ((mem_continuousTwistedCocycles_iff₂.1 m).2 y z).trans (by rw [o1 y y.2, one_mul]; rfl), nofun⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have kr : (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) = r.ker := Submodule.ext fun c => ⟨fun o => let ⟨a, o⟩ := Submodule.mem_span_singleton.1 o; Subtype.ext (funext fun y => (congrFun o y.1).symm.trans (by simp [o1 y y.2])),
    fun o => coboundary_of_vanish_on_powers c.2 fun y _ => (O.toSubgroup.exists_pow_mem_of_index_ne_zero O.toSubgroup.index_ne_zero_of_finite y).imp fun k w => ⟨w.1, congrArg (·.1 ⟨_, w.2.2⟩) o⟩⟩
  let i := Submodule.liftQ _ r kr.le
  have on e (k : ψ ∘ α e = ψ) : i ∘ₗ Classical.epsilon (IsActionOnCohomology ψ (α e)) = R e ∘ₗ i := by
    let F : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (LinearMap.funLeft _ _ (α e)).restrict fun c m => mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp (cα.comp (.prodMk_right e)), fun y z => (congrArg c (map_mul ..)).trans (((mem_continuousTwistedCocycles_iff₂.1 m).2 _ _).trans (by rw [show ψ (α e y) = ψ y from congrFun k y]; rfl))⟩
    have q (c c' : ContinuousTwistedCocycles ψ) (o : c'.1 = c.1 ∘ α e) : r c' = R e (r c) := Subtype.ext (funext fun y => (congrFun o y).trans ((h e).1 (r c) y).symm)
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    obtain ⟨c', a, b⟩ := Classical.epsilon_spec (p := IsActionOnCohomology ψ (α e)) ⟨Submodule.mapQ _ _ F fun c o => kr.ge ((q c _ rfl).trans ((congrArg _ (kr.le o)).trans (map_zero _))), fun c => ⟨F c, rfl, rfl⟩⟩ c
    exact (congrArg i b).trans (q c c' a)
  refine ⟨kg, fun g' k => sub_eq_zero.1 ?_⟩
  obtain ⟨N, z⟩ : IsNilpotent (R (g * g') - algebraMap ℚ_[p] ℂ_[p] c.1 • R g') := by
    have := (nl g').map (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix
    rwa [map_sub, map_smul, show AlgHom.mapMatrix _ _ = _ from (h _).2.1, show AlgHom.mapMatrix _ _ = _ from (h _).2.1, ← algebraMap_smul ℂ_[p], ← transpose_smul, ← transpose_sub, isNilpotent_transpose_iff, ← map_smul, ← map_sub, LinearMap.isNilpotent_toMatrix_iff] at this
  rw [S.tz, S.tz, ← smul_eq_mul (algebraMap _ _ _), ← map_smul, ← map_sub]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨N, LinearMap.ext fun v => (Submodule.ker_liftQ_eq_bot' _ r kr).le (LinearMap.mem_ker.2 <| (LinearMap.comp_apply i _ v).symm.trans <| (LinearMap.congr_fun (End.commute_pow_left_of_commute (f := i) ?_ N) v).symm.trans (LinearMap.congr_fun z _))⟩).eq_zero
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul, ← on g' k, ← on _ (by rw [map_mul]; exact (congrArg (· ∘ α g') kg).trans k)]
end ProPGrothendieck.MonodromyTensorLemmas.A
