import Gln.GaussianModel.AllRanks.Ball.Gap.Proper

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set 𝔸
open Real (Angle)
set_option linter.unusedSectionVars false

variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousConstSMul ℚ Q]

inductive Cone (l : Dual Q →+ ℝ) : C(Q, ℝ) → C(Q, ℝ) → Prop
  | wave (ξ) : Cone l (cosCharacter 0 ξ) (cosCharacter (-(l ξ : Angle)) ξ)
  | add {f f' g g'} : Cone l f f' → Cone l g g' → Cone l (f + g) (f' + g')
  | smul {c : ℝ} {f f'} : 0 ≤ c → Cone l f f' → Cone l (c • f) (c • f')

namespace Cone
variable {l : Dual Q →+ ℝ} {f f' g g' : C(Q, ℝ)}

theorem one : Cone l 1 1 := by simpa [cosCharacter_zero] using wave (l := l) 0

theorem mul (a : Cone l f f') (b : Cone l g g') : Cone l (f * g) (f' * g') := by
  induction a with
  | add _ _ a b => simpa [add_mul] using a.add b
  | smul p _ a => simpa using a.smul p
  | wave ξ => induction b with
    | add _ _ a b => simpa [mul_add] using a.add b
    | smul p _ a => simpa using a.smul p
    | wave η =>
      rw [cosCharacter_mul, cosCharacter_mul, add_zero, sub_zero, ← neg_add, ← neg_sub', ← Real.Angle.coe_add, ← Real.Angle.coe_sub, ← map_add, ← map_sub]
      exact ((wave _).add (wave _)).smul (by norm_num)

theorem pow (a : Cone l f f') : ∀ k : ℕ, Cone l (f ^ k) (f' ^ k)
  | 0 => by simpa using one
  | k + 1 => by simpa only [pow_succ] using (a.pow k).mul a

end Cone

theorem exists_near {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Γ : AddSubgroup (Dual Q)) (P : Dual Q →+ E)
    {π : E → Q} (c : Tendsto π (𝓝 0) (𝓝 0)) (e : ∀ (ξ : Dual Q) v, ξ (π v) = (inner ℝ (P ξ) v : ℝ)) (h : ∀ R, EquicontinuousCharacters {ξ | ξ ∈ Γ ∧ ‖P ξ‖ ≤ R})
    {U : Set E} (u : U ∈ 𝓝 0) : ∀ᶠ x in 𝓝 0, ∃ v ∈ U, ∀ ξ ∈ Γ, ξ (x - π v) = 0 := by
  classical
  obtain ⟨κ, a, -, span, li⟩ := exists_linearIndependent' ℝ fun ξ : Γ => P ξ
  have := li.finite
  have := Fintype.ofFinite κ
  obtain ⟨d, du⟩ : ∃ d : κ → E, ∀ i j, inner ℝ (P (a j)) (d i) = if j = i then 1 else 0 := by
    obtain ⟨g, k⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 li)
    refine ⟨fun i => (InnerProductSpace.toDual ℝ E).symm (Finsupp.lapply i ∘ₗ g).toContinuousLinearMap, fun i j => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simpa [Finsupp.single_apply] using congrArg (· i) (LinearMap.congr_fun k (.single j 1))
  let v (x : Q) : E := ∑ i, ((a i).1 x).toReal • d i
  have t : Tendsto v (𝓝 0) (𝓝 0) := by
    have (ξ : Dual Q) : Tendsto (fun x => (ξ x).toReal) (𝓝 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [abs_toReal] using (map_continuous ξ).norm.tendsto 0)
    simpa using tendsto_finsetSum Finset.univ fun i _ => (this (a i)).smul_const (d i)
  have t' : Tendsto (fun x => x - π (v x)) (𝓝 0) (𝓝 0) := by simpa using tendsto_id.sub (c.comp t)
  filter_upwards [t u, t'.eventually (h (∑ i, ‖P (a i)‖) 1 one_pos)] with x m s
  have z (i) : Dual.eval (x - π (v x)) (a i) = 0 := show (a i).1 _ = 0 by simp [e, v, inner_sum, inner_smul_right, du]
  refine ⟨v x, m, fun ξ l => angle_eq_zero fun k => ?_⟩
  obtain ⟨c, r⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span.ge (Submodule.subset_span ⟨⟨k • ξ, nsmul_mem l k⟩, rfl⟩))
  have s : ∀ ξ, ξ ∈ Γ ∧ ‖P ξ‖ ≤ ∑ i, ‖P (a i)‖ → ‖Dual.eval (x - π (v x)) ξ‖ < 1 := s
  have := s (k • ξ - ∑ i, ⌊c i⌋ • (a i).1) ⟨sub_mem (nsmul_mem l k) (sum_mem fun i _ => zsmul_mem (a i).2 _), by
    dsimp only at r
    rw [map_sub, ← r, map_sum, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Function.comp_apply, ← sub_smul, Int.self_sub_floor, norm_smul_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le⟩
  simp only [map_sub (Dual.eval _), map_sum, map_zsmul, z, smul_zero, Finset.sum_const_zero, sub_zero, map_nsmul] at this
  exact this

variable [LocallyCompactSpace Q] [T2Space Q] [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure] [(volume : Measure Q).Regular]
  (M : Motion n Q) {b φ : C(Q, ℝ)}

theorem exists_point_of_cone {l : Dual Q →+ ℝ} (c : HasCompactSupport φ) (p : ∀ x, 0 ≤ φ x) (o : φ 0 ≠ 0)
    (h : ∀ f f', Cone l f f' → (∀ x, 0 ≤ f x) → dens φ f ≤ 2 * dens φ f') : ∃ x ∈ tsupport φ, ∀ ξ : Dual Q, ξ x = l ξ := by
  classical
  refine (IsCompact.inter_iInter_nonempty c (fun ξ : Dual Q => {x | ξ x = l ξ}) (fun ξ => isClosed_eq ξ.continuous continuous_const) fun F => ?_).imp
    fun x h => ⟨h.1, mem_iInter.1 h.2⟩
  let P (θ : Dual Q → Angle) : C(Q, ℝ) := ∑ ξ ∈ F, (1 + cosCharacter (θ ξ) ξ) + 1
  have e (θ x) : P θ x = ∑ ξ ∈ F, (1 + (θ ξ + ξ x).cos) + 1 := by simp [P]
  have pos (θ x) : 0 < P θ x := e θ x ▸ add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun ξ _ => by
    rw [← Real.Angle.cos_toReal]; linarith [Real.neg_one_le_cos (θ ξ + ξ x).toReal]) one_pos
  have cone : Cone l (P fun _ => 0) (P fun ξ => -(l ξ : Angle)) := .add (F.induction (by simpa using Cone.one.smul le_rfl) fun ξ F n h => by
    simpa only [Finset.sum_insert n] using (Cone.one.add (.wave ξ)).add h) .one
  obtain ⟨x, m, max⟩ := IsCompact.exists_isMaxOn c ⟨0, subset_tsupport _ o⟩ (P fun ξ => -(l ξ : Angle)).continuous.continuousOn
  refine ⟨x, m, mem_iInter₂.2 fun ξ k => by_contra fun n => ?_⟩
  have lt : P (fun ξ => -(l ξ : Angle)) x < P (fun _ => 0) 0 := by
    rw [e, e, add_lt_add_iff_right]
    refine Finset.sum_lt_sum (fun ξ _ => by simpa using Real.cos_le_one (-(l ξ : Angle) + ξ x).toReal) ⟨ξ, k, ?_⟩
    simpa [neg_add_eq_sub] using lt_of_lt_of_le (mul_pos (by positivity) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 n)) 2)) (norm_sq_le_cos _)
  have pa := pos (fun ξ => -(l ξ : Angle)) x
  rw [isMaxOn_iff] at max
  generalize P (fun ξ => -(l ξ : Angle)) x = a at *
  let g : C(Q, ℝ) := ⟨fun y => (P (fun _ => 0) y / a - 1) ⊔ 0, by fun_prop⟩
  obtain ⟨k, big⟩ := exists_lt_nsmul (dens_pos (f := g) (x := 0) c (fun y => mul_nonneg (p y) le_sup_right)
    (mul_ne_zero o (lt_sup_of_lt_left (sub_pos.2 ((one_lt_div pa).2 lt))).ne')) (2 * dens φ 1)
  have u : dens φ (a ^ k • (k : ℝ) • g) ≤ dens φ (P (fun _ => 0) ^ k) := dens_mono c c fun y => mul_le_mul_of_nonneg_left (by
    have z := div_pos (pos (fun _ => 0) y) pa
    change a ^ k * (k * (_ ⊔ 0)) ≤ P _ y ^ k
    rw [← le_div_iff₀' (pow_pos pa k), ← div_pow, mul_max_of_nonneg _ _ k.cast_nonneg, mul_zero]
    exact max_le (by linarith [one_add_mul_sub_le_pow (a := P (fun _ => 0) y / a) (by linarith) k]) (pow_pos z k).le) (p y)
  have v : dens φ (P (fun ξ => -(l ξ : Angle)) ^ k) ≤ dens φ (a ^ k • 1) := dens_mono c c fun y => by
    by_cases z : φ y = 0
    · simp [z]
    · simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _ y).le (max y (subset_tsupport _ z)) k) (p y)
  simp only [map_smul, smul_eq_mul, nsmul_eq_mul] at u v big
  linarith [h _ _ (cone.pow k) fun y => pow_nonneg (pos _ y).le k, mul_lt_mul_of_pos_left big (pow_pos pa k)]

namespace Motion

theorem exists_square (m : b ∈ M.D) (e : ∀ x, b (-x) = b x) (p : ∀ x, 0 ≤ b x) : ∃ ψ ∈ M.D, (∀ x, ψ (-x) = ψ x) ∧ (∀ x, 0 ≤ ψ x) ∧
    (∀ ξ, dens ψ (cosCharacter 0 ξ) = dens b (cosCharacter 0 ξ) * dens b (cosCharacter 0 ξ)) ∧ ∀ x, ψ x ≠ 0 ↔ ∃ y, b y ≠ 0 ∧ b (x - y) ≠ 0 := by
  have c := M.compact m
  refine ⟨_, M.conv_mem' (dens b) m, fun x => ?_, fun x => ?_, (even_dens c e).dens_right c _ 0, fun x =>
    ⟨fun n => ?_, fun ⟨y, h⟩ => (dens_pos (f := turn x b) c (fun y => mul_nonneg (p _) (p _)) (mul_ne_zero_iff.2 h)).ne'⟩⟩
  · rw [conv_apply, conv_apply, ← even_dens c e]; congr 1; ext y; simp [← e (x - y), neg_add_eq_sub]
  · rw [conv_apply, dens_apply c]; exact integral_nonneg fun y => mul_nonneg (p _) (p _)
  · rw [conv_apply, dens_apply c] at n; simpa using exists_ne_zero_of_integral_ne_zero n

theorem exists_point {U : Set Q} (u : U ∈ 𝓝 0) : ∃ ε > 0, ∀ l : Dual Q →+ ℝ, (∀ ξ, l ξ ^ 2 ≤ ε * M.q ξ) → ∃ x ∈ U, ∀ ξ : Dual Q, ξ x = l ξ := by
  obtain ⟨U', u, cl, sub⟩ := exists_mem_nhds_isClosed_subset u
  obtain ⟨V, v, sV⟩ := exists_nhds_zero_half u
  obtain ⟨W, w, sW⟩ := exists_nhds_zero_half v
  obtain ⟨b, m, e, p, o, s⟩ := M.exists_even w
  obtain ⟨ψ, m, e, p, tψ, sψ⟩ := M.exists_square m e p
  obtain ⟨φ, k, e, pφ, tφ, sφ⟩ := M.exists_square m e p
  have ψ0 : ψ 0 ≠ 0 := (sψ 0).2 ⟨0, by simp [o]⟩
  have pos (x) (h : x ∈ tsupport ψ) : φ x ≠ 0 := (sφ x).2 ((mem_closure_iff_frequently.1 h).and_eventually
    ((turn x ψ).continuous.continuousAt.eventually_ne (y := 0) (by simpa))).exists
  obtain ⟨A, a⟩ := IsCompact.exists_bound_of_continuousOn (M.compact m) (ψ.continuous.continuousOn.div φ.continuous.continuousOn pos)
  have A0 : 0 ≤ A := (norm_nonneg _).trans (a 0 (subset_tsupport _ ψ0))
  have dom (x) : ψ x ≤ A * φ x := (em (ψ x = 0)).elim (fun z => z ▸ mul_nonneg A0 (pφ x)) fun z =>
    (div_le_iff₀ ((pφ x).lt_of_ne' (pos x (subset_tsupport _ z)))).1 (le_of_abs_le (a x (subset_tsupport _ z)))
  obtain ⟨C, w⟩ := M.within m
  have C0 : 0 ≤ C := (abs_nonneg _).trans (w 0 (by simp))
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt one_pos (C * A)
  refine ⟨ε, pε, fun l le => (exists_point_of_cone (l := l) (M.compact k) pφ (pos 0 (subset_tsupport _ ψ0)) fun f f' h nn => ?_).imp
    fun x h => ⟨sub (closure_minimal (fun x n => ?_) cl h.1), h.2⟩⟩
  · have : 2 * dens φ f ≤ 2 * dens φ f' + ε * C * dens ψ f := by
      clear nn
      induction h with
      | add _ _ a b => simp only [map_add]; linarith
      | smul p _ a => simp only [map_smul, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left a p]
      | wave ξ =>
        have z : 0 ≤ dens ψ (cosCharacter 0 ξ) := tψ ξ ▸ mul_self_nonneg _
        have x := le_of_abs_le (w (cosCharacter 0 ξ) fun x _ => by simpa using Real.abs_cos_le_one (ξ x).toReal)
        have y : 2 ≤ 2 * (l ξ).cos + ε * M.q ξ := by linarith [le ξ, Real.one_sub_sq_div_two_le_cos (x := l ξ)]
        rw [M.laplacian_cosChar_eq_symbol_mul m] at x
        rw [(even_dens (M.compact k) e).apply_cosCharacter (-_), tφ, Real.Angle.cos_neg, Real.Angle.cos_coe]
        linarith [mul_le_mul_of_nonneg_left x (mul_nonneg pε.le z), mul_le_mul_of_nonneg_left y (mul_nonneg z z)]
    have x := dens_mono (f := f) (k := A • f) (M.compact m) (M.compact k) fun x => (mul_le_mul_of_nonneg_right (dom x) (nn x)).trans_eq (by simp; ring)
    have y : 0 ≤ dens φ f := by rw [dens_apply (M.compact k)]; exact integral_nonneg fun x => mul_nonneg (pφ x) (nn x)
    rw [map_smul, smul_eq_mul] at x
    linarith [mul_le_mul_of_nonneg_left x (mul_nonneg pε.le C0), mul_le_mul_of_nonneg_left small.le y]
  · have (x) (n : ψ x ≠ 0) : x ∈ V := by
      obtain ⟨y, a, c⟩ := (sψ x).1 n
      simpa using sW _ (not_imp_comm.1 (s _) a) _ (not_imp_comm.1 (s _) c)
    obtain ⟨y, a, c⟩ := (sφ x).1 n
    simpa using sV _ (this _ a) _ (this _ c)

structure Frame where
  ℓ : ℕ
  Λ : Dual Q →+ Euc (Fin ℓ)
  ι : Euc (Fin ℓ) →ₗ[ℚ] Q
  norm_Λ (ξ) : ‖Λ ξ‖ ^ 2 = M.q ξ
  span (x) : (∀ ξ, inner ℝ (Λ ξ) x = 0) → x = 0
  apply_ι (x) (ξ : Dual Q) : ξ (ι x) = (inner ℝ (Λ ξ) x : ℝ)
  continuous_ι : Continuous ι

theorem frame : Nonempty M.Frame := by
  obtain ⟨ℓ, Λ, e, s⟩ := M.exists_rank
  have near {U : Set Q} (u : U ∈ 𝓝 0) : ∀ᶠ v in 𝓝 0, ∃ x ∈ U, ∀ ξ : Dual Q, ξ x = (inner ℝ (Λ ξ) v : ℝ) := by
    obtain ⟨ε, p, h⟩ := M.exists_point u
    filter_upwards [((continuous_norm (E := Euc (Fin ℓ))).tendsto 0).pow 2 |>.eventually (ge_mem_nhds (a := ε) (by simpa))] with v l
    refine h (.mk' (fun ξ => inner ℝ (Λ ξ) v) (by simp [inner_add_left])) fun ξ => ?_
    rw [← sq_abs, AddMonoidHom.mk'_apply, ← e, mul_comm]; grw [abs_real_inner_le_norm, mul_pow, l]
  have (v : Euc (Fin ℓ)) : ∃ x, ∀ ξ : Dual Q, ξ x = (inner ℝ (Λ ξ) v : ℝ) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    rw [zero_smul] at this
    obtain ⟨k, z, x, -, h⟩ := ((eventually_ne_atTop 0).and (this.eventually (near univ_mem))).exists
    exact ⟨k • x, fun ξ => by rw [map_nsmul, h, ← Real.Angle.coe_nsmul, inner_smul_right, nsmul_eq_mul, mul_inv_cancel_left₀ (by simpa)]⟩
  choose ι h using this
  let f : Euc (Fin ℓ) →+ Q := .mk' ι fun u v => eq_of_duals fun ξ => by simp [h, inner_add_right]
  refine ⟨ℓ, Λ, f.toRatLinearMap, e, s, h, continuous_of_continuousAt_zero f fun U u => ?_⟩
  exact (near (f.map_zero ▸ u)).mono fun v ⟨x, m, k⟩ => (eq_of_duals fun ξ => (k ξ).trans (h v ξ).symm : x = f v) ▸ m

theorem exists_ne : ∃ ξ, M.q ξ ≠ 0 := by
  by_contra! h
  obtain ⟨f, m, p⟩ := M.exists_positive (isCompact_singleton (x := 0))
  obtain rfl : f = 0 := by simpa [h] using m
  exact (p 0 rfl).not_gt one_pos

include M in
theorem integral_smul {k : ℚ} (z : k ≠ 0) (f : Q → ℝ) : (k : ℝ) ^ 2 * ∫ x, f (k • x) = ∫ x, f x := by
  let e : Q ≃ₜ+ Q := .mk' (Homeomorph.smulOfNeZero k z) (smul_add k)
  have h (f : Q → ℝ) : addEquivAddHaarChar e * ∫ x, f (k • x) = ∫ x, f x := by
    rw [← addEquivAddHaarChar_smul_integral_map volume e (f := f)]
    exact congrArg _ (e.toHomeomorph.measurableEmbedding.integral_map f).symm
  obtain ⟨ξ, nz⟩ := M.exists_ne
  obtain ⟨g, m, -, p⟩ := M.exists_even_pos ξ
  let η : Dual Q := ξ.comp ⟨DistribSMul.toAddMonoidHom Q k, continuous_const_smul _⟩
  have a : k.den • η = k.num • ξ := by
    ext x
    refine (map_nsmul (Dual.eval x) _ _).trans (.trans ?_ (map_zsmul (Dual.eval x) _ _).symm)
    change _ • ξ (k • x) = _ • ξ x
    rw [← map_nsmul, ← map_zsmul, ← smul_assoc, nsmul_eq_mul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
  have a : M.q η = k ^ 2 * M.q ξ := by
    have := congrArg M.q a
    rw [M.isQuad.nsmul, M.isQuad.zsmul] at this
    rw [Rat.cast_def]; field_simp; linarith
  have b : M.Δ (scale k g) (cosCharacter 0 η) = _ := M.Δ_scale (cosCharacter 0 ξ) z m
  have c : addEquivAddHaarChar e * dens (scale k g) (cosCharacter 0 η) = dens g (cosCharacter 0 ξ) := by
    rw [dens_apply (M.compact m), dens_apply (M.compact (M.scale_mem z m))]; exact h fun x => g x * cosCharacter 0 ξ x
  rw [M.laplacian_cosChar_eq_symbol_mul m, M.laplacian_cosChar_eq_symbol_mul (M.scale_mem z m), a, ← c] at b
  rw [← h f]; congr 1
  exact mul_right_cancel₀ (mul_ne_zero nz (right_ne_zero_of_mul (c ▸ p.ne'))) (by linarith)

namespace Frame
variable {M} (F : M.Frame)

theorem ℓ_pos : 0 < F.ℓ := Nat.pos_of_ne_zero fun z => M.exists_ne.elim fun ξ h => h <| by
  have : IsEmpty (Fin F.ℓ) := z ▸ inferInstance
  simp [← F.norm_Λ, Subsingleton.elim (F.Λ ξ) 0]

theorem eq_zero {x} (z : F.ι x = 0) : x = 0 := F.span x fun ξ => frequency_unique fun t =>
  Rat.denseRange_cast.induction_on t (isClosed_eq (by fun_prop) (by fun_prop)) fun k => by
    have := F.apply_ι (k • x) ξ
    rw [map_smul, z, ← Rat.cast_smul_eq_qsmul ℝ k x, inner_smul_right] at this
    simpa using this.symm

def π : Euc (Fin F.ℓ) × (Fin n → 𝔸) →ₗ[ℚ] Q := F.ι.coprod M.j
theorem continuous_π : Continuous F.π := (F.continuous_ι.comp continuous_fst).add (M.continuous_j.comp continuous_snd)

theorem isOpenMap : IsOpenMap F.π := by
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.2 fun U u => ?_
  let E := WithLp 2 (Euc (Fin F.ℓ) × Euc (Fin n))
  have c : Continuous fun p : E × (Fin n → 𝔸f) => (p.1.fst, vec p.1.snd p.2) := by fun_prop
  have c := c.tendsto' 0 0 rfl
  obtain ⟨V, v, W, w, s⟩ := mem_nhds_prod_iff.1 (c u)
  obtain ⟨N, z, l⟩ := (divisible_ne_zero.and (eventually_lattice_subset w)).exists
  let P : Dual Q →+ E := .mk' (fun ξ => WithLp.toLp 2 (F.Λ ξ, M.frequencyHom ξ)) fun _ _ => by simp only [map_add]; rfl
  let J : (Fin n → 𝔸f) →+ Q := .mk' (fun y => M.j (vec 0 y)) fun u v => by simp only [← map_add, ← vec_add, add_zero]
  filter_upwards [exists_near (M.level N) P (π := fun v => F.ι v.fst + M.j (vec v.snd 0))
    ((F.continuous_π.tendsto' 0 0 (map_zero _)).comp (c.comp ((Continuous.prodMk_left 0).tendsto 0)))
    (fun ξ v => by rw [map_add, F.apply_ι, M.apply_vec, vec_zero, map_zero, map_zero, add_zero]; rfl)
    (fun R => (M.equi_box_of_ne_zero z (R ^ 2)).mono fun ξ h => ⟨h.1, by grw [← h.2, WithLp.prod_norm_sq_eq_of_L2, size, ← F.norm_Λ]; rfl⟩) v] with x ⟨v, m, h⟩
  obtain ⟨y, k, e⟩ := mem_of_duals (H := (lattice (Fin n) N).map J)
    (isCompact_lattice.image (M.continuous_j.comp (continuous_vec continuous_const continuous_id))).isClosed
    fun ξ k => h ξ (M.mem_level.2 fun y m => k _ ⟨y, m, rfl⟩)
  have : F.ι v.fst + M.j (vec v.snd y) ∈ U := @s (v, y) ⟨m, l y k⟩
  rwa [← eq_sub_iff_add_eq'.1 e, add_assoc, AddMonoidHom.mk'_apply, ← map_add, ← vec_add, add_zero, zero_add]

end Frame
end Motion
end Grand.Ball.Gap
