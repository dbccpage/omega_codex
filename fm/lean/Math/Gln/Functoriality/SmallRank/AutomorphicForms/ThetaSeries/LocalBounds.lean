import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Nonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
section gen
variable {n : ℕ} {A : Type} [NormedCommRing A]
theorem ent_le (a : GL (Fin n) A) (b : Sym n A) (i j) :
    ‖a.val i j‖ ≤ matrixEntrySupNorm (mS a * nS b).val ∧ ‖(a⁻¹).val i j‖ ≤ matrixEntrySupNorm (mS a * nS b).val := by
  refine ⟨?_, ?_⟩
  · have := le_mnorm (mS a * nS b).val (.inl i) (.inl j)
    rw [siegelLevi_mul_siegelUnipotent_val] at this ⊢; exact this
  · have := le_mnorm (mS a * nS b).val (.inr j) (.inr i)
    rw [siegelLevi_mul_siegelUnipotent_val] at this ⊢; exact this
end gen
section fin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  (N : Mp n v χ)
def weilStabilizer (Φ : SchwartzBruhatSpace n v) : Subgroup N.K' where
  carrier := {k | N.ω (N.s k) Φ = Φ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel]
    simp
theorem isOpen_weilStabilizer (Φ : SchwartzBruhatSpace n v) : IsOpen (weilStabilizer N Φ : Set N.K') := N.ω_smooth Φ
theorem weilStabilizer_eq_top (h : OddUnram v χ) {Φ : SchwartzBruhatSpace n v} (hΦ : Φ.1 = integralVectorIndicator n v) : weilStabilizer N Φ = ⊤ :=
  eq_top_iff.2 fun k _ => (N.good h).2.2.2 k Φ hΦ
def Bd (Φ : SchwartzBruhatSpace n v) (B c : ℝ) : Prop := ∀ y, ‖Φ.1 y‖ ≤ B ∧ (Φ.1 y ≠ 0 → ‖y‖ ≤ c)
theorem exists_bound_SB (Φ : SchwartzBruhatSpace n v) : ∃ B, 1 ≤ B ∧ Bd Φ B B := by
  obtain ⟨B, hB⟩ := Φ.2.2.exists_bound_of_continuous Φ.2.1.continuous
  obtain ⟨c, hc⟩ := Φ.2.2.isCompact.isBounded.exists_norm_le
  exact ⟨max 1 (max B c), le_max_left _ _, fun y => ⟨(hB y).trans (by simp), fun h =>
    (hc y (subset_tsupport _ h)).trans (by simp)⟩⟩
theorem Bd.weil_bound_of_proj_eq {Φ : SchwartzBruhatSpace n v} {B c} {x y : N.G} (e : N.pr x = N.pr y) (h : Bd (N.ω y Φ) B c) :
    Bd (N.ω x Φ) B c := by
  rcases N.eq_or_eq_central_mul_of_proj_eq e with rfl | rfl
  · exact h
  · rw [map_mul, Module.End.mul_apply, N.weilRep_central_eq_neg]; intro z; simpa using h z
def IsWeilLocalBound (Φ : SchwartzBruhatSpace n v) (B : ℝ) : Prop := 1 ≤ B ∧ ∀ x, N.pr x ∈ Kv n v → Bd (N.ω x Φ) B B
theorem exists_isWeilLocalBound (Φ : SchwartzBruhatSpace n v) : ∃ B, IsWeilLocalBound N Φ B := by
  have hJ : IsOpen ((weilStabilizer N Φ).map N.K'.subtype : Set (Sp n (Fv F v))) :=
    N.K'_open.isOpenMap_subtype_val _ (isOpen_weilStabilizer N Φ)
  obtain ⟨T, -, hT⟩ := cover_cosets hJ isCompact_integralSp
  choose B h1 hB using fun t => exists_bound_SB (N.ω (N.lift t) Φ)
  have h0 : ∀ t, 0 ≤ B t := fun t => zero_le_one.trans (h1 t)
  refine ⟨1 + ∑ t ∈ T, B t, le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => h0 t), fun x hx => ?_⟩
  obtain ⟨t, ht, j, hj, e⟩ := hT _ hx
  have hl : B t ≤ 1 + ∑ t ∈ T, B t := by linarith [Finset.single_le_sum (fun t _ => h0 t) ht]
  refine Bd.weil_bound_of_proj_eq N (y := N.lift t * N.s j) (by
    rw [map_mul, N.proj_lift₂, N.projSection, show j.1 = _ from e, mul_inv_cancel_left]) ?_
  rw [map_mul, Module.End.mul_apply, show N.ω (N.s j) Φ = Φ from hj]
  exact fun y => ⟨(hB t y).1.trans hl, fun h => ((hB t y).2 h).trans hl⟩
theorem isWeilLocalBound_one_of_unramified (h : OddUnram v χ) {Φ : SchwartzBruhatSpace n v} (hΦ : Φ.1 = integralVectorIndicator n v) : IsWeilLocalBound N Φ 1 := by
  refine ⟨le_rfl, fun x hx => ?_⟩
  have hx' : N.pr x ∈ N.K' := by rw [(N.good h).1]; exact hx
  refine Bd.weil_bound_of_proj_eq N (y := N.s ⟨_, hx'⟩) (N.projSection ⟨_, hx'⟩).symm ?_
  rw [(N.good h).2.2.2 _ Φ hΦ]
  intro y; rw [hΦ, integralVectorIndicator]; split_ifs with h <;> simp [h]
theorem mnorm_le_mnorm_mul_of_mem_Kv {g k : Sp n (Fv F v)} (hk : k ∈ Kv n v) : matrixEntrySupNorm g.val ≤ matrixEntrySupNorm (g * k).val := by
  have : g.val = (g * k).val * (k⁻¹).val := by rw [← Submonoid.coe_mul]; simp
  rw [this]
  exact (mnorm_mul_le_nonarchimedean _ _).trans (mul_le_of_le_one_right (mnorm_nonneg' _) (integralMatrix_iff_mnorm_le_one.1 (mem_integralSp_iff.1 (inv_mem hk))))
theorem loc_bd {Φ : SchwartzBruhatSpace n v} {B} (h : IsWeilLocalBound N Φ B) (x : N.G) (y) :
    ‖(N.ω x Φ).1 y‖ ≤ B * LocalIwasawaHeight (N.pr x) ^ (1 / 2 : ℝ) ∧ ((N.ω x Φ).1 y ≠ 0 → ‖y‖ ≤ B * matrixEntrySupNorm (N.pr x).val) := by
  obtain ⟨a, b, k, hk, e⟩ := iwasawa_Siegel (N.pr x)
  obtain ⟨x', rfl⟩ : ∃ x', x = N.mt a * (N.nt b * x') := ⟨(N.mt a * N.nt b)⁻¹ * x, by group⟩
  have hx' : N.pr x' = k := by
    rw [map_mul, map_mul, N.proj_auxMap_eq, N.proj_unipotentLift, ← mul_assoc] at e; exact mul_left_cancel e
  obtain ⟨h1, h2⟩ := h.2 x' (hx' ▸ hk) (y ᵥ* a.val)
  rw [e, localHeight_iwasawa_eq_norm_det a b hk, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, N.ω_m, N.ω_n]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, norm_inv, N.γψ_norm _ a.det_ne_zero, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_one, one_mul, one_mul, mul_comm]
    gcongr
  · have h3 := h2 (right_ne_zero_of_mul (right_ne_zero_of_mul h0))
    have hB : 0 ≤ B := zero_le_one.trans h.1
    have h4 : 0 ≤ B * matrixEntrySupNorm (mS a * nS b * k).val := mul_nonneg hB (mnorm_nonneg' _)
    have : y = (y ᵥ* a.val) ᵥ* (a⁻¹).val := by simp
    rw [this]
    refine (pi_norm_le_iff_of_nonneg h4).2 fun i => norm_sum_le_of_le_local _ _ h4 fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans h3) ((ent_le a b j i).2.trans (mnorm_le_mnorm_mul_of_mem_Kv hk)) (norm_nonneg _) hB
theorem localHeight_le_mnorm_pow (g : Sp n (Fv F v)) : LocalIwasawaHeight g ≤ matrixEntrySupNorm g.val ^ n := by
  obtain ⟨a, b, k, hk, rfl⟩ := iwasawa_Siegel g
  rw [localHeight_iwasawa_eq_norm_det a b hk, det_apply']
  refine norm_sum_le_of_le_local _ _ (pow_nonneg (mnorm_nonneg' _) _) fun σ _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i _ => (ent_le a b _ _).1.trans (mnorm_le_mnorm_mul_of_mem_Kv hk)).trans_eq (by simp)
end fin
section re
variable {n : ℕ} {α : ℝ} (N : MpR n α)
theorem ev_cont (y : Fin n → ℝ) : Continuous fun Φ : SchwartzMap (Fin n → ℝ) ℂ => Φ y :=
  ((BoundedContinuousFunction.evalCLM ℂ y).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ _ ℂ)).continuous
theorem exists_real_weil_bound_on_maximalCompact (Φ : SchwartzMap (Fin n → ℝ) ℂ) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, N.pr x ∈ Kre n → ∀ y,
    (1 + ‖y‖) ^ k * ‖N.ω x Φ y‖ ≤ B := by
  let p : Seminorm ℂ (SchwartzMap (Fin n → ℝ) ℂ) :=
    (Finset.Iic (k, 0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2
  have hp : Continuous p := Seminorm.continuous_finsetSup fun m _ =>
    (schwartz_withSeminorms ℂ (Fin n → ℝ) ℂ).continuous_seminorm m
  have hq : Continuous fun x => p (N.ω x Φ) := hp.comp (N.ω_cont.comp (Continuous.prodMk_left Φ))
  obtain ⟨m, hm⟩ := Kre_compact.elim_directed_cover (fun m : ℕ => N.pr '' {x | p (N.ω x Φ) < m})
    (fun m => N.cov.isOpenMap _ (isOpen_lt hq continuous_const)) (fun g _ => by
      obtain ⟨x, rfl⟩ := N.surj g
      obtain ⟨m, hm⟩ := exists_nat_gt (p (N.ω x Φ))
      exact Set.mem_iUnion.2 ⟨m, x, hm, rfl⟩)
    (Monotone.directed_le fun a b h => Set.image_mono fun x hx =>
      lt_of_lt_of_le (b := (a : ℝ)) hx (Nat.cast_le.2 h))
  refine ⟨2 ^ k * m, by positivity, fun x hx y => ?_⟩
  obtain ⟨x', h1, h2⟩ := hm hx
  have h3 : p (N.ω x Φ) < m := by
    rcases realMetaplectic_eq_or_eq_center_mul N h2.symm with rfl | rfl
    · exact h1
    · rw [map_mul, Module.End.mul_apply, N.weilRep_central_eq_neg, map_neg_eq_map]; exact h1
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl (N.ω x Φ) y
  rw [norm_iteratedFDeriv_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left h3.le (by positivity))
theorem exists_mnorm_le_mul_of_mem_Kre (n : ℕ) : ∃ c, 0 ≤ c ∧ ∀ g : Sp n ℝ, ∀ k ∈ Kre n, matrixEntrySupNorm g.val ≤ c * matrixEntrySupNorm (g * k).val := by
  obtain ⟨c, h0, hc⟩ := HeightCountXiIntegral.K_bdd n
  refine ⟨Fintype.card (Fin n ⊕ Fin n) * c, by positivity, fun g k hk => ?_⟩
  have : g.val = (g * k).val * (k⁻¹).val := by rw [← Submonoid.coe_mul]; simp
  conv_lhs => rw [this]
  refine (mnorm_mul_le _ _).trans ?_
  rw [mul_assoc, mul_comm c]
  have := mnorm_nonneg' (g * k).val
  gcongr; exact hc _ (inv_mem hk)
theorem one_le_mul_mnorm_realSp [NeZero n] (g : Sp n ℝ) : 1 ≤ 2 * n * matrixEntrySupNorm g.val := by
  have := inv_card_le_glHeight (symplecticToGL g)
  have h : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [glHeight_symplecticToGL, inv_le_iff_one_le_mul₀' (by simp; exact NeZero.pos n)] at this
  simpa [two_mul] using this
theorem exists_real_weil_bound_iwasawaHeight [NeZero n] (Φ : SchwartzMap (Fin n → ℝ) ℂ) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y,
    (1 + ‖y‖) ^ k * ‖N.ω x Φ y‖ ≤ B * RealIwasawaHeight (N.pr x) ^ (1 / 2 : ℝ) * matrixEntrySupNorm (N.pr x).val ^ k := by
  obtain ⟨B, h0, hB⟩ := exists_real_weil_bound_on_maximalCompact N Φ k
  obtain ⟨c, hc0, hc⟩ := exists_mnorm_le_mul_of_mem_Kre n
  refine ⟨B * (2 * n + n * c) ^ k, by positivity, fun x y => ?_⟩
  obtain ⟨a, b, κ, hk, e⟩ := real_iwasawa_decomposition (N.pr x)
  obtain ⟨x', rfl⟩ : ∃ x', x = N.mt a * (N.nt b * x') := ⟨(N.mt a * N.nt b)⁻¹ * x, by group⟩
  have hx' : N.pr x' = κ := by
    rw [map_mul, map_mul, N.proj_auxMap_eq, N.proj_unipotentLift, ← mul_assoc] at e; exact mul_left_cancel e
  have h1 := hB x' (hx' ▸ hk) (y ᵥ* a.val)
  rw [e, realHeight_iwasawa_eq_abs_det a b hk, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, N.ω_m, N.ω_n,
    norm_mul, norm_mul, norm_mul, norm_inv, N.γψ_norm _ a.det_ne_zero, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inv_one, one_mul, mul_right_comm _ Complex.I, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set m := matrixEntrySupNorm (mS a * nS b * κ).val
  have hm : 0 ≤ m := mnorm_nonneg' _
  have h2 : ‖y‖ ≤ n * (‖y ᵥ* a.val‖ * (c * m)) := by
    have : y = (y ᵥ* a.val) ᵥ* (a⁻¹).val := by simp
    conv_lhs => rw [this]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (norm_sum_le Finset.univ fun j => (y ᵥ* a.val) j * (a⁻¹).val j i).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (by simp; exact .inl rfl)
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm _ j) ((ent_le a b j i).2.trans (hc _ _ hk)) (norm_nonneg _) (norm_nonneg _)
  have h3 : 1 + ‖y‖ ≤ (1 + ‖y ᵥ* a.val‖) * ((2 * n + n * c) * m) := by
    have := one_le_mul_mnorm_realSp (mS a * nS b * κ)
    have h5 : 0 ≤ ‖y ᵥ* a.val‖ * (2 * n * m) := by positivity
    have h6 : 0 ≤ n * c * m := by positivity
    nlinarith
  calc _ ≤ ((1 + ‖y ᵥ* a.val‖) * ((2 * n + n * c) * m)) ^ k * (|a.val.det| ^ (1 / 2 : ℝ) *
        ‖N.ω x' Φ (y ᵥ* a.val)‖) := by gcongr
    _ = ((1 + ‖y ᵥ* a.val‖) ^ k * ‖N.ω x' Φ (y ᵥ* a.val)‖) * (2 * n + n * c) ^ k *
        |a.val.det| ^ (1 / 2 : ℝ) * m ^ k := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr
theorem exists_realHeight_le_mnorm_pow (n : ℕ) : ∃ c, 0 ≤ c ∧ ∀ g : Sp n ℝ, RealIwasawaHeight g ≤ c * matrixEntrySupNorm g.val ^ n := by
  obtain ⟨c, hc0, hc⟩ := exists_mnorm_le_mul_of_mem_Kre n
  refine ⟨n.factorial * c ^ n, by positivity, fun g => ?_⟩
  obtain ⟨a, b, k, hk, rfl⟩ := real_iwasawa_decomposition g
  rw [realHeight_iwasawa_eq_abs_det a b hk]
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := a.val) fun i j => (ent_le a b i j).1.trans (hc _ _ hk)
  simpa [mul_pow, mul_assoc] using this
theorem realHeight_pos (g : Sp n ℝ) : 0 < RealIwasawaHeight g := by
  obtain ⟨a, b, k, hk, rfl⟩ := real_iwasawa_decomposition g
  rw [realHeight_iwasawa_eq_abs_det a b hk]; exact abs_pos.2 a.det_ne_zero
end re
end SymplecticTransfer.AdelicThetaCover
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem nat_le (v : Pl F) (d : ℕ) : ‖(d : Fv F v)‖ ≤ 1 := by
  simpa using norm_toCompletion_integer_le_one (v := v) (d : 𝓞 F)
theorem exists_D (v : Pl F) {T : ℝ} (hT : 1 ≤ T) : ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ T ∧
    ∀ x : Fv F v, ‖x‖ ≤ T → ‖(D : Fv F v) * x‖ ≤ 1 := by
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near hT (one_lt_residueCard₇ v)
  have hq : ‖((Ideal.absNorm v.asIdeal : ℕ) : Fv F v)‖ ≤ (qv v)⁻¹ := by
    rw [← norm_lt_one_iff]
    simpa using (norm_toCompletion_lt_one_iff₂ (v := v) (Ideal.absNorm v.asIdeal : 𝓞 F)).2 (Ideal.absNorm_mem _)
  have h0 := residueCard_pos₃ v
  refine ⟨Ideal.absNorm v.asIdeal ^ m, pow_pos (Nat.cast_pos.1 h0) _, by push_cast; exact h1, fun x hx => ?_⟩
  have : ‖x‖ ≤ qv v ^ m := by
    have := (norm_lt_zpow_iff x m).1 (hx.trans_lt (by exact_mod_cast h2))
    exact_mod_cast this
  rw [norm_mul, Nat.cast_pow, norm_pow]
  calc _ ≤ (qv v)⁻¹ ^ m * qv v ^ m := by gcongr
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
theorem dvd_le {v : Pl F} {d D : ℕ} (h : d ∣ D) {x : F} (hx : ‖(d : Fv F v) * toV v x‖ ≤ 1) :
    ‖toV v (D * x)‖ ≤ 1 := by
  obtain ⟨e, rfl⟩ := h
  rw [map_mul, map_natCast, Nat.cast_mul, mul_comm (d : Fv F v), mul_assoc, norm_mul]
  exact mul_le_one₀ (nat_le v e) (norm_nonneg _) hx
theorem exists_bounded_common_denominator {T0 : S0 → ℝ} {T : Pf F S0 → ℝ} (h0 : ∀ v, 1 ≤ T0 v) (h1 : ∀ v, 1 ≤ T v)
    (h : ∀ᶠ v in cofinite, T v = 1) : ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ (∏ v, T0 v) * ∏ᶠ v, T v ∧ ∀ x : F,
    (∀ v : S0, ‖toV v.1 x‖ ≤ T0 v) → (∀ v : Pf F S0, ‖toV v.1 x‖ ≤ T v) → ∀ v, ‖toV v (D * x)‖ ≤ 1 := by
  choose D0 a0 b0 c0 using fun v : S0 => exists_D v.1 (h0 v)
  choose D1 a1 b1 c1 using fun v : Pf F S0 => exists_D v.1 (h1 v)
  obtain ⟨S, hS⟩ := ae_T h
  refine ⟨(∏ v, D0 v) * ∏ v ∈ S, D1 v, mul_pos (Finset.prod_pos fun v _ => a0 v) (Finset.prod_pos fun v _ => a1 v),
    ?_, fun x x0 x1 v => ?_⟩
  · rw [fp_eqR S hS]; push_cast
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => b0 v)
      (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => b1 v) (by positivity)
      (Finset.prod_nonneg fun v _ => zero_le_one.trans (h0 v))
  · by_cases hv : v ∈ S0
    · have := c0 ⟨v, hv⟩ _ (x0 ⟨v, hv⟩)
      exact dvd_le (d := D0 ⟨v, hv⟩) ((Finset.dvd_prod_of_mem D0 (Finset.mem_univ ⟨v, hv⟩)).mul_right _) this
    · by_cases hv' : (⟨v, hv⟩ : Pf F S0) ∈ S
      · have := c1 ⟨v, hv⟩ _ (x1 ⟨v, hv⟩)
        exact dvd_le (d := D1 ⟨v, hv⟩) ((Finset.dvd_prod_of_mem D1 hv').mul_left _) this
      · have := x1 ⟨v, hv⟩
        rw [hS _ hv'] at this
        exact dvd_le (d := 1) (one_dvd _) (by rw [Nat.cast_one, one_mul]; exact this)
def IntD (D : ℕ) : Set (Fin n → F) := {r | ∀ i v, ‖toV v (D * r i)‖ ≤ 1}
def ScaledRealEmbedding (D : ℕ) (r : Fin n → F) : InfinitePlace F × Fin n → ℝ := fun p => re p.1 (D * r p.2)
def uD (k D : ℕ) : (Fin n → F) → ℝ := (IntD D).indicator fun r => ((1 + ‖ScaledRealEmbedding D r‖) ^ k)⁻¹
theorem zero_le_uD (k D : ℕ) (r : Fin n → F) : 0 ≤ uD k D r := Set.indicator_nonneg (fun _ _ => by positivity) _
variable (F n) in
theorem exists_summable_uD : ∃ (k : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ D, 0 < D → Summable (uD (F := F) (n := n) k D) ∧
    ∑' r, uD (F := F) (n := n) k D r ≤ c := by
  obtain ⟨c, h0, hc⟩ := CellEstimates.tsum_sep_le (InfinitePlace F × Fin n)
    (t := (Fintype.card (InfinitePlace F × Fin n) + 1 : ℕ)) (Nat.cast_lt.2 (Nat.lt_succ_self _))
  refine ⟨Fintype.card (InfinitePlace F × Fin n) + 1, c, h0, fun D hD => ?_⟩
  have := hc (IntD (F := F) (n := n) D) (fun r => ScaledRealEmbedding D r.1) fun a b hab => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 hab)
    obtain ⟨w, hw⟩ := exists_real_place_one_le_abs_of_integral (x := D * a.1 i - D * b.1 i)
      (sub_ne_zero.2 fun e => hi (mul_left_cancel₀ (Nat.cast_ne_zero.2 hD.ne') e)) fun v => by
        rw [map_sub]; exact norm_sub_le_of_le_local (a.2 i v) (b.2 i v)
    exact ⟨(w, i), by rwa [map_sub] at hw⟩
  have e : ∀ (x : InfinitePlace F × Fin n → ℝ) (k : ℕ), (1 + ‖x‖) ^ (-(k : ℝ)) = ((1 + ‖x‖) ^ k)⁻¹ :=
    fun x k => by rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp only [e] at this
  rw [uD, ← summable_subtype_iff_indicator, ← tsum_subtype]
  exact this
theorem one_add_norm_XD_le {D : ℕ} (hD : 0 < D) (r : Fin n → F) :
    1 + ‖ScaledRealEmbedding D r‖ ≤ D * ∏ w, (1 + ‖fun i => re w (r i)‖) := by
  have h1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 hD
  have h2 : ∀ w, 1 ≤ 1 + ‖fun i => re w (r i)‖ := fun w => le_add_of_nonneg_right (norm_nonneg _)
  have h3 : 1 ≤ ∏ w, (1 + ‖fun i => re w (r i)‖) := Finset.one_le_prod₀ fun w _ => h2 w
  rw [← le_sub_iff_add_le']
  refine (pi_norm_le_iff_of_nonneg (by nlinarith)).2 fun p => ?_
  have h4 : 1 + ‖fun i => re p.1 (r i)‖ ≤ ∏ w, (1 + ‖fun i => re w (r i)‖) := by
    classical
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
    exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun w _ => h2 w)
  have h5 := norm_le_pi_norm (fun i => re p.1 (r i)) p.2
  rw [ScaledRealEmbedding, map_mul, map_natCast, norm_mul, Real.norm_natCast]
  nlinarith
variable (ΦR : C.S) {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
theorem fp_rpow' {ι : Type} {f : ι → ℝ} (h : ∀ᶠ i in cofinite, f i = 1) (h0 : ∀ i, 0 ≤ f i) (r : ℝ) :
    ∏ᶠ i, f i ^ r = (∏ᶠ i, f i) ^ r := by
  obtain ⟨T, hT⟩ := ae_T h
  rw [fp_eqR T fun v hv => by simp [hT v hv], Real.finsetProd_rpow _ _ fun i _ => h0 i, ← fp_eqR T hT]
def hR (g : GA F S0 n) : ℝ := ∏ w, matrixEntrySupNorm (g.1.1 w).val
def hF (g : GA F S0 n) : ℝ := (∏ v, matrixEntrySupNorm (g.1.2 v).val) * ∏ᶠ v, matrixEntrySupNorm (spMap (finiteAdeleEval v) g.2).val
theorem ht_eq (g : GA F S0 n) : htA g = hR g * hF g := mul_assoc _ _ _
variable [NeZero n]
theorem one_le_norm_symplectic {v : Pl F} (g : Sp n (Fv F v)) : 1 ≤ matrixEntrySupNorm g.val := by
  rw [← glHeight_symplecticToGL]; exact one_le_localHeightGL _
theorem eventually_norm_symplectic_eq_one (g : FiniteAdelicSymplecticGroup F S0 n) : ∀ᶠ v in cofinite, matrixEntrySupNorm (spMap (finiteAdeleEval v) g).val = 1 :=
  (eventually_spMap_evf_mem_Kv g).mono fun _ h => le_antisymm (integralMatrix_iff_mnorm_le_one.1 (mem_integralSp_iff.1 h)) (one_le_norm_symplectic _)
theorem glob_bd (hΦ : IsPureSchwartzTensor Φ) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ (∀ x r,
    (∏ w, (1 + ‖fun i => re w (r i)‖)) ^ k * ‖ωH C M ΦR Φ x r‖ ≤
      B * AdelicIwasawaHeight (prH C M x) ^ (1 / 2 : ℝ) * hR (prH C M x) ^ k) ∧
    ∀ g : GA F S0 n, ∃ D : ℕ, 0 < D ∧ D ≤ B * hF g ∧ ∀ x r, (prH C M x).1.2 = g.1.2 → (prH C M x).2 = g.2 →
      ωH C M ΦR Φ x r ≠ 0 → r ∈ IntD D := by
  choose BR r0 r1 using fun w => exists_real_weil_bound_iwasawaHeight (C.re w) (ΦR.1 w) k
  choose BS hS using fun v => exists_isWeilLocalBound (C.fin v) (ΦR.2 v)
  have : ∀ v, ∃ B, IsWeilLocalBound (M v) (Φ v) B ∧ (OddUnram v.1 (ψ.loc v) ∧ (Φ v).1 = integralVectorIndicator n v.1 → B = 1) := fun v => by
    by_cases h : OddUnram v.1 (ψ.loc v) ∧ (Φ v).1 = integralVectorIndicator n v.1
    · exact ⟨1, isWeilLocalBound_one_of_unramified _ h.1 h.2, fun _ => rfl⟩
    · exact (exists_isWeilLocalBound (M v) (Φ v)).imp fun B hB => ⟨hB, fun h' => absurd h' h⟩
  choose Bf hf hf1 using this
  have hae : ∀ᶠ v in cofinite, Bf v = 1 := ((ae_good ψ).and hΦ).mono hf1
  have p1 : 0 ≤ ∏ w, BR w := Finset.prod_nonneg fun w _ => r0 w
  have p2 : 0 ≤ ∏ w, BS w := Finset.prod_nonneg fun w _ => zero_le_one.trans (hS w).1
  have p3 : 0 ≤ ∏ᶠ w, Bf w := finprod_nonneg fun w => zero_le_one.trans (hf w).1
  refine ⟨(1 + ∏ w, BR w) * ((∏ w, BS w) * ∏ᶠ w, Bf w), by positivity, fun x r => ?_, fun g => ?_⟩
  · have hH := (eventually_localHeight_eq_one (prH C M x).2).mono fun v h =>
      show LocalIwasawaHeight (spMap (finiteAdeleEval v) (prH C M x).2) ^ (1 / 2 : ℝ) = 1 by rw [h, Real.one_rpow]
    have q1 : ∏ w, ((1 + ‖fun i => re w (r i)‖) ^ k * ‖(C.re w).ω (x.1.1 w) (ΦR.1 w) fun i => re w (r i)‖) ≤ _ :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => r1 w (x.1.1 w) _
    have q2 : ∏ w, ‖((C.fin w).ω (x.1.2 w) (ΦR.2 w)).1 fun i => toV w.1 (r i)‖ ≤ _ :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => (loc_bd _ (hS w) (x.1.2 w) _).1
    have q3 := fp_le (ω_ae hΦ x fun i => toFiniteAdelesAway F S0 (r i)) ((hae.and hH).mono fun v h => by rw [h.1, h.2, one_mul])
      fun v => proj_finite_component_eq x v ▸ (loc_bd _ (hf v) (x.2.1.2 v) _).1
    rw [finprod_mul_distrib hae hH, fp_rpow' (eventually_localHeight_eq_one _) fun _ => (localHeight_pos₂ _).le] at q3
    simp only [Finset.prod_mul_distrib, Finset.prod_pow, proj_real_component_eq, pr_fin_eq_prH_component] at q1 q2
    rw [Real.finsetProd_rpow _ _ fun _ _ => (realHeight_pos _).le] at q1
    rw [Real.finsetProd_rpow _ _ fun _ _ => (localHeight_pos₂ _).le] at q2
    have s1 : 0 ≤ ∏ w, RealIwasawaHeight ((prH C M x).1.1 w) := Finset.prod_nonneg fun _ _ => (realHeight_pos _).le
    have s2 : 0 ≤ ∏ w, LocalIwasawaHeight ((prH C M x).1.2 w) := Finset.prod_nonneg fun _ _ => (localHeight_pos₂ _).le
    have s3 : 0 ≤ ∏ᶠ w, LocalIwasawaHeight (spMap (finiteAdeleEval w) (prH C M x).2) := finprod_nonneg fun _ => (localHeight_pos₂ _).le
    have s4 : 0 ≤ hR (prH C M x) := Finset.prod_nonneg fun _ _ => mnorm_nonneg' _
    rw [adelicHeight_eq_prod_local, Real.mul_rpow (by positivity) s3, Real.mul_rpow s1 s2, ωH, ωR, norm_mul, norm_mul, norm_prod,
      norm_prod, ← mul_assoc, ← mul_assoc]
    refine (mul_le_mul (mul_le_mul q1 q2 (by positivity) (by rw [← hR]; positivity)) q3 (norm_nonneg _)
      (by rw [← hR]; positivity)).trans ?_
    rw [← hR]
    calc _ = (∏ w, BR w) * ((∏ w, BS w) * ∏ᶠ w, Bf w) * ((∏ w, RealIwasawaHeight ((prH C M x).1.1 w)) ^ (1 / 2 : ℝ) *
      (∏ w, LocalIwasawaHeight ((prH C M x).1.2 w)) ^ (1 / 2 : ℝ) * (∏ᶠ w, LocalIwasawaHeight (spMap (finiteAdeleEval w) (prH C M x).2)) ^ (1 / 2 : ℝ)) *
        hR (prH C M x) ^ k := by ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨D, d0, d1, d2⟩ := exists_bounded_common_denominator (T0 := fun v => BS v * matrixEntrySupNorm (g.1.2 v).val)
      (T := fun v => Bf v * matrixEntrySupNorm (spMap (finiteAdeleEval v) g.2).val)
      (fun v => one_le_mul_of_one_le_of_one_le (hS v).1 (one_le_norm_symplectic _))
      (fun v => one_le_mul_of_one_le_of_one_le (hf v).1 (one_le_norm_symplectic _))
      ((hae.and (eventually_norm_symplectic_eq_one g.2)).mono fun v h => by rw [h.1, h.2, one_mul])
    refine ⟨D, d0, d1.trans ?_, fun x r e1 e2 h i => d2 _ (fun v => ?_) fun v => ?_⟩
    · rw [finprod_mul_distrib hae (eventually_norm_symplectic_eq_one g.2), Finset.prod_mul_distrib, mul_mul_mul_comm, ← hF, mul_assoc (1 + _)]
      refine le_mul_of_one_le_left (mul_nonneg (by positivity) (mul_nonneg
        (Finset.prod_nonneg fun _ _ => mnorm_nonneg' _) (finprod_nonneg fun _ => mnorm_nonneg' _)))
        (le_add_of_nonneg_right p1)
    · rw [← e1]
      exact (norm_le_pi_norm (fun i => toV v.1 (r i)) i).trans ((loc_bd _ (hS v) (x.1.2 v) _).2
        (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h)) v (Finset.mem_univ _)))
    · rw [← e2, ← proj_finite_component_eq]
      exact (norm_le_pi_norm (fun i => toV v.1 (r i)) i).trans ((loc_bd _ (hf v) (x.2.1.2 v) _).2
        fun h0 => right_ne_zero_of_mul h (finprod_eq_zero _ v h0 (ω_ae hΦ x fun i => toFiniteAdelesAway F S0 (r i))))
theorem term_bd (hΦ : IsPureSchwartzTensor Φ) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ g : GA F S0 n, ∃ D : ℕ, 0 < D ∧ D ≤ B * hF g ∧
    ∀ x r, (prH C M x).1.2 = g.1.2 → (prH C M x).2 = g.2 → ‖ωH C M ΦR Φ x r‖ ≤
      B * AdelicIwasawaHeight (prH C M x) ^ (1 / 2 : ℝ) * hR (prH C M x) ^ k * D ^ k * uD k D r := by
  obtain ⟨B, h0, h1, h2⟩ := glob_bd (M := M) ΦR hΦ k
  refine ⟨B, h0, fun g => (h2 g).imp fun D ⟨d0, d1, d2⟩ => ⟨d0, d1, fun x r e1 e2 => ?_⟩⟩
  have s4 : 0 ≤ hR (prH C M x) := Finset.prod_nonneg fun _ _ => mnorm_nonneg' _
  have s5 := (adelicHeight_pos (prH C M x)).le
  by_cases h : ωH C M ΦR Φ x r = 0
  · have := zero_le_uD k D r
    rw [h, norm_zero]; positivity
  · rw [uD, Set.indicator_of_mem (d2 x r e1 e2 h), ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    calc _ ≤ (D * ∏ w, (1 + ‖fun i => re w (r i)‖)) ^ k * ‖ωH C M ΦR Φ x r‖ := by
          gcongr; exact one_add_norm_XD_le d0 r
      _ ≤ _ := by rw [mul_pow, mul_assoc, mul_comm]; exact mul_le_mul_of_nonneg_right (h1 x r) (by positivity)
end SymplecticTransfer.AdelicThetaCover
end
end
