import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Family
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Relations
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Sections
open Matrix Filter Transfer
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n]

theorem norm_pairing_add_splitForm_le {k : ℕ} {w m : n ⊕ n → ℚ_[p]} (hw : ‖w‖ ≤ p ^ k)
    (hm : ‖m‖ ≤ (p ^ (k + 2) : ℝ)⁻¹) : ‖(pairing w m + splitForm m) / 2‖ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.one_le
  have h2 : (p ^ 2 : ℝ)⁻¹ ≤ ‖(2 : ℚ_[p])‖ := by
    by_contra! h
    have := Int.le_of_dvd two_pos ((Padic.norm_int_le_pow_iff_dvd (p := p) 2 2).1 (by simpa using h.le))
    nlinarith [hp.out.two_le]
  have hmul {y : n ⊕ n → ℚ_[p]} (hy : ‖y‖ ≤ p ^ k) (i j) : ‖y i * m j‖ ≤ ‖(2 : ℚ_[p])‖ :=
    (norm_mul_le_of_le ((norm_le_pi_norm y i).trans hy) ((norm_le_pi_norm m j).trans hm)).trans
      (le_of_eq_of_le (by field_simp; ring) h2)
  have hm' : ‖m‖ ≤ p ^ k := (hm.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans (one_le_pow₀ h1)
  rw [norm_div, pairing, splitForm, ← Finset.sum_add_distrib]
  refine div_le_one_of_le₀ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun i _ => (Padic.nonarchimedean _ _).trans (max_le ?_ (hmul hm' _ _))) (norm_nonneg _)
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le (hmul hw _ _) ((norm_neg _).trans_le (hmul hw _ _)))

theorem norm_act_sub_self_le [DecidableEq n] {u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} {l : ℕ}
    (hu : ∀ i j, (p : ℤ_[p]) ^ l ∣ (u - 1) i j) (w : n ⊕ n → ℚ_[p]) :
    ‖act u w - w‖ ≤ (p ^ l : ℝ)⁻¹ * ‖w‖ := by
  have : act u w - w = act (u - 1) w := by
    change PadicInt.Coe.ringHom.mapMatrix u *ᵥ w - w = PadicInt.Coe.ringHom.mapMatrix (u - 1) *ᵥ w
    rw [map_sub, map_one, sub_mulVec, one_mulVec]
  rw [this, pi_norm_le_iff_of_nonneg (by positivity)]
  refine fun i => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    norm_mul_le_of_le ?_ (norm_le_pi_norm w j)
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ l).2 (Ideal.mem_span_singleton.2 (hu i j))
  rwa [_root_.zpow_neg, zpow_natCast] at this

theorem exists_complex_lift {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hinj : Function.Injective f) (hf : f.IsIntegral) (x : R →+* ℂ) : ∃ x' : S →+* ℂ, x'.comp f = x := by
  algebraize [f]
  have := RingHom.ker_isPrime x
  obtain ⟨Q, -, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker x) (⊥ : Ideal S)
    ((Ideal.comap_bot_of_injective f hinj).trans_le bot_le)
  have : Q.LiesOver (RingHom.ker x) := ⟨hQx.symm⟩
  let _ : Algebra (R ⧸ RingHom.ker x) ℂ := x.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ RingHom.ker x) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 x.kerLift_injective
  have : Module.IsTorsionFree (R ⧸ RingHom.ker x) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Ideal.quotientMap_injective' hQx.le)
  have : Algebra.IsAlgebraic (R ⧸ RingHom.ker x) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : S ⧸ Q →ₐ[R ⧸ RingHom.ker x] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => g.commutes (Ideal.Quotient.mk _ r)⟩

theorem inv_apply_natCast_le {v : AbsoluteValue Qbar ℝ} (hv : IsNonarchimedean v) (hvp : v p = (p : ℝ)⁻¹)
    {m : ℕ} (hm : 0 < m) : (v m)⁻¹ ≤ m := by
  obtain ⟨k, l, hl, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.out.ne_one
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 (hp.out.coprime_iff_not_dvd.2 hl)
  have hle (a : ℤ) (x : Qbar) : v (a * x) ≤ v x :=
    (map_mul ..).trans_le (mul_le_of_le_one_left (v.nonneg _)
      (hv.apply_intCast_le_one (by simp) v.map_one v.map_neg))
  have h := (hv (a * p) (b * l)).trans (max_le_max (hle _ _) (hle _ _))
  rw [show (a * p + b * l : Qbar) = 1 by exact_mod_cast hab, map_one, hvp, le_max_iff] at h
  have h1 := h.resolve_left (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)).not_ge
  push_cast
  rw [map_mul, map_pow, hvp, mul_inv, inv_pow, inv_inv]
  gcongr
  exact (inv_le_one_of_one_le₀ h1).trans (Nat.one_le_cast.2 (Nat.pos_of_mul_pos_left hm))

variable {F : Type} [Field F] [Algebra Qbar F] (A : PeriodMap p F)

include A in
theorem countable : Countable F := by
  have := A.isAlgebraic
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar).trans (by simp))
  exact Cardinal.mk_le_aleph0_iff.1 <|
    (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin Qbar A.t) F).trans <|
      max_le ((IntermediateField.cardinalMk_adjoin_le Qbar A.t).trans
        (max_le (max_le Cardinal.mk_le_aleph0 A.isLinearSystem.finite.lt_aleph0.le) le_rfl)) le_rfl

theorem le_level (l : ℕ) : A.X ≤ A.level l := fun f hf =>
  IntermediateField.subset_adjoin _ _ fun σ _ => σ.commutes ⟨f, hf⟩

theorem level_le_tower (l : ℕ) : A.level l ≤ A.tower := le_iSup A.level l

theorem isLinearSystem_tower : IsLinearSystem A.tower A.t :=
  A.isLinearSystem.mono ((le_level A 0).trans (level_le_tower A 0))

theorem ψ_eq_one_iff {x : ℚ_[p]} : A.ψ x = 1 ↔ ‖x‖ ≤ 1 := by
  have := countable A
  let _ : Algebra ℚ (chart ⊤ A.t 1) := Algebra.compHom _ (algebraMap ℚ Qbar)
  rw [← (A.isThetaFamily 1 A.one_mem).char_eq_one_iff]
  exact (map_eq_one_iff _ (algebraMap Qbar (chart ⊤ A.t 1)).injective).symm

theorem θ_add_integral (y : Fin A.genus ⊕ Fin A.genus → ℚ_[p]) {m} (hm : ‖m‖ ≤ 1) :
    A.θ (y + m) = A.ψ ((pairing y m + splitForm m) / 2) • A.θ y := by
  have := countable A
  let _ : Algebra ℚ (chart ⊤ A.t 1) := Algebra.compHom _ (algebraMap ℚ Qbar)
  simpa [Algebra.smul_def] using congrArg Subtype.val ((A.isThetaFamily 1 A.one_mem).add_integral y hm)

theorem θ_eq_of_norm_sub_le {k : ℕ} {w w' : Fin A.genus ⊕ Fin A.genus → ℚ_[p]} (hw : ‖w‖ ≤ p ^ k)
    (h : ‖w' - w‖ ≤ (p ^ (k + 2) : ℝ)⁻¹) : A.θ w' = A.θ w := by
  have := θ_add_integral A w (h.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 hp.out.one_le))))
  rwa [add_sub_cancel, (ψ_eq_one_iff A).2 (norm_pairing_add_splitForm_le hw h), one_smul] at this

theorem isLocallyConstant_θ : IsLocallyConstant A.θ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖w‖ h1
  filter_upwards [Metric.closedBall_mem_nhds w (ε := (p ^ (k + 2) : ℝ)⁻¹) (by positivity)] with w' hw'
  exact θ_eq_of_norm_sub_le A hk.le (mem_closedBall_iff_norm.1 hw')

theorem finite_image_θ (r : ℝ) : (A.θ '' {w | ‖w‖ ≤ r}).Finite := by
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  exact ((isCompact_closedBall 0 r).image (isLocallyConstant_θ A).continuous).finite_of_discrete.subset
    (Set.image_mono fun _ => mem_closedBall_zero_iff.2)

theorem θ_mem_level {k l : ℕ} {w : Fin A.genus ⊕ Fin A.genus → ℚ_[p]} (hw : ‖w‖ ≤ p ^ k)
    (hl : 2 * k + 2 ≤ l) : A.θ w ∈ A.level l := by
  refine IntermediateField.subset_adjoin _ _ fun σ hσ => (A.map_θ σ w).trans (θ_eq_of_norm_sub_le A hw ?_)
  have h0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  calc _ ≤ _ := norm_act_sub_self_le (fun i j => (pow_dvd_pow _ hl).trans (hσ i j)) w
    _ ≤ (p ^ (2 * k + 2) : ℝ)⁻¹ * p ^ k := by gcongr
    _ = _ := by field_simp; ring

theorem θ_mem_tower (y) : A.θ y ∈ A.tower :=
  let ⟨_, hk⟩ := pow_unbounded_of_one_lt ‖y‖ (Nat.one_lt_cast.2 hp.out.one_lt)
  level_le_tower A _ (θ_mem_level A hk.le le_rfl)

theorem θ_mem_chart {s : F} (hs : s ∈ A.t) (y) : A.θ y / s ∈ chart A.tower A.t s :=
  mem_chart.2 ⟨div_mem (θ_mem_tower A y) ((isLinearSystem_tower A).subset hs), (A.θ_mem s hs y).2⟩

theorem mem_sections_iff {f : F} : f ∈ sections A.tower A.t ↔ ∀ s ∈ A.t, f / s ∈ chart A.tower A.t s := by
  simpa using mem_sections_pow (f := f) (n := 1) (isLinearSystem_tower A)

theorem θ_mem_sections (y) : A.θ y ∈ sections A.tower A.t :=
  (mem_sections_iff A).2 fun _ hs => θ_mem_chart A hs y

theorem isThetaFamily_tower {s : F} (hs : s ∈ A.t) : IsThetaFamily (R := chart A.tower A.t s)
    (algebraMap Qbar _ ∘ A.ψ) fun y => ⟨A.θ y / s, θ_mem_chart A hs y⟩ := by
  intro x
  have hle : chart A.tower A.t s ≤ chart ⊤ A.t s := chart_mono le_top
  obtain ⟨x, rfl⟩ := exists_complex_lift (Subalgebra.inclusion hle).toRingHom
    (Subalgebra.inclusion_injective hle) (fun f =>
      RingHom.IsIntegralElem.of_map (g := (chart ⊤ A.t s).val.toRingHom) Subtype.val_injective
        (isIntegral_of_mem_chart (isLinearSystem_tower A) hs f.2)) x
  exact A.isThetaFamily s hs x

theorem exists_dominated_of_finite {S : Set F} (hS : S.Finite) (h : S ⊆ sections A.tower A.t) :
    ∃ N : ℕ, 0 < N ∧ ∀ f ∈ S, ∀ v : AbsoluteValue Qbar ℝ,
      (IsNonarchimedean v → Dominated v A.t (v N)⁻¹ f) ∧ ((∀ m : ℕ, v m = m) → Dominated v A.t N f) := by
  have := hS.fintype
  choose N hN hdom using fun f : S => exists_dominated A.isLinearSystem.finite A.isLinearSystem.nonempty (h f.2)
  have hpos : 0 < ∏ f, N f := Finset.prod_pos fun f _ => hN f
  refine ⟨_, hpos, fun f hf v => ?_⟩
  have hdvd := Finset.dvd_prod_of_mem N (Finset.mem_univ ⟨f, hf⟩)
  refine (hdom ⟨f, hf⟩ v).imp (fun h hv => (h hv).mono ?_)
    fun h hv => (h hv).mono (Nat.cast_le.2 (Nat.le_of_dvd hpos hdvd))
  refine inv_anti₀ (v.pos (Nat.cast_ne_zero.2 hpos.ne')) ?_
  obtain ⟨l, hl⟩ := hdvd
  rw [hl, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (hv.apply_natCast_le_one (by simp) v.map_one)

theorem exists_dominated_θ : ∃ N : ℕ, 0 < N ∧ ∀ y (v : AbsoluteValue Qbar ℝ),
    (IsNonarchimedean v → Dominated v A.t (v N)⁻¹ (A.θ y)) ∧
      ((∀ m : ℕ, v m = m) → Dominated v A.t N (A.θ y)) := by
  have hp0 := hp.out.pos
  have ht := A.isLinearSystem
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ s ∈ A.t, ∃ w, A.θ w = s ∧ ‖w‖ ≤ p ^ (j + 1) := by
    refine Eventually.exists (f := atTop) (ht.finite.eventually_all.2 fun s hs => ?_)
    obtain ⟨w, hw⟩ := A.subset_range hs
    exact (((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt)).comp
      (tendsto_add_atTop_nat 1)).eventually_ge_atTop ‖w‖).mono fun _ h => ⟨w, hw, h⟩
  obtain ⟨N, hN, hdom⟩ := exists_dominated_of_finite A (finite_image_θ A (p ^ (j + 2)))
    (Set.forall_mem_image.2 fun w _ => θ_mem_sections A w)
  rw [Set.forall_mem_image] at hdom
  have hpos : 0 < p ^ (2 * A.genus) * N ^ p ^ 2 := by positivity
  refine ⟨_, hpos, fun y v => ?_⟩
  have hvp : 0 < v p ^ (2 * A.genus) := pow_pos (v.pos (Nat.cast_ne_zero.2 hp0.ne')) _
  have key {m c : ℝ} (hm : ∀ w, ‖w‖ ≤ p ^ (j + 2) → Dominated v A.t m (A.θ w)) (hc : 1 ≤ c)
      (h : p ^ (4 * A.genus) * m ^ p ^ 2 = v p ^ (2 * A.genus) * c ∨
        IsNonarchimedean v ∧ m ^ p ^ 2 = v p ^ (2 * A.genus) * c) : Dominated v A.t c (A.θ y) := by
    refine (dominated_iff ht).2 fun z s hs hle => ⟨(A.isThetaNull z s hs).1 y, ?_⟩
    obtain ⟨w, hws, hw⟩ := hj s hs.1
    let ι := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
    have hb := bound p (Fin A.genus) Qbar ι v A.ψ (fun y => z (A.θ y / s)) ((A.isThetaNull z s hs).2 ι) j m
      (fun w hw => ((dominated_iff ht).1 (hm w hw) z s hs hle).2) y w hw
    simp only [hws, div_self (ht.ne_zero hs.1), Point.value_one, map_one, mul_one, Fintype.card_fin] at hb
    have hpow : v (z (A.θ y / s)) ^ (p ^ 2 - 1) ≤ c :=
      le_of_mul_le_mul_left (h.elim hb.1.trans_eq fun h => (hb.2 h.1).trans_eq h.2) hvp
    have hne : p ^ 2 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt)
    exact le_of_pow_le_pow_left₀ hne (by positivity) (hpow.trans (le_self_pow₀ hc hne))
  refine ⟨fun hv => key (fun w hw => (hdom hw v).1 hv) ?_ (.inr ⟨hv, ?_⟩),
    fun hv => key (fun w hw => (hdom hw v).2 hv) (Nat.one_le_cast.2 hpos) (.inl ?_)⟩
  · exact (one_le_inv₀ (v.pos (Nat.cast_ne_zero.2 hpos.ne'))).2 (hv.apply_natCast_le_one (by simp) v.map_one)
  · push_cast
    rw [map_mul, map_pow, map_pow, mul_inv, mul_inv_cancel_left₀ hvp.ne', inv_pow]
  · rw [hv]; push_cast; ring

theorem exists_dominated_θ_above : ∃ c : ℝ, ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v →
    v p = (p : ℝ)⁻¹ → ∀ y, Dominated v A.t c (A.θ y) :=
  let ⟨N, hN, h⟩ := exists_dominated_θ A
  ⟨N, fun v hv hvp y => ((h y v).1 hv).mono (inv_apply_natCast_le hv hvp hN)⟩

theorem exists_bound_chart {s f : F} (hs : s ∈ A.t) (hf : f ∈ chart A.tower A.t s) :
    ∃ c : ℝ, ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v p = (p : ℝ)⁻¹ → ∀ z : Point F,
      z.InChart A.t s → (∀ s' ∈ A.t, v (z (s' / s)) ≤ 1) → v (z f) ≤ c := by
  have ht := isLinearSystem_tower A
  obtain ⟨k, hk⟩ := (eventually_mul_pow_mem_sections ht hs hf).exists
  obtain ⟨N, hN, h⟩ := exists_dominated (ht.pow k).finite (ht.pow k).nonempty hk
  refine ⟨N, fun v hv hvp z hz hle => le_trans ?_ (inv_apply_natCast_le hv hvp hN)⟩
  simpa [ht.ne_zero hs] using ((dominated_pow_iff ht).1 ((h v).1 hv) z s hz hle).2

end MainClauses.AnabelianReciprocity.Forms.Siegel.Sections
