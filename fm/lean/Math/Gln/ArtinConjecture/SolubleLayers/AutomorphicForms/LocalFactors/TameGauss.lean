import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
noncomputable section
namespace ArtinSoluble.X.D10.Tm
open WeilDeligneTheory.F NumberField C.Zeta C.Zeta.TateFactors C.Zeta.FunctionalEquation₂ ClassFieldsTheory.H WithZero Z Filter Topology
variable (x : WeilDeligneTheory.Pt) {χ : x.Kˣ →* ℂˣ}

theorem exists_gauss' : ∃ (Q : Type) (_ : Fintype Q) (u : Q → x.Kˣ) (ζ : Q → ℂ), (∀ i, od (u i) = -(1 + dif x)) ∧ (∀ i, ζ i ^ x.v.asIdeal.absNorm = 1) ∧
    ∀ χ, Tr χ 1 → HeckeSeries₂.gauss x.v (TateFactors.res x χ) (-(1 + dif x)) = ∑ i, (dx x).real x.O / x.v.asIdeal.absNorm * ζ i * χ (u i) := by
  have := HeckeSeries₂.finite_cong x.v (exp_ne_zero (a := -1))
  let _ := Fintype.ofFinite (_ ⧸ HeckeSeries₂.cong x.v (exp (-1)))
  unfold HeckeSeries₂.gauss
  have hz := (HeckeSeries₂.ord_surj x.v (-(1 + dif x))).choose_spec
  generalize (HeckeSeries₂.ord_surj x.v (-(1 + dif x))).choose = z at hz
  have one {a : x.k} (h : x.v.valuation x.k a ≤ exp (-1)) : C.Zeta.psi {x.v} (z * a) = 1 := by
    rw [TateFactors.psi_eq, psi_one (psi_good x)]; · rfl
    rw [Valuation.map_neg, FunctionalEquation₂.val_up, map_mul, ← exp_log ((x.v.valuation x.k).ne_zero_iff.2 z.ne_zero), neg_injective hz]
    exact (mul_le_mul' le_rfl h).trans (by rw [← exp_add, add_neg_cancel_comm])
  refine ⟨_ ⧸ HeckeSeries₂.cong x.v (exp (-1)), ‹_›, fun c => TateFactors.up x (z / c.out), fun c => C.Zeta.psi {x.v} (z / c.out.1), fun c => ?_, fun c => ?_, fun χ t => ?_⟩
  · rw [od, up_val, FunctionalEquation₂.val_up, Units.val_div_eq_div_val, map_div₀, HeckeSeries₂.val_unit, div_one]; exact hz
  · rw [← one (a := x.v.asIdeal.absNorm / c.out.1) (by rw [map_div₀, HeckeSeries₂.val_unit, div_one]; exact FunctionalEquation₂.val_q _)]
    simp only [TateFactors.psi_eq, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, map_mul, map_div₀, map_natCast, nsmul_eq_mul, pow_one]
    congr 2; ring
  rw [HeckeSeries₂.mean_eq_quot (H := HeckeSeries₂.cong x.v (exp (-1))), Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.mul_sum, vol_eq, ClassFieldsTheory.H.q_eq]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [← card_tame, Nat.card_eq_fintype_card, HeckeSeries₂.gaussIntegrand]
    have := Fintype.card_ne_zero (α := _ ⧸ HeckeSeries₂.cong x.v (exp (-1)))
    generalize Fintype.card (_ ⧸ HeckeSeries₂.cong x.v (exp (-1))) = N at this
    have := Nat.cast_add_one_ne_zero (R := ℂ) N
    simp only [TateFactors.res, MonoidHom.comp_apply, Units.coeHom_apply]; push_cast; field_simp; ring
  · intro h hh g
    have r : TateFactors.res x χ h = 1 := congrArg Units.val (t (TateFactors.up x h) ((FunctionalEquation₂.val_up x _).trans (HeckeSeries₂.val_unit _ h))
      (by rw [up_val, ← map_one (algebraMap x.k x.K), ← map_sub, FunctionalEquation₂.val_up]; exact hh))
    have e := one ((HeckeSeries₂.val_inv_sub x.v (g * h) g).trans_le ((HeckeSeries₂.cong_eq _).1 (QuotientGroup.mk_mul_of_mem g hh)))
    refine congrArg₂ (· * · : ℂ → ℂ → ℂ) (by simp only [Subgroup.coe_mul, map_div, map_mul, r, mul_one]) ?_
    rw [← mul_one (C.Zeta.psi _ (z / g.1 : x.k)), ← e, ← HeckeSeries₂.psi_add (Set.finite_singleton _)]; congr 1; ring

variable (χ) in
def eZero : ℂ := (if WeilDeligneTheory.cond x χ = 0 then -sat x χ else 1) * WeilDeligneTheory.tate x χ (WeilDeligneTheory.psi x) (dx x)

theorem eZero_eq (c : Continuous χ) (t : Tr χ 1) : eZero x χ = χ (-1) * (x.q : ℂ) ^ (1 + dif x) * HeckeSeries₂.gauss x.v (TateFactors.res x χ⁻¹) (-(1 + dif x)) := by
  have q := ClassFieldsTheory.H.q_ne x
  have c' : Continuous (χ⁻¹ : x.Kˣ →* ℂˣ) := c.inv
  unfold eZero; split_ifs with h
  · have a : -(1 + dif x) + dif x = -1 := by ring
    have b : -(1 + dif x) + (dif x + 1) = 0 := by ring
    rw [gauss_unr c' (by rwa [cond_inv]), a, b, sat_inv, tate_unr c h (γ := SymplecticTransfer.unif x.v ^ dif x) (by rw [completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer]; ring),
      (cond_zero c).1 h (-1) (mem_completionUnits_iff_valued.2 (by simp))]
    simp [sat, h, HeckeSeries₂.geo, zpow_add₀ q, zpow_add₀]; field_simp
  · have e : WeilDeligneTheory.cond x χ = 1 := by have := cond_le (m := 1) t; omega
    rw [gauss_ram c' (by rwa [cond_inv]), ← epsilonFactor_mul_dual c, epsilonFactor_zero, epsilonFactor_zero, ← epsilonFactor_eq_tate, tateEpsilonFactor, cond_inv, e, Nat.cast_one, if_pos rfl, mul_one, Complex.cpow_neg, Complex.cpow_intCast]
    have := TateFactors.tate_ne c'
    field_simp

theorem exists_eZero : ∃ (Q : Type) (_ : Fintype Q) (d : x.Kˣ) (u : Q → x.Kˣ) (ζ : Q → ℂ), (∀ i, u i ∈ CompletionUnits x.v) ∧ (∀ i, ζ i ^ x.v.asIdeal.absNorm = 1) ∧ ∑ i, ζ i = -1 ∧
    ∀ χ : x.Kˣ →* ℂˣ, Continuous χ → Tr χ 1 → eZero x χ = χ d * ((dx x).real x.O : ℂ)⁻¹ * ∑ i, ζ i * χ (u i) := by
  obtain ⟨Q, _, u, ζ, o, r, H⟩ := exists_gauss' x
  obtain ⟨d, hd⟩ := ex_val x (-(1 + dif x))
  obtain ⟨-, mass, -⟩ := tame_num x
  rw [← completion_ord_eq_iff] at hd
  have v : (x.q : ℂ) ^ dif x * (dx x).real x.O * (dx x).real x.O = 1 := by linear_combination vol_sq x
  refine ⟨Q, ‹_›, -1 * d, fun i => (d * u i)⁻¹, ζ, fun i => (CompletionUnits x.v).inv_mem (by rw [mem_completionUnits_iff_ord, completion_ord_mul, o, hd, add_neg_cancel]), r, ?_, fun χ c t => ?_⟩
  · apply mul_left_cancel₀ (div_ne_zero (right_ne_zero_of_mul_eq_one v) (abs_ne x.v))
    rw [mul_neg_one, ← mass, H 1 fun _ _ _ => rfl, Finset.mul_sum]; simp only [MonoidHom.one_apply, Units.val_one, mul_one]
  have q := ClassFieldsTheory.H.q_ne x
  rw [eZero_eq x c t, H χ⁻¹ fun u a b => inv_eq_one.2 (t u a b), Finset.mul_sum, Finset.mul_sum, ← eq_inv_of_mul_eq_one_left v, ← ClassFieldsTheory.H.q_eq, zpow_add₀ q]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [χ.map_mul, χ.map_inv, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]; field_simp

variable (χ) in
theorem gam_poly : ∀ᶠ s : ℂ in comap Complex.re atTop, gam x χ s * (if WeilDeligneTheory.cond x χ = 0 then (x.q : ℂ)⁻¹ - sat x χ * (x.q : ℂ) ^ (-s) else 1) =
    eZero x χ * ((x.q : ℂ) ^ (-s)) ^ (max 1 (WeilDeligneTheory.cond x χ) + dif x : ℤ) * (1 - sat x χ * (x.q : ℂ) ^ (-s)) := by
  have q := ClassFieldsTheory.H.q_ne x
  have lt : 1 < x.q := localField_q_eq x ▸ Form.FC.one_lt_q _
  have : Tendsto (fun s : ℂ => (x.q : ℂ) ^ (-s)) (comap Complex.re atTop) (𝓝 0) := by
    simp only [tendsto_zero_iff_norm_tendsto_zero (E := ℂ), Complex.norm_natCast_cpow_of_pos lt.pos]
    exact (tendsto_rpow_atBot_of_base_gt_one x.q (mod_cast lt)).comp (tendsto_neg_atTop_atBot.comp tendsto_comap)
  filter_upwards [((this.const_mul (sat x χ)).const_sub (x.q : ℂ)⁻¹).eventually_ne (b₂ := 0) (by simpa using q)] with s n
  have y : (x.q : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl q)
  rw [gam, tateEpsilonFactor, ← mul_neg, Complex.cpow_int_mul, sat_inv, Complex.cpow_neg _ (1 - s), sub_eq_add_neg 1 s, Complex.cpow_add _ _ q, Complex.cpow_one, eZero]
  generalize (x.q : ℂ) ^ (-s) = z at *
  split_ifs with h
  · have : sat x χ ≠ 0 := by simp [sat, h]
    rw [show 1 - (sat x χ)⁻¹ * (x.q * z)⁻¹ = -((x.q : ℂ)⁻¹ - sat x χ * z) / (sat x χ * z) by field_simp; ring, h]
    generalize (x.q : ℂ)⁻¹ - sat x χ * z = w at n
    simp [zpow_add₀ y]; field_simp
  · rw [max_eq_right (by omega)]; simp [sat, h]

theorem exists_order {u} (h : u ∈ CompletionUnits x.v) : ∃ M > 0, ∀ χ : x.Kˣ →* ℂˣ, Tr χ 1 → (χ u : ℂ) ^ M = 1 := by
  have : CompactSpace (CompletionUnits x.v) := isCompact_iff_compactSpace.1 (isCompact_completionUnits x.v)
  have key {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H P : Subgroup G} [CompactSpace H] (o : IsOpen (P : Set G)) (u : H) : ∃ M > 0, u.1 ^ M ∈ P :=
    ((eventually_gt_atTop 0).and_frequently ((mapClusterPt_one_atTop_pow u).frequently ((o.preimage continuous_subtype_val).eventually_mem P.one_mem))).exists
  exact (key (isOpen_principalUnits₃ x.v (-1)) ⟨u, h⟩).imp fun M h => ⟨h.1, fun χ t => by rw [← Units.val_pow_eq_pow_val, ← χ.map_pow, t _ h.2.1 h.2.2, Units.val_one]⟩

theorem exists_log {p : ℕ} [hp : Fact p.Prime] {H I : Subgroup GQ} {τ g : GQ} (t : τ ∈ I) (m : g ∈ I) {M : ℕ} (M0 : 0 < M)
    (gen : ∀ (χ : GQ → ℂ_[p]) (n : ℕ), Z.IsChar H .univ χ → (∀ g ∈ I, χ g ^ p ^ n = 1) → χ τ = 1 → ∀ g ∈ I, χ g = 1) :
    ∃ k : ℕ, ∀ (χ : GQ → ℂ_[p]) (n : ℕ), Z.IsChar H .univ χ → (∀ g ∈ I, χ g ^ p ^ n = 1) → χ τ ^ M = 1 → χ g = χ τ ^ k := by
  let S := {χ : GQ → ℂ_[p] | Z.IsChar H .univ χ ∧ χ τ ^ M = 1 ∧ ∃ n : ℕ, ∀ g ∈ I, χ g ^ p ^ n = 1}
  have one : 1 ∈ S := ⟨⟨continuousOn_const, rfl, by simp, by simp⟩, by simp⟩
  have key {χ ψ} {j : ℕ} : χ ∈ S → ψ ∈ S → ψ τ ^ j = χ τ → ψ g ^ j = χ g := fun ⟨a, _, n, h⟩ ⟨b, _, l, k⟩ e => by
    have inv (g m) := (pow_sub_one_mul (NeZero.ne (p ^ n)) _).trans (h g m)
    refine inv_unique (gen (fun g => χ g ^ (p ^ n - 1) * ψ g ^ j) (n + l) ⟨(a.cont.pow _).mul (b.cont.pow _), by simp [a.one, b.one],
      fun x u y v => by rw [a.mul x u y v, b.mul x u y v]; ring, by simp⟩ (fun g m => ?_) (by rw [e, inv τ t]) g m) (inv g m)
    trans (χ g ^ p ^ n) ^ ((p ^ n - 1) * p ^ l) * (ψ g ^ p ^ l) ^ (j * p ^ n)
    · ring
    · simp [h g m, k g m]
  obtain ⟨ψ, hψ⟩ := Set.Finite.exists_maximalFor' (fun χ : GQ → ℂ_[p] => orderOf (χ τ)) S
    ((Set.finite_Iic M).subset (Set.image_subset_iff.2 fun χ h => orderOf_le_of_pow_eq_one M0 h.2.1)) ⟨1, one⟩
  have pw {χ} (h : χ ∈ S) : ∃ a, orderOf (χ τ) = p ^ a := exists_orderOf_eq_prime_pow_iff.2 (h.2.2.imp fun _ h => h τ t)
  obtain ⟨a, ha⟩ := pw hψ.1
  have r : IsPrimitiveRoot (ψ τ) (p ^ a) := ha ▸ .orderOf _
  obtain ⟨k, -, e⟩ := r.eq_pow_of_pow_eq_one (key one hψ.1 r.1)
  refine ⟨k, fun χ n c h o => ?_⟩
  have s : χ ∈ S := ⟨c, o, n, h⟩
  obtain ⟨b, hb⟩ := pw s
  obtain ⟨j, -, f⟩ := r.eq_pow_of_pow_eq_one (ξ := χ τ) (orderOf_dvd_iff_pow_eq_one.1 (by
    rw [hb, Nat.pow_dvd_pow_iff_pow_le_pow hp.1.pos, ← ha, ← hb]; exact hψ.le s))
  rw [← key s hψ.1 f, ← f, ← e, pow_right_comm]

end ArtinSoluble.X.D10.Tm
