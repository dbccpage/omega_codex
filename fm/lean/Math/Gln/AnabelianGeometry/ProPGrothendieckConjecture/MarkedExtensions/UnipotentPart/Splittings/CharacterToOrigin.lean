import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem continuous_uncurry_layer_action : Continuous fun z : E × L.O => L.κ z.1 z.2 := by
  rw [(L.j.continuous.isClosedEmbedding L.inj).isInducing.continuous_iff]
  simp only [Function.comp_def]
  have := L.j.continuous
  exact (show Continuous fun z : E × L.O => z.1 * L.j z.2 * z.1⁻¹ by fun_prop).congr fun z => (L.act _ _).symm
theorem continuous_layer_action (e : E) : Continuous (L.κ e) := (continuous_uncurry_layer_action L).comp (Continuous.prodMk_right e)
omit [Pf E] in
theorem isOpen_setOf_pow_dvd_coord (n : ℕ) : IsOpen {x : L.O | ∀ i, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd i} := by
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have h : (p : ℝ) ^ (-n : ℤ) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) h).preimage ((continuous_apply i).comp (continuous_toAdd.comp L.l.continuous))
  convert this using 1
  ext x; simp
variable {L}
omit [Pf E] in
theorem continuous_layer_character {R : Type} [Monoid R] [TopologicalSpace R] {χ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter χ) : Continuous χ := by
  obtain ⟨n, h⟩ := h
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have : ∀ᶠ y in nhds x, x⁻¹ * y ∈ _ := (continuous_const_mul x⁻¹).continuousAt.eventually_mem ((isOpen_setOf_pow_dvd_coord L n).mem_nhds (by simp))
  exact this.mono fun y m => by rw [← mul_inv_cancel_left x y, map_mul, h _ m, mul_one]
theorem eventually_character_action_eq {R : Type} [Monoid R] {χ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter χ) : ∀ᶠ e in nhds (1 : E), ∀ x, χ (L.κ e x) = χ x := by
  obtain ⟨n, h⟩ := h
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e (x : L.O) => χ (L.κ e x) = χ x) fun x _ => by
    have : ∀ᶠ z : E × L.O in nhds (1, x), z.2⁻¹ * L.κ z.1 z.2 ∈ _ := (continuous_snd.inv.mul (continuous_uncurry_layer_action L)).continuousAt.eventually_mem ((isOpen_setOf_pow_dvd_coord L n).mem_nhds (by simp))
    exact this.mono fun z m => by rw [← mul_inv_cancel_left z.2 (L.κ z.1 z.2), map_mul, h _ m, mul_one]
  exact this.mono fun e m x => m x trivial
omit [Pf E] in
theorem hom_action_eq_of_trivial_on_ker {N : Subgroup E} (h : L.FixesCocycles N 1) {R : Type} [Monoid R] (θ : L.O →* R) (k : ∀ x, L.l x = 1 → θ x = 1) (u : N) (x : L.O) : θ (L.κ u x) = θ x := by
  have : L.l (L.κ u x) = L.l x := toAdd.injective (funext fun i => by
    have c := L.l.continuous
    have := congrFun (h u u.2 (fun x => algebraMap ℚ_[p] (PadicAlgCl p) ((L.l x).toAdd i : ℤ_[p])) ⟨by fun_prop, fun x y => by simp⟩) x
    exact Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective this))
  rw [← mul_inv_cancel_left x (L.κ u x), map_mul, k (x⁻¹ * _) (by simp [this]), mul_one]
omit [Pf E] in
theorem hom_ext_of_ker_of_exists_single {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] {θ θ' : L.O →* R} (c : Continuous θ) (c' : Continuous θ') (k : ∀ x, L.l x = 1 → θ x = θ' x)
    (g : ∀ i, ∃ x, L.l x = ofAdd (Pi.single i 1) ∧ θ x = θ' x) : θ = θ' := by
  let H := (θ.eqLocus θ').map L.l.toMonoidHom
  have hc : IsClosed (H : Set (Multiplicative (Fin L.d → ℤ_[p]))) := ((isClosed_eq c c').isCompact.image L.l.continuous).isClosed
  have : ∀ v, ofAdd v ∈ H := fun v => by
    rw [← Finset.univ_sum_single v, ofAdd_sum]
    refine prod_mem fun i _ => ?_
    obtain ⟨x, e, m⟩ := g i
    refine PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => ofAdd (Pi.single i t : Fin L.d → ℤ_[p]) ∈ H) _ (hc.preimage (continuous_ofAdd.comp (continuous_const.update i continuous_id))) fun n => ?_
    have := pow_mem (show _ ∈ H from ⟨x, m, e⟩) n
    rwa [← ofAdd_nsmul, ← Pi.single_smul, nsmul_one] at this
  ext x
  obtain ⟨y, m, e⟩ := this (L.l x).toAdd
  have e : L.l y = L.l x := e
  rw [← mul_inv_cancel_left y x, map_mul, map_mul θ', k (y⁻¹ * x) (by simp [e]), show θ y = θ' y from m]
variable {o : Subring (PadicAlgCl p)}
omit [Pf E] in
theorem exists_character_pow_prime_pow_eq_one {R : Type} [Monoid R] {χ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter χ) : ∃ n, ∀ x, χ x ^ p ^ n = 1 :=
  h.imp fun n h x => by rw [← map_pow]; exact h _ fun i => by simp
theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₅ (oi : IsIntegersOfFiniteExtension o) {ζ : o} {n : ℕ} (h : ζ ^ p ^ n = 1) : ‖(ζ - 1).1‖ < 1 := by
  obtain ⟨F, -, m⟩ := oi
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (ζ - 1) 1 n
  rw [sub_add_cancel, h, one_pow] at e
  have e : (ζ - 1) ^ p ^ n = p * (-(ζ - 1) * r) := by linear_combination -e
  have := congrArg (fun t : o => ‖t.1‖) e
  simp only [SubmonoidClass.coe_pow, norm_pow, MulMemClass.coe_mul (x := (p : o)), norm_mul] at this
  have q : ‖((p : o) : PadicAlgCl p)‖ < 1 := by
    have := norm_algebraMap' (PadicAlgCl p) (p : ℚ_[p])
    simpa [← this] using Padic.norm_p_lt_one (p := p)
  refine lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one ?_
  rw [this, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) q ((m _).1 (Subtype.prop _)).2
omit [Pf E] in
theorem exists_continuous_ringHom_theta_eq_C_mul (ev : SubstitutionsAndPoints) (Φ : UniversalCharacter₂ L o) {χ : L.O →* o} (h : L.IsFiniteOrderMovingCharacter χ) : ∃ T : MvPowerSeries (Fin L.d) o →+* MvPowerSeries (Fin L.d) o,
    Continuous T ∧ (∀ x, T (C x) = C x) ∧ ∀ x, T (Φ.θ x) = C (χ x) * Φ.θ x := by
  choose g hg using fun i => L.onto (ofAdd (Pi.single i 1))
  obtain ⟨n, hn⟩ := exists_character_pow_prime_pow_eq_one h
  obtain ⟨T, ⟨c, a, b⟩, -⟩ := (ev p o L.d Φ.oi).1 o le_rfl _ (fun i => C (χ (g i)) * (1 + X i) - 1) Φ.oi fun i => by simpa using norm_sub_one_lt_one_of_pow_prime_pow_eq_one₅ Φ.oi (hn (g i))
  refine ⟨T, c, a, DFunLike.congr_fun (hom_ext_of_ker_of_exists_single (θ := T.toMonoidHom.comp Φ.θ) (θ' := cs χ * Φ.θ) (c.comp Φ.ct.1)
    ((continuous_layer_character (χ := cs χ) (h.imp fun _ h x m => by simp [h x m])).mul Φ.ct.1) (fun x k => ?_) fun i => ⟨g i, hg i, ?_⟩)⟩
  · obtain ⟨m, h⟩ := h
    simp [(Φ.val x).1 k, h x fun i => by simp [k]]
  · simp [(Φ.val _).2 i (hg i), b]
omit [Pf E] in
theorem exists_translation_character_to_origin (ev : SubstitutionsAndPoints) (Φ : UniversalCharacter₂ L o) {χ : L.O →* o} (h : L.IsFiniteOrderMovingCharacter χ) : ∃ T : MvPowerSeries (Fin L.d) o ≃+* MvPowerSeries (Fin L.d) o,
    Continuous T ∧ Continuous T.symm ∧ (∀ x, T (C x) = C x) ∧ (∀ x, T (C (χ x) * Φ.θ x) = Φ.θ x) ∧ IsTorsionPointEvaluation (o.subtype.comp (constantCoeff.comp T.toRingHom)) := by
  let χ' : L.O →* o := ⟨⟨fun x => χ x⁻¹, by simp⟩, fun x y => by simp [mul_comm]⟩
  have h' : L.IsFiniteOrderMovingCharacter χ' := h.imp fun n h x m => h _ fun i => by simpa using m i
  have e : ∀ x, (C (χ x) * C (χ' x) : MvPowerSeries (Fin L.d) o) = 1 := fun x => by simp [χ', ← map_mul]
  obtain ⟨S, c, a, b⟩ := exists_continuous_ringHom_theta_eq_C_mul ev Φ h
  obtain ⟨T, c', a', b'⟩ := exists_continuous_ringHom_theta_eq_C_mul ev Φ h'
  choose g hg using fun i => L.onto (ofAdd (Pi.single i 1))
  have gx : ∀ i, X i = Φ.θ (g i) - 1 := fun i => by simp [(Φ.val _).2 i (hg i)]
  have u : ∀ B : MvPowerSeries (Fin L.d) o →+* _, Continuous B → (∀ x, B (C x) = C x) → (∀ x, B (Φ.θ x) = Φ.θ x) → B = .id _ := fun B c a b =>
    ((ev p o L.d Φ.oi).1 o le_rfl _ X Φ.oi fun i => by simp).unique ⟨c, a, fun i => by simp only [gx, map_sub, b, map_one]⟩ ⟨continuous_id, fun _ => rfl, fun _ => rfl⟩
  have t : ∀ x, T (C (χ x) * Φ.θ x) = Φ.θ x := fun x => by rw [map_mul, a', b', ← mul_assoc, e, one_mul]
  obtain ⟨n, hn⟩ := exists_character_pow_prime_pow_eq_one h'
  refine ⟨.ofRingHom T S (u _ (c'.comp c) (fun x => by simp [a, a']) fun x => by rw [RingHom.comp_apply, b, t]) (u _ (c.comp c') (fun x => by simp [a, a']) fun x => by
    rw [RingHom.comp_apply, b', map_mul, a, b, ← mul_assoc, mul_comm (C _), e, one_mul]), c', c, a', t,
    continuous_subtype_val.comp ((WithPiTopology.continuous_constantCoeff _).comp c'), fun x => by simp [a'], n, fun i => ?_⟩
  have : (constantCoeff (T (1 + X i))) ^ p ^ n = 1 := by rw [← (Φ.val _).2 i (hg i), b', (Φ.val _).2 i (hg i)]; simpa using hn _
  simpa using congrArg Subtype.val this
omit [Pf E] in
theorem exists_twist_theta_ne_one (Φ : UniversalCharacter₂ L o) (χ : L.O →* o) : ∃ x, (cs χ * Φ.θ) x ≠ 1 := by
  let i : Fin L.d := ⟨0, by have := L.four; omega⟩
  obtain ⟨g, hg⟩ := L.onto (ofAdd (Pi.single i 1))
  refine ⟨g, fun e => ?_⟩
  have e : C (χ g) * (1 + X i) = (1 : MvPowerSeries _ o) := by simpa [(Φ.val _).2 i hg] using e
  have a := congrArg constantCoeff e
  have b := congrArg (coeff (Finsupp.single i 1)) e
  simp [coeff_one, coeff_C_mul] at a b
  simp [a] at b
end ProPGrothendieck.MarkedExtensions₂.B
