import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem continuous_action_prod : Continuous fun z : E × L.O => L.κ z.1 z.2 := by
  refine (L.j.continuous.isClosedEmbedding L.inj).isEmbedding.continuous_iff.2 ?_
  have : L.j ∘ (fun z : E × L.O => L.κ z.1 z.2) = fun z => z.1 * L.j z.2 * z.1⁻¹ := funext fun z => L.act _ _
  change Continuous (L.j ∘ _)
  rw [this]; fun_prop
omit [Pf E] in
theorem eventually_character_eq_one₂ {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : ∀ᶠ x in nhds 1, ψ x = 1 := by
  obtain ⟨n, h⟩ := h
  refine (eventually_all.2 fun i => ?_).mono h
  have c : Continuous fun x => ‖(L.l x).toAdd i‖ := by fun_prop
  have := c.continuousAt.eventually_lt (x₀ := 1) (continuousAt_const (y := (p : ℝ) ^ (-n : ℤ)))
    (by simpa using pow_pos (Nat.cast_pos (α := ℝ).2 (Fact.out : p.Prime).pos) n)
  exact this.mono fun x hx => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 hx.le)
omit [Pf E] in
theorem continuous_of_layer_character {R : Type} [Monoid R] [TopologicalSpace R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := ψ x)).congr ?_
  have : Tendsto (fun y => x⁻¹ * y) (nhds x) (nhds 1) := Continuous.tendsto' (by fun_prop) _ _ (inv_mul_cancel x)
  exact (this.eventually (eventually_character_eq_one₂ L h)).mono fun y hy => by rw [← mul_inv_cancel_left x y, map_mul, hy, mul_one]
theorem tt_fix {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : ∀ᶠ e in nhds 1, ∀ y, ψ (L.κ e y) = ψ y := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e (y : L.O) => ψ (L.κ e y * y⁻¹) = 1) fun y _ =>
    (Continuous.tendsto' ((continuous_action_prod L).mul continuous_snd.inv) (1, y) 1 (by simp)).eventually (eventually_character_eq_one₂ L h)
  exact this.mono fun e he y => by rw [← inv_mul_cancel_right (L.κ e y) y, map_mul, he y trivial, one_mul]
omit [Pf E] in
theorem tt_ext {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] {φ ψ : L.O →* R} (c : Continuous φ) (c' : Continuous ψ) (k : ∀ x, L.l x = 1 → φ x = ψ x)
    (b : ∀ i, ∃ x, L.l x = ofAdd (Pi.single i 1) ∧ φ x = ψ x) (x : L.O) : φ x = ψ x := by
  let H := (φ.eqLocus ψ).map L.l.toMonoidHom
  have cl : IsClosed (H : Set (Multiplicative (Fin L.d → ℤ_[p]))) := ((isClosed_eq c c').isCompact.image L.l.continuous).isClosed
  have s : ∀ i (t : ℤ_[p]), ofAdd (Pi.single i t) ∈ H := fun i t => by
    refine PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => ofAdd (Pi.single i t : Fin L.d → ℤ_[p]) ∈ H) t (cl.preimage (continuous_ofAdd.comp (continuous_single (A := fun _ => ℤ_[p]) i))) fun n => ?_
    obtain ⟨y, e, h⟩ := b i
    refine ⟨y ^ n, pow_mem (S := φ.eqLocus ψ) h n, ?_⟩
    change L.l (y ^ n) = _
    rw [map_pow, e, ← ofAdd_nsmul, ← Pi.single_nsmul]; simp
  obtain ⟨y, h, e⟩ : L.l x ∈ H := by
    rw [← ofAdd_toAdd (L.l x), ← Finset.univ_sum_single (L.l x).toAdd, ofAdd_sum]
    exact prod_mem fun i _ => s i _
  have : x * y⁻¹ ∈ φ.eqLocus ψ := k _ (by rw [map_mul, map_inv, ← e]; exact mul_inv_cancel _)
  change x ∈ φ.eqLocus ψ
  simpa using mul_mem this h
theorem tt_root {o : Subring (PadicAlgCl p)} (h : IsIntegersOfFiniteExtension o) {ζ : o} {n : ℕ} (e : ζ ^ p ^ n = 1) : ‖(ζ - 1).1‖ < 1 := by
  obtain ⟨F, -, h⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (ζ - 1) 1 n
  rw [sub_add_cancel, e, one_pow] at hr
  have : (ζ - 1) ^ p ^ n = p * (-(ζ - 1) * r) := by linear_combination -hr
  have := congrArg (fun x : o => ‖x.1‖) this
  simp only [SubmonoidClass.coe_pow, norm_pow, Subring.coe_mul (s := o) p, norm_mul, Subring.coe_natCast] at this
  have q : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']; exact Padic.norm_p_lt_one
  refine lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one ?_
  rw [this, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) q ((h _).1 (Subtype.prop _)).2
variable {L} {o : Subring (PadicAlgCl p)} (Φ : UniversalCharacter₂ L o)
omit [Pf E] in
theorem exists_ringHom_translate_theta (ev : SubstitutionsAndPoints) {ψ : L.O →* o} (h : L.IsFiniteOrderMovingCharacter ψ) : ∃ b : MvPowerSeries (Fin L.d) o →+* MvPowerSeries (Fin L.d) o, Continuous b ∧ (∀ x, b (C x) = C x) ∧
    ∀ x, b (Φ.θ x) = C (ψ x) * Φ.θ x := by
  choose e he using fun i => L.onto (ofAdd (Pi.single i 1))
  have c := continuous_of_layer_character L h
  obtain ⟨n, h⟩ := h
  obtain ⟨b, ⟨b1, b2, b3⟩, -⟩ := (ev p o L.d Φ.oi).1 o le_rfl (Fin L.d) (fun i => C (ψ (e i)) * (1 + X i) - 1) Φ.oi fun i => by
    simpa using tt_root (ζ := ψ (e i)) (n := n) Φ.oi (by
      rw [← map_pow]; exact h _ fun k => by simp)
  refine ⟨b, b1, b2, tt_ext L (φ := b.toMonoidHom.comp Φ.θ) (ψ := cs ψ * Φ.θ) (b1.comp Φ.ct.1) ((WithPiTopology.continuous_C.comp c).mul Φ.ct.1)
    (fun x k => ?_) fun i => ⟨e i, he i, ?_⟩⟩
  · simp [(Φ.val x).1 k, h x (by simp [k])]
  · simp [(Φ.val _).2 i (he i), b3]
omit [Pf E] in
theorem tt_tr (ev : SubstitutionsAndPoints) {ψ ψ' : L.O →* o} (h : L.IsFiniteOrderMovingCharacter ψ) (h' : L.IsFiniteOrderMovingCharacter ψ') (i : ψ * ψ' = 1) : ∃ b : MvPowerSeries (Fin L.d) o ≃+* MvPowerSeries (Fin L.d) o,
    Continuous b ∧ Continuous b.symm ∧ (∀ x, b (C x) = C x) ∧ ∀ x, b (Φ.θ x) = C (ψ x) * Φ.θ x := by
  obtain ⟨b, b1, b2, b3⟩ := exists_ringHom_translate_theta Φ ev h
  obtain ⟨a, a1, a2, a3⟩ := exists_ringHom_translate_theta Φ ev h'
  have i' : ∀ x, C (σ := Fin L.d) (ψ x) * C (ψ' x) = 1 := fun x => by rw [← map_mul, ← MonoidHom.mul_apply, i]; simp
  have u : ∀ c : MvPowerSeries (Fin L.d) o →+* MvPowerSeries (Fin L.d) o, Continuous c → (∀ x, c (C x) = C x) → (∀ x, c (Φ.θ x) = Φ.θ x) → c = RingHom.id _ :=
    fun c c1 c2 c3 => ((ev p o L.d Φ.oi).1 o le_rfl (Fin L.d) X Φ.oi fun i => by simp).unique ⟨c1, c2, fun k => by
      obtain ⟨x, e⟩ := L.onto (ofAdd (Pi.single k 1))
      simpa [(Φ.val _).2 k e] using c3 x⟩ ⟨continuous_id, fun _ => rfl, fun _ => rfl⟩
  exact ⟨RingEquiv.ofRingHom b a (u _ (b1.comp a1) (by simp [a2, b2]) fun x => by simp only [RingHom.comp_apply, a3, map_mul, b2, b3]; linear_combination Φ.θ x * i' x)
    (u _ (a1.comp b1) (by simp [a2, b2]) fun x => by simp only [RingHom.comp_apply, a3, map_mul, a2, b3]; linear_combination Φ.θ x * i' x), b1, a1, b2, b3⟩
end ProPGrothendieck.MarkedExtensions₂.B
