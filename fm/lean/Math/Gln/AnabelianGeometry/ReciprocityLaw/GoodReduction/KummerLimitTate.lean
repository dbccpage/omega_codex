import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
open Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {E T : Type} [NormedAddCommGroup E] [AddCommGroup T]

theorem isLocallyConstant_of_eventually {φ : E →+ T} (h : ∀ᶠ a in 𝓝 0, φ a = 0) :
    IsLocallyConstant φ :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (((continuous_sub_right x).tendsto' x 0 (sub_self x)).eventually h).mono fun y hy => by
      rwa [map_sub, sub_eq_zero] at hy

theorem eq_zero_of_norm_le {φ : ℚ_[ℓ] →+ T} (h : ∀ᶠ a in 𝓝 0, φ a = 0) {x y : ℚ_[ℓ]} (hy : φ y = 0)
    (hx : ‖x‖ ≤ ‖y‖) : φ x = 0 := by
  obtain rfl | h0 := eq_or_ne y 0
  · rw [show x = 0 by simpa using hx, map_zero]
  have key (a : ℤ_[ℓ]) : φ (a * y) = 0 :=
    PadicInt.denseRange_natCast.induction_on a
      (((isLocallyConstant_of_eventually h).isClosed_fiber 0).preimage
        (f := fun a : ℤ_[ℓ] => a * y) (continuous_subtype_val.mul continuous_const))
      fun n => by rw [PadicInt.coe_natCast, ← nsmul_eq_mul, map_nsmul, hy, smul_zero]
  rw [← div_mul_cancel₀ x h0]
  exact key ⟨x / y, by rw [norm_div]; exact div_le_one_of_le₀ hx (norm_nonneg y)⟩

theorem exists_pow_smul_eq_zero {φ : ℚ_[ℓ] →+ T} (h : ∀ᶠ a in 𝓝 0, φ a = 0) (x : ℚ_[ℓ]) :
    ∃ n : ℕ, ℓ ^ n • φ x = 0 := by
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const x
  rw [zero_mul] at this
  exact (this.eventually h).exists.imp fun n hn => by rwa [← map_nsmul, nsmul_eq_mul, Nat.cast_pow]

variable (ℓ) in
structure IsTate (b : E →+ T) : Prop where
  ker : ∀ v, b v = 0 ↔ ‖v‖ ≤ 1
  range : ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range

namespace IsTate
variable {b : E →+ T} (h : IsTate ℓ b)
include h

omit [Fact ℓ.Prime] in
theorem eq_iff (v w : E) : b v = b w ↔ ‖v - w‖ ≤ 1 := by rw [← h.ker, map_sub, sub_eq_zero]

omit [Fact ℓ.Prime] in
theorem eventually : ∀ᶠ v in 𝓝 0, b v = 0 :=
  mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun v hv =>
    (h.ker v).2 (mem_closedBall_zero_iff.1 hv)

variable [NormedSpace ℚ_[ℓ] E]

theorem eventually_smul (v : E) : ∀ᶠ a : ℚ_[ℓ] in 𝓝 0, b (a • v) = 0 :=
  (Continuous.tendsto' (f := fun a : ℚ_[ℓ] => a • v) (by fun_prop) 0 0 (zero_smul _ v)).eventually
    h.eventually

theorem smul_eq_iff {a : ℚ_[ℓ]} (ha : a ≠ 0) (v w : E) :
    b (a • v) = b (a • w) ↔ dist v w ≤ ‖a⁻¹‖ := by
  rw [h.eq_iff, ← smul_sub, norm_smul, norm_inv, ← one_div, le_div_iff₀' (norm_pos_iff.2 ha),
    dist_eq_norm]

theorem exists_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℚ_[ℓ], ∀ v w, b (a • v) = b (a • w) → dist v w < ε := by
  obtain ⟨a, h0, ha⟩ := NormedField.exists_norm_lt ℚ_[ℓ] hε
  exact ⟨a⁻¹, fun v w e =>
    ((h.smul_eq_iff (inv_ne_zero (norm_pos_iff.1 h0)) v w).1 e).trans_lt (by rwa [inv_inv])⟩

theorem ext {v w : E} (e : ∀ a : ℚ_[ℓ], b (a • v) = b (a • w)) : v = w :=
  eq_of_forall_dist_le fun _ hε => let ⟨a, ha⟩ := h.exists_dist_lt hε; (ha v w (e a)).le

theorem exists_eq [ProperSpace E] (φ : ℚ_[ℓ] →+ T) (hφ : ∀ᶠ a in 𝓝 0, φ a = 0) :
    ∃ v, ∀ a, b (a • v) = φ a := by
  let S (a : ℚ_[ℓ]ˣ) : Set E := {v | b (a.1 • v) = φ a}
  have hne (a) : (S a).Nonempty := by
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero hφ a.1
    obtain ⟨v, hv⟩ := h.range _ n hn
    exact ⟨a.1⁻¹ • v, by simpa [S] using hv⟩
  have hc (a) : IsCompact (S a) := by
    obtain ⟨w, hw : _ = _⟩ := hne a
    simp only [S, ← hw, h.smul_eq_iff a.ne_zero]
    exact isCompact_closedBall w _
  have hle (a c : ℚ_[ℓ]ˣ) (hac : ‖a.1‖ ≤ ‖c.1‖) : S c ⊆ S a := fun v hv =>
    sub_eq_zero.1 <| eq_zero_of_norm_le (φ := b.comp ((smulAddHom ℚ_[ℓ] E).flip v) - φ)
      (by filter_upwards [hφ, h.eventually_smul v] with a h₁ h₂; simp [h₁, h₂])
      (sub_eq_zero.2 hv) hac
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun a c => (le_total ‖a.1‖ ‖c.1‖).elim (fun h => ⟨c, hle a c h, subset_rfl⟩)
      fun h => ⟨a, subset_rfl, hle c a h⟩) hne hc fun a => (hc a).isClosed
  refine ⟨v, fun a => ?_⟩
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · exact Set.mem_iInter.1 hv (.mk0 a ha)

end IsTate

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

variable (ℓ Ω) in
theorem exists_character : ∃ ψ : ℚ_[ℓ] →+ Additive Ωˣ, ∀ x, ψ x = 0 ↔ ‖x‖ ≤ 1 := by
  have hℓ : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _
  let : DivisibleBy (Additive Ωˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn u => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u.toMul.1 (Nat.pos_of_ne_zero hn)
    exact ⟨.ofMul (.mk0 z (ne_zero_pow hn (hz ▸ u.toMul.ne_zero))),
      Additive.toMul.injective (Units.ext hz)⟩
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive Ωˣ)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ωˣ, IsPrimitiveRoot ζ ℓ :=
    let ⟨_, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω ℓ
    ⟨_, h.isUnit_unit (NeZero.ne ℓ)⟩
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (Additive Ωˣ)).extension_property_addMonoidHom
    ((AddMonoidHom.mulLeft (ℓ : ℚ_[ℓ])⁻¹).comp PadicInt.Coe.ringHom.toAddMonoidHom)
    ((mul_right_injective₀ (inv_ne_zero hℓ)).comp Subtype.val_injective)
    ((AddChar.zmodChar ℓ hζ.pow_eq_one).toAddMonoidHom.comp PadicInt.toZMod.toAddMonoidHom)
  replace hψ (a : ℤ_[ℓ]) : ψ ((ℓ : ℚ_[ℓ])⁻¹ * a) = .ofMul (ζ ^ (PadicInt.toZMod a).val) :=
    DFunLike.congr_fun hψ a
  have h0 (a : ℤ_[ℓ]) : ψ a = 0 := by simpa [hℓ] using hψ (ℓ * a)
  refine ⟨ψ, fun x => ⟨fun hx => ?_, fun hx => h0 ⟨x, hx⟩⟩⟩
  by_contra hn
  have h1 : ψ (ℓ : ℚ_[ℓ])⁻¹ = 0 := eq_zero_of_norm_le
    (mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun a ha =>
      h0 ⟨a, mem_closedBall_zero_iff.1 ha⟩) hx
    (by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0).not.1 (by simpa using hn))
  exact hζ.ne_one (Fact.out : ℓ.Prime).one_lt (by simpa [h1, ZMod.val_one] using (hψ 1).symm)

variable (ℓ Ω) in
theorem exists_isTate : ∃ ψ : ℚ_[ℓ] →+ Additive Ωˣ, IsTate ℓ ψ := by
  obtain ⟨ψ, hψ⟩ := exists_character ℓ Ω
  refine ⟨ψ, hψ, fun u n hu => ?_⟩
  have key (m : ℕ) : (ψ ((ℓ : ℚ_[ℓ]) ^ n)⁻¹).toMul ^ m = 1 ↔ ℓ ^ n ∣ m := by
    rw [← toMul_nsmul, ← map_nsmul, toMul_eq_one, hψ, nsmul_eq_mul, ← div_eq_mul_inv, norm_div,
      div_le_one (norm_pos_iff.2 (pow_ne_zero n (NeZero.ne _))), Padic.norm_p_pow]
    exact_mod_cast Padic.norm_int_le_pow_iff_dvd (p := ℓ) m n
  obtain ⟨m, -, hm⟩ := (IsPrimitiveRoot.mk ((key _).2 dvd_rfl) fun m => (key m).1)
    |>.eq_pow_of_mem_rootsOfUnity (ξ := u.toMul) (congrArg Additive.toMul hu)
  exact ⟨m • ((ℓ : ℚ_[ℓ]) ^ n)⁻¹, by rw [map_nsmul]; exact Additive.toMul.injective hm⟩

theorem IsTate.map_eq {ψ : ℚ_[ℓ] →+ Additive Ωˣ} (h : IsTate ℓ ψ) (s : Ω ≃+* Ω) (x : ℚ_[ℓ]) :
    s (ψ x).toMul.1 = (ψ (((cyclotomicCharacter Ω ℓ s : ℤ_[ℓ]) : ℚ_[ℓ]) * x)).toMul.1 := by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero h.eventually x
  rw [cyclotomicCharacter.spec ℓ (n := n) s _ (congrArg (·.toMul.1) hn),
    ← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul]
  generalize (cyclotomicCharacter Ω ℓ s : ℤ_[ℓ]) = a
  have ha : ((PadicInt.toZModPow n a).val : ℤ_[ℓ]) - a ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← Padic.norm_p_pow] at ha
  rw [← map_nsmul, h.ker, nsmul_eq_mul, norm_mul, Nat.cast_pow] at hn
  congr 2
  rw [h.eq_iff, nsmul_eq_mul, ← sub_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg x)).trans hn

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
