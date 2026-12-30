import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.PrimePowerTorsionField
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.Trace

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem field_countable (L : Type) [Field L] [NumberField L] : Countable L :=
  Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm

theorem field_r_dvd {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) {γ} (e : X.r N γ = 1) : X.r M γ = 1 := by
  rw [← X.rep_castHom_compatible h hN, e]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem field_pow_le {C : ℝ} (hC : 1 ≤ C) {l l' a b N : ℕ} (hl : 2 ≤ l) (hl' : 2 ≤ l')
    (e : N = l ^ a * l' ^ b) (h2 : 2 ≤ N) :
    C ^ (2 * (a + b) + 3 + 1) ≤ Real.exp (12 * Real.log C * Real.log N) := by
  have h1 : 2 ^ (a + b) ≤ N := by
    rw [e, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left hl' _)
  have h3 : Real.log ((2 : ℝ) ^ (a + b)) ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have h4 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have h5 := Real.log_two_gt_d9
  rw [Real.log_pow] at h3
  have h6 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have h7 : ((2 * (a + b) + 3 + 1 : ℕ) : ℝ) ≤ 12 * Real.log N := by
    have : ((2 * (a + b) + 3 + 1 : ℕ) : ℝ) = 2 * ((a + b : ℕ) : ℝ) + 4 := by push_cast; ring
    rw [this]
    nlinarith
  have h8 := Real.log_nonneg hC
  rw [← Real.exp_log (x := C ^ _) (by positivity), Real.log_pow]
  apply Real.exp_le_exp.2
  nlinarith

theorem ThetaSystem₂.field [NumberField K] (T : ThetaSystem₂ X g ι) {l l' : ℕ} (hl : l.Prime) (hl' : l'.Prime) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a b N : ℕ, N = l ^ a * l' ^ b → 2 ≤ N →
      ∃ (L : IntermediateField K ℂ) (_ : NumberField L), IsGalois K L ∧
        (∀ τ : L ≃ₐ[K] L, ∃ γ : ℂ ≃ₐ[K] ℂ, ∀ x : L, γ x = τ x) ∧
        (∀ γ : ℂ ≃ₐ[K] ℂ, (∀ x : L, γ x = x) → X.r N γ = 1) ∧ ee (1 / N) ∈ L ∧
        (Module.finrank ℚ L : ℝ) ≤ Real.exp (C * Real.log N) ∧
        (∃ ω : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → 𝓞 L,
          LinearIndependent ℚ (fun b => (ω b : L)) ∧
            ∀ b (σ : L →+* ℂ), ‖σ (ω b)‖ ≤ Real.exp (C * Real.log N)) ∧
        ∀ x : ℂ, (∀ γ : ℂ ≃ₐ[K] ℂ, X.r (8 * N ^ 2) γ = 1 → γ x = x) → x ∈ L := by
  obtain ⟨C, hC, big⟩ := T.big_field (p := 2 * l * l')
    (mul_ne_zero (mul_ne_zero two_ne_zero hl.ne_zero) hl'.ne_zero)
  have hlog := Real.log_nonneg hC
  refine ⟨24 * Real.log C + 1, by linarith, fun a b N e h2 => ?_⟩
  have hN : N ≠ 0 := by omega
  have hN8 : 8 * N ^ 2 ≠ 0 := by positivity
  obtain ⟨L', fd', rk, sp, thr⟩ := big (2 * (a + b) + 3)
  have hb := field_pow_le hC hl.two_le hl'.two_le e h2
  have hlN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have dv : 8 * N ^ 2 ∣ (2 * l * l') ^ (2 * (a + b) + 3) :=
    ⟨2 ^ (2 * (a + b)) * l ^ (2 * b + 3) * l' ^ (2 * a + 3), by rw [e]; ring⟩
  haveI nf' : NumberField L' := NumberField.of_module_finite K L'
  haveI := field_countable L'
  haveI := field_countable K
  obtain ⟨L, mem⟩ : ∃ L : IntermediateField K ℂ, ∀ x, x ∈ L ↔
      ∀ γ : ℂ ≃ₐ[K] ℂ, X.r (8 * N ^ 2) γ = 1 → γ x = x :=
    ⟨IntermediateField.fixedField (X.r (8 * N ^ 2)).ker, fun x =>
      IntermediateField.mem_fixedField_iff _ x⟩
  have le : L ≤ L' := by
    intro x hx
    obtain ⟨y, rfl⟩ := fixed_mem (F := L') (x := x) fun γ =>
      (mem x).1 hx (γ.restrictScalars K) (field_r_dvd dv
        (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero hl.ne_zero) hl'.ne_zero))
        (thr _ fun z hz => γ.commutes ⟨z, hz⟩))
    exact y.2
  haveI fd : FiniteDimensional K L := FiniteDimensional.of_injective
    (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI nf : NumberField L := NumberField.of_module_finite K L
  haveI := field_countable L
  have stab : ∀ (γ : ℂ ≃ₐ[K] ℂ) x, x ∈ L → γ x ∈ L := by
    intro γ x hx
    refine (mem _).2 fun δ hδ => ?_
    have := (mem x).1 hx (γ⁻¹ * δ * γ) (by
      rw [map_mul, map_mul, hδ, mul_one, ← map_mul, inv_mul_cancel, map_one])
    have h3 := congrArg γ this
    simpa using h3
  refine ⟨L, nf, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => (mem x).2 hx⟩
  · apply IsGalois.of_fixedField_eq_bot
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    obtain ⟨y, hy⟩ := fixed_mem (F := K) (x := (x : ℂ)) fun γ => by
      let f : L →ₐ[K] L := ((γ : ℂ →ₐ[K] ℂ).comp L.val).codRestrict L.toSubalgebra
        fun z => stab γ z z.2
      have := hx (AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f))
        (Subgroup.mem_top _)
      exact congrArg Subtype.val this
    exact IntermediateField.mem_bot.2 ⟨y, Subtype.ext hy⟩
  · intro τ
    obtain ⟨σ, hσ⟩ := ext_hom (algebraMap L ℂ) ((algebraMap L ℂ).comp (τ : L →+* L))
    refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun k => ?_, fun x => hσ x⟩
    have := hσ (algebraMap K L k)
    rw [RingHom.comp_apply] at this
    have h2 : (τ : L →+* L) (algebraMap K L k) = algebraMap K L k := τ.commutes k
    rw [h2] at this
    exact this
  · intro γ h
    exact T.ker_of_fixed γ hN fun a i =>
      h ⟨_, (mem _).2 fun δ hδ => T.fixed_of_ker δ hN hδ _ i⟩
  · refine (mem _).2 fun γ h => ?_
    haveI : Fact (1 < N) := ⟨by omega⟩
    rw [X.χ_spec N hN, T.chi N hN γ (field_r_dvd ⟨8 * N, by ring⟩ hN8 h), ZMod.val_one, pow_one]
  · have h1 : Module.finrank ℚ L ≤ Module.finrank ℚ L' :=
      LinearMap.finrank_le_finrank_of_injective
        (f := ((IntermediateField.inclusion le).restrictScalars ℚ).toLinearMap)
        (IntermediateField.inclusion_injective le)
    refine le_trans (by exact_mod_cast h1) (rk.trans (hb.trans (Real.exp_le_exp.2 ?_)))
    nlinarith [mul_nonneg hlog hlN]
  · obtain ⟨ω, li, hω⟩ := small_of_span L L' le sp
    refine ⟨ω, li, fun b σ => (hω b σ).trans ?_⟩
    refine (mul_le_mul (rk.trans hb) hb (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith

end MumfordTateTateForms
