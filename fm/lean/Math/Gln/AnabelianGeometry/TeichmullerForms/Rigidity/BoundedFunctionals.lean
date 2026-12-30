import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open MeasureTheory

variable {g : ℕ} {P : ProfiniteGrp.{0}} {k : ℕ} {Λ Λ' : Functional g P k}

section place
variable {𝕜 : Type} [NormedField 𝕜] {ι : Qbar →+* 𝕜} {c c' : ℝ}

theorem normLE_mono (h : Λ.NormLE ι c) (hc : c ≤ c') : Λ.NormLE ι c' :=
  fun f => (h f).trans (by gcongr)

theorem normLE_add (h : Λ.NormLE ι c) (h' : Λ'.NormLE ι c) : (Λ + Λ').NormLE ι (2 * c) := fun f => by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc, two_mul, LinearMap.add_apply,
    map_add]
  exact enorm_add_le_of_le (h f) (h' f)

theorem normLE_add_of_isUltrametricDist [IsUltrametricDist 𝕜] (h : Λ.NormLE ι c)
    (h' : Λ'.NormLE ι c) : (Λ + Λ').NormLE ι c := fun f => by
  rw [LinearMap.add_apply, map_add]
  exact (ENNReal.coe_le_coe.2 (IsUltrametricDist.nnnorm_add_le_max _ _)).trans (max_le (h f) (h' f))

theorem normLE_smul (h : Λ.NormLE ι c) {a : Qbar} (ha : ‖ι a‖ ≤ c') : (a • Λ).NormLE ι (c' * c) := by
  intro f
  rw [LinearMap.smul_apply, smul_eq_mul, map_mul, enorm_mul,
    ENNReal.ofReal_mul ((norm_nonneg _).trans ha), mul_assoc, ← ofReal_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal ha) (h f)

theorem exists_localHeightLE [IsAlgClosed 𝕜] [CharZero 𝕜] (h : ∀ ι : Qbar →+* 𝕜, Λ.NormLE ι c) :
    ∃ ι : Qbar →+* 𝕜, Λ.LocalHeightLE ι (Real.log (max c 1)) := by
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  let := borel (AnabelianReciprocityLaw.GaloisGroup ℚ)
  have : BorelSpace (AnabelianReciprocityLaw.GaloisGroup ℚ) := ⟨rfl⟩
  have : CompactSpace (AnabelianReciprocityLaw.GaloisGroup ℚ) := inferInstanceAs (CompactSpace (Qbar ≃ₐ[ℚ] Qbar))
  have : IsProbabilityMeasure (.haarMeasure ⊤ : Measure (AnabelianReciprocityLaw.GaloisGroup ℚ)) := ⟨Measure.haarMeasure_self⟩
  exact ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] 𝕜), .haarMeasure ⊤, fun _ => Real.log (max c 1), this,
    inferInstance, fun _ => Real.log_nonneg (le_max_right c 1), integrable_const _, by simp,
    .of_forall fun _ => normLE_mono (h _) ((le_max_left c 1).trans (Real.le_exp_log _))⟩

end place

theorem exists_bound_at_places (a : Qbar) : ∃ (c : ℝ) (S : Finset ℕ), (∀ ι : Qbar →+* ℂ, ‖ι a‖ ≤ c) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), ‖ι a‖ ≤ c ∧ (ℓ ∉ S → ‖ι a‖ ≤ 1) := by
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  have ha : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic a)
  obtain ⟨n, hn, hna⟩ := ha.exists_integral_multiple
  obtain ⟨f, hf, hfa⟩ := ha
  obtain ⟨c, hc⟩ := (f.rootSet_finite ℂ).isBounded.exists_norm_le
  refine ⟨max c n.natAbs, n.natAbs.divisors, fun ι => le_max_of_le_left <| hc _ <|
    Polynomial.mem_rootSet.2 ⟨hf, (f.aeval_algHom_apply ι.toIntAlgHom a).trans (by simp [hfa])⟩,
    fun ℓ _ ι => ?_⟩
  have h : ‖ι (n • a)‖ ≤ 1 := (Valuation.integer.integers (NormedField.valuation (K := ℂ_[ℓ]))).mem_of_integral
    (hna.map_of_comp_eq (Int.castRingHom _) ι (RingHom.ext_int _ _))
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  replace h : ‖ι a‖ ≤ ℓ ^ padicValNat ℓ n.natAbs := by
    rwa [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ_[ℓ], norm_smul, Padic.norm_eq_zpow_neg_valuation (by simpa),
      Padic.valuation_intCast, zpow_neg, zpow_natCast, inv_mul_le_one₀ (by positivity)] at h
  refine ⟨h.trans (le_max_of_le_right ?_), fun hS => ?_⟩
  · exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hn) pow_padicValNat_dvd
  · rwa [padicValNat.eq_zero_of_not_dvd (by simpa [hn] using hS), pow_zero] at h

theorem isBounded_iff : Λ.IsBounded ↔ ∃ (c : ℝ) (S : Finset ℕ), (∀ ι : Qbar →+* ℂ, Λ.NormLE ι c) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), Λ.NormLE ι c ∧ (ℓ ∉ S → Λ.NormLE ι 1) := by
  constructor <;> rintro ⟨c, S, h, hS⟩
  · exact ⟨max c 1, S, fun ι => normLE_mono (h ι) (by simp), fun ℓ _ ι =>
      ⟨normLE_mono (hS ℓ ι) (by split_ifs <;> simp), fun hℓ => by simpa [hℓ] using hS ℓ ι⟩⟩
  · refine ⟨c, S, h, fun ℓ _ ι => ?_⟩
    split_ifs with hℓ
    exacts [(hS ℓ ι).1, (hS ℓ ι).2 hℓ]

variable (g P k) in
def boundedDual : Submodule Qbar (Functional g P k) where
  carrier := {Λ | Λ.IsBounded}
  zero_mem' := ⟨0, ∅, by simp [Functional.NormLE], by simp [Functional.NormLE]⟩
  add_mem' {Λ Λ'} h h' := by
    obtain ⟨c, S, h, hS⟩ := isBounded_iff.1 h
    obtain ⟨c', S', h', hS'⟩ := isBounded_iff.1 h'
    have add {𝕜 : Type} [NormedField 𝕜] {ι : Qbar →+* 𝕜} (h : Λ.NormLE ι c) (h' : Λ'.NormLE ι c') :=
      normLE_add (normLE_mono h (le_max_left c c')) (normLE_mono h' (le_max_right c c'))
    refine isBounded_iff.2 ⟨_, S ∪ S', fun ι => add (h ι) (h' ι),
      fun ℓ _ ι => ⟨add (hS ℓ ι).1 (hS' ℓ ι).1, fun hℓ => ?_⟩⟩
    rw [Finset.notMem_union] at hℓ
    exact normLE_add_of_isUltrametricDist ((hS ℓ ι).2 hℓ.1) ((hS' ℓ ι).2 hℓ.2)
  smul_mem' a Λ h := by
    obtain ⟨c, S, h, hS⟩ := isBounded_iff.1 h
    obtain ⟨c', S', h', hS'⟩ := exists_bound_at_places a
    refine isBounded_iff.2 ⟨_, S ∪ S', fun ι => normLE_smul (h ι) (h' ι),
      fun ℓ _ ι => ⟨normLE_smul (hS ℓ ι).1 (hS' ℓ ι).1, fun hℓ => ?_⟩⟩
    rw [Finset.notMem_union] at hℓ
    simpa using normLE_smul ((hS ℓ ι).2 hℓ.1) ((hS' ℓ ι).2 hℓ.2)

theorem hasFiniteHeight_of_isBounded (h : Λ.IsBounded) : Λ.HasFiniteHeight := by
  obtain ⟨c, S, h, hS⟩ := h
  exact ⟨(exists_localHeightLE h).imp fun _ h => ⟨_, h⟩, fun ℓ => Real.log (max (if ℓ ∈ S then c else 1) 1),
    summable_of_ne_finset_zero (s := S) fun ℓ hℓ => by simp [hℓ], fun ℓ _ => exists_localHeightLE (hS ℓ)⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity
