import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.TateAlgebra
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Frames

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi.Padic
open Rigidity
open scoped NNReal PowerSeries

theorem derivative_coe {𝕜 : Type} [Field 𝕜] (a : 𝕜⟦X⟧) :
    LaurentSeries.derivative 𝕜 (a : LaurentSeries 𝕜) = (PowerSeries.derivative a : 𝕜⟦X⟧) := by
  ext n
  rw [laurent_coeff_derivative]
  rcases le_or_gt 0 n with h | h
  · lift n to ℕ using h
    rw [← Nat.cast_succ, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
    simp [PowerSeries.coeff_derivative, mul_comm]
  · rcases (by omega : n = -1 ∨ n + 1 < 0) with h' | h' <;> simp [PowerSeries.coeff_coe, h, h']

variable {𝕜 : Type} [NormedField 𝕜] [IsUltrametricDist 𝕜] {r : ℝ≥0} (hr : 0 < r) (hr' : r < 1)

def toLaurent : tate 𝕜 r →+* LaurentSeries 𝕜 := (HahnSeries.ofPowerSeries ℤ 𝕜).comp (tate 𝕜 r).subtype

theorem toLaurent_injective : Function.Injective (toLaurent : tate 𝕜 r → _) :=
  HahnSeries.ofPowerSeries_injective.comp Subtype.val_injective

theorem toLaurent_C (c : 𝕜) : toLaurent (r := r) ⟨_, C_mem c⟩ = HahnSeries.C c := HahnSeries.ofPowerSeries_C c

theorem exists_derivative {y : LaurentSeries 𝕜} {a b : tate 𝕜 r} (h : y * toLaurent b = toLaurent a) :
    ∃ c, LaurentSeries.derivative 𝕜 y * toLaurent (b * b) = toLaurent c ∧
      gaussValuation hr c * r ≤ gaussValuation hr a * gaussValuation hr b := by
  have H (a : tate 𝕜 r) : ∃ a', LaurentSeries.derivative 𝕜 (toLaurent a) = toLaurent a' ∧
      gaussValuation hr a' * r ≤ gaussValuation hr a :=
    ⟨⟨_, derivative_mem hr a.2⟩, derivative_coe a.1, gauss_derivative_le a.2⟩
  obtain ⟨a', ha, ha'⟩ := H a
  obtain ⟨b', hb, hb'⟩ := H b
  refine ⟨b * a' - a * b', ?_, (le_div_iff₀ hr).1 (Valuation.map_sub_le _ ?_ ?_)⟩
  · rw [map_sub, map_mul, map_mul, map_mul, ← ha, ← hb, ← h, laurent_derivative_mul]; ring
  · rw [le_div_iff₀ hr, map_mul, mul_assoc, mul_comm]; gcongr
  · rw [le_div_iff₀ hr, map_mul, mul_assoc]; gcongr

def localRing (𝔪 : Ideal (tate 𝕜 r)) [𝔪.IsPrime] : Subring (LaurentSeries 𝕜) where
  carrier := {y | ∃ a : tate 𝕜 r, ∃ b ∈ 𝔪.primeCompl, y * toLaurent b = toLaurent a}
  zero_mem' := ⟨0, 1, one_mem _, by simp⟩
  one_mem' := ⟨1, 1, one_mem _, by simp⟩
  neg_mem' := fun ⟨a, b, hb, h⟩ => ⟨-a, b, hb, by simp [h]⟩
  add_mem' := fun ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩ =>
    ⟨a * b' + a' * b, _, mul_mem hb hb', by simp only [map_add, map_mul, ← h, ← h']; ring⟩
  mul_mem' := fun ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩ =>
    ⟨a * a', _, mul_mem hb hb', by simp only [map_mul, ← h, ← h']; ring⟩

variable {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* 𝕜} {φ : Arc F ι} (hφ : φ.IsDisc)
include hr hr' hφ

theorem exists_fraction (f : F) : ∃ a b : tate 𝕜 r, b ≠ 0 ∧ φ.1 f * toLaurent b = toLaurent a := by
  obtain ⟨a, b, ha, hb, h0, h⟩ := hφ f
  exact ⟨⟨a, (a.isRestricted_iff' r).2 (ha r ⟨hr, hr'⟩)⟩, ⟨b, (b.isRestricted_iff' r).2 (hb r ⟨hr, hr'⟩)⟩,
    fun h => h0 (congrArg Subtype.val h), h⟩

variable [CompleteSpace 𝕜] [IsFunctionField Qbar F] {x : F}

theorem exists_place (𝔪 : Ideal (tate 𝕜 r)) [𝔪.IsPrime] :
    ∃ v : Place Qbar F, ∀ f ∈ v.ring, φ.1 f ∈ localRing 𝔪 := by
  have := isPrincipalIdealRing_tate (𝕜 := 𝕜) hr
  have H (f : F) : φ.1 f ∈ localRing 𝔪 ∨ φ.1 f⁻¹ ∈ localRing 𝔪 := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    obtain ⟨a, b, h0, h⟩ := exists_fraction hr hr' hφ f
    obtain ⟨a, b, c, hab, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b h0
    rw [map_mul, map_mul, mul_left_comm] at h
    replace h := mul_left_cancel₀ ((map_ne_zero_iff _ toLaurent_injective).2 (left_ne_zero_of_mul h0)) h
    by_cases hb : b ∈ 𝔪
    · obtain ⟨u, v, huv⟩ := hab.isCoprime
      exact .inr ⟨b, a, fun ha => 𝔪.one_notMem (huv ▸ add_mem (𝔪.mul_mem_left _ ha) (𝔪.mul_mem_left _ hb)),
        by simp [← h, hf]⟩
    · exact .inl ⟨a, b, hb, h⟩
  let V : ValuationSubring F := ⟨(localRing 𝔪).comap φ.1, H⟩
  by_cases h : V = ⊤
  · exact ⟨Classical.arbitrary _, fun f _ => show f ∈ V from h ▸ ValuationSubring.mem_top f⟩
  · exact ⟨⟨V, h, fun c => ⟨⟨_, C_mem (ι c)⟩, 1, one_mem _, by rw [toLaurent_C, φ.2, map_one, mul_one]⟩⟩,
      fun _ h => h⟩

theorem exists_differential_eq (hx : Transcendental Qbar x) {m : ℕ} {u : F}
    (hu : u ∈ sections (m • canonicalDivisor Qbar x)) : ∃ a : tate 𝕜 r, differential ι m u x φ = toLaurent a := by
  let J : Ideal (tate 𝕜 r) :=
    { carrier := {b | ∃ a : tate 𝕜 r, differential ι m u x φ * toLaurent b = toLaurent a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, h⟩ ⟨a', h'⟩ => ⟨a + a', by simp [mul_add, h, h']⟩
      smul_mem' := fun c b ⟨a, h⟩ => ⟨c * a, by simp [← h, mul_left_comm]⟩ }
  suffices h : J = ⊤ from (J.eq_top_iff_one.1 h).imp fun a h => by simpa using h
  by_contra hJ
  obtain ⟨𝔪, _, h𝔪⟩ := J.exists_le_maximal hJ
  obtain ⟨v, hv⟩ := exists_place hr hr' hφ 𝔪
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  obtain ⟨a, b, hb, h⟩ := hv t (v.ord_nonneg_iff.1 (by omega))
  obtain ⟨c, hc, -⟩ := exists_derivative hr h
  obtain ⟨a', b', hb', h'⟩ : differential ι m u x φ ∈ localRing 𝔪 := by
    rw [differential_eq ι m (v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero))]
    exact mul_mem (hv _ ((mem_sections_smul_canonicalDivisor hx).1 hu v t ht))
      ((localRing 𝔪).pow_mem ⟨c, _, mul_mem hb hb, hc⟩ m)
  exact hb' (h𝔪 ⟨a', h'⟩)

theorem exists_valuation (hx : Transcendental Qbar x) : ∃ (w : Valuation F ℝ≥0) (ε : ℝ≥0),
    (∀ c, w (algebraMap Qbar F c) = ‖ι c‖₊) ∧ (∀ f, w (derivative Qbar x f) * ε ≤ w f) ∧
      ∀ m : ℕ, ∀ u ∈ sections (m • canonicalDivisor Qbar x),
        ‖(differential ι m u x φ).coeff 0‖₊ * r ^ m ≤ w u * ε ^ m := by
  let M := FractionRing (tate 𝕜 r)
  have pos {b : tate 𝕜 r} (hb : b ≠ 0) : 0 < gaussValuation hr b := gauss_pos hr b.2 (by simpa)
  obtain ⟨v, hv⟩ : ∃ v : Valuation M ℝ≥0, ∀ a, v (algebraMap _ M a) = gaussValuation (𝕜 := 𝕜) hr a :=
    ⟨_, (gaussValuation hr).extendToLocalization_apply_map_apply (S := nonZeroDivisors _)
      (fun b hb => (pos (nonZeroDivisors.ne_zero hb)).ne') M⟩
  obtain ⟨e, he⟩ : ∃ e : M →+* LaurentSeries 𝕜, ∀ a : tate 𝕜 r, e (algebraMap _ M a) = toLaurent a :=
    ⟨_, IsFractionRing.lift_algebraMap toLaurent_injective⟩
  have mem {y} {a b : tate 𝕜 r} (hb : b ≠ 0) (h : y * toLaurent b = toLaurent a) : ∃ z, e z = y :=
    ⟨algebraMap _ M a / algebraMap _ M b, by
      rw [map_div₀, he, he, ← h, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ toLaurent_injective).2 hb)]⟩
  have val {z} {a b : tate 𝕜 r} (h : e z * toLaurent b = toLaurent a) :
      v z * gaussValuation hr b = gaussValuation hr a := by
    rw [← he, ← he, ← map_mul] at h
    rw [← hv, ← hv, ← map_mul, e.injective h]
  choose a b hb h using exists_fraction hr hr' hφ
  choose c hc hc' using fun f => exists_derivative hr (h f)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : F →+* M, ∀ f, e (Φ f) = φ.1 f :=
    ⟨e.rangeRestrictFieldEquiv.symm.toRingHom.comp (φ.1.codRestrict e.fieldRange fun f => mem (hb f) (h f)),
      fun f => e.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  obtain ⟨δ, hδ⟩ := mem (mul_ne_zero (hb x) (hb x)) (hc x)
  refine ⟨v.comap Φ, v δ * r, fun k => ?_, fun f => ?_, fun m u hu => ?_⟩
  · rw [← gauss_C (r := r), Valuation.comap_apply, show Φ (algebraMap Qbar F k) =
      algebraMap (tate 𝕜 r) M ⟨_, C_mem (ι k)⟩ from e.injective (by rw [hΦ, he, φ.2, toLaurent_C])]
    exact hv _
  · specialize h f
    specialize hc f
    specialize hc' f
    rw [← hΦ] at h
    rw [laurent_derivative_map φ.1 φ.2 hx, ← hδ, ← hΦ, ← map_mul] at hc
    rw [← val h, ← val hc, map_mul, map_mul] at hc'
    refine le_of_mul_le_mul_right ?_ (mul_pos (pos (hb f)) (pos (hb f)))
    simp only [Valuation.comap_apply]
    convert hc' using 1 <;> ring
  · obtain ⟨p, hp⟩ := exists_differential_eq hr hr' hφ hx hu
    have : Φ u * δ ^ m = algebraMap _ M p := e.injective (by rw [map_mul, map_pow, hΦ, hδ, he, ← hp]; rfl)
    rw [mul_pow, ← mul_assoc, Valuation.comap_apply, ← map_pow, ← map_mul, this, hv, hp]
    gcongr ?_ * _
    exact le_trans (by simp [term, toLaurent, PowerSeries.coeff_coe]) (term_le_gauss p.2 0)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi.Padic
