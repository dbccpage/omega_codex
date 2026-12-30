import Gln.ForMathlib.NumberTheory.RayClassFields.Defs
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Chebotarev
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayClassGroup
import Gln.ForMathlib.NumberTheory.NumberField.Ideals
import Gln.ForMathlib.NumberTheory.HeckeCharacters.TotallyPositive.Residues

open NumberField ClassFieldTheory AlgebraicNumberTheory

namespace Science.RayClassFields

variable {K : Type} [Field K] [NumberField K]

theorem ofIdeal_mem_coprimeIdeals_iff {m I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ofIdeal I ∈ coprimeIdeals m ↔ IsCoprime I m := by
  rw [mem_coprimeIdeals]
  constructor
  · intro h
    by_contra hc
    rw [Ideal.isCoprime_iff_sup_eq] at hc
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hc
    have hM0 : M ≠ ⊥ := fun h0 => hI (le_bot_iff.1 (h0 ▸ le_sup_left.trans hle))
    let v : NonzeroPrime K := ⟨M, hM.isPrime, hM0⟩
    have h1 := h v (Ideal.dvd_iff_le.2 (le_sup_right.trans hle))
    rw [ord_ofIdeal hI] at h1
    have h2 := multiplicity_asIdeal_pos (v := v) hI (Ideal.dvd_iff_le.2 (le_sup_left.trans hle))
    omega
  · intro h v hv
    rw [ord_ofIdeal hI, multiplicity_asIdeal_eq_zero fun hd => v.prime.not_isUnit (h.isUnit_of_dvd' hd hv)]
    rfl

private theorem eq_of_ofIdeal_eq {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : ofIdeal I = ofIdeal J) :
    I = J := by
  have h1 := coe_toFractionalIdeal_ofIdeal hI
  rw [h, coe_toFractionalIdeal_ofIdeal hJ] at h1
  exact (FractionalIdeal.coeIdeal_inj.1 h1).symm

theorem inv_mul_mem_rayIdeals_iff {m I J : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    (ofIdeal I)⁻¹ * ofIdeal J ∈ rayIdeals m ↔
      ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime (Ideal.span {a}) m ∧ IsCoprime (Ideal.span {b}) m ∧
        a - b ∈ m ∧ (∀ τ : K →+* ℝ, 0 < τ a * τ b) ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  have hsp : ∀ {a : 𝓞 K}, a ≠ 0 → Ideal.span {a} ≠ ⊥ := fun ha => by simpa using ha
  have hc : ∀ {a : 𝓞 K}, a ≠ 0 → (a : K) ≠ 0 := fun ha => RingOfIntegers.coe_ne_zero_iff.2 ha
  constructor
  · intro h
    obtain ⟨x, hx, hd⟩ := (mem_rayIdeals m hm _).1 h
    obtain ⟨b, a, ⟨hb0, hb1, hbp⟩, ⟨ha0, ha1, hap⟩, hba⟩ := exists_mul_eq_of_mem_rayElements hm hx
    refine ⟨a, b, ha0, hb0, isCoprime_span_of_sub_one_mem ha1, isCoprime_span_of_sub_one_mem hb1,
      by simpa using m.sub_mem ha1 hb1, fun τ => mul_pos (hap τ) (hbp τ), ?_⟩
    refine eq_of_ofIdeal_eq (mul_ne_zero (hsp ha0) hI) (mul_ne_zero (hsp hb0) hJ) ?_
    rw [ofIdeal_mul (hsp ha0) hI, ofIdeal_mul (hsp hb0) hJ, ofIdeal_span_singleton ha0,
      ofIdeal_span_singleton hb0, ← hba, principalIdeal_mul _ _ (hc hb0) x.ne_zero, ← hd, mul_assoc,
      mul_comm _ (ofIdeal I), mul_inv_cancel_left]
  · rintro ⟨a, b, ha0, hb0, -, hb, hab, hs, he⟩
    obtain ⟨c, hc0, hbc⟩ : ∃ c : 𝓞 K, c ≠ 0 ∧ b * c - 1 ∈ m := by
      obtain ⟨c, hc⟩ := isCoprime_span_iff_exists_mul_sub_one_mem.1 hb
      rcases eq_or_ne c 0 with rfl | h0
      · have : m = ⊤ := (Ideal.eq_top_iff_one m).2 (by simpa using hc)
        exact ⟨1, one_ne_zero, this ▸ Submodule.mem_top⟩
      · exact ⟨c, h0, hc⟩
    have hac : a * c - 1 ∈ m := by
      have := m.add_mem (m.mul_mem_right c hab) hbc
      rwa [show (a - b) * c + (b * c - 1) = a * c - 1 by ring] at this
    have hmul : ∀ {x y : 𝓞 K}, x - 1 ∈ m → y - 1 ∈ m → x * y - 1 ∈ m := fun {x y} hx hy => by
      have := m.add_mem (m.mul_mem_right y hx) hy
      rwa [show (x - 1) * y + (y - 1) = x * y - 1 by ring] at this
    have hτ : ∀ (τ : K →+* ℝ) {x : 𝓞 K}, x ≠ 0 → 0 < τ x * τ x := fun τ x hx =>
      mul_self_pos.2 ((map_ne_zero τ).2 (hc hx))
    have h1 := principalIdeal_coe_mem_rayIdeals
      (mul_ne_zero (mul_ne_zero ha0 hc0) (mul_ne_zero hb0 hc0)) (hmul hac hbc) fun τ => by
        have := mul_pos (hs τ) (hτ τ hc0)
        push_cast
        simp only [map_mul]
        linarith
    have h2 := principalIdeal_coe_mem_rayIdeals
      (mul_ne_zero (mul_ne_zero hb0 hc0) (mul_ne_zero hb0 hc0)) (hmul hbc hbc) fun τ => by
        have := hτ τ (mul_ne_zero hb0 hc0)
        push_cast at this ⊢
        rwa [map_mul]
    have h3 := congrArg ofIdeal he
    rw [ofIdeal_mul (hsp ha0) hI, ofIdeal_mul (hsp hb0) hJ, ofIdeal_span_singleton ha0,
      ofIdeal_span_singleton hb0] at h3
    convert mul_mem (inv_mem h2) h1 using 1
    push_cast
    simp only [principalIdeal_mul, hc ha0, hc hb0, hc hc0, ne_eq, not_false_eq_true, mul_ne_zero]
    have h4 : ofIdeal J = (principalIdeal (b : K))⁻¹ * (principalIdeal (a : K) * ofIdeal I) := by
      rw [h3, inv_mul_cancel_left]
    rw [h4]
    refine idealGroup_ext fun v => ?_
    simp only [ord_mul, ord_inv]
    ring

theorem ofIdeal_mem_rayIdeals_iff {m I : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hI : I ≠ ⊥) :
    ofIdeal I ∈ rayIdeals m ↔
      ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ IsTotallyPositive (a : K) ∧ I = Ideal.span {a} := by
  constructor
  · intro h
    obtain ⟨a, ha0, h1, h2, e⟩ := exists_principalIdeal_eq_of_mem_rayIdeals m hm 1 (ofIdeal I)
      (fun v => (ord_one v).ge) (isIntegralIdeal_ofExponents _) (by rwa [one_mul])
    refine ⟨a, ha0, h1, h2, eq_of_ofIdeal_eq hI (by simpa using ha0) ?_⟩
    rw [ofIdeal_span_singleton ha0, e, one_mul]
  · rintro ⟨a, ha0, h1, h2, rfl⟩
    rw [ofIdeal_span_singleton ha0]
    exact principalIdeal_coe_mem_rayIdeals ha0 h1 h2

theorem exists_sub_one_mem_neg_at {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (τ : K →+* ℝ) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ τ a < 0 ∧ ∀ τ' : K →+* ℝ, τ' ≠ τ → 0 < τ' a := by
  classical
  obtain ⟨x, hx, -, hs⟩ := exists_sub_mem_pow_and_signs ∅ 0 0 fun φ : K →+* ℝ => decide (φ ≠ τ)
  obtain ⟨a, ha, h1, hp⟩ := HeckeCharacters.exists_isTotallyPositive_mul hm 1 hx
  refine ⟨a, ha, h1, neg_of_mul_pos_left (map_mul τ _ _ ▸ hp τ) (le_of_lt (by simpa using hs τ)),
    fun φ h => pos_of_mul_pos_left (map_mul φ _ _ ▸ hp φ) (le_of_lt (by simpa [h] using hs φ))⟩

variable {H : Type} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]

theorem artinSymbol_span {a : 𝓞 K} (ha : a ≠ 0) :
    artinSymbol H (Ideal.span {a}) = artinMap H (principalIdeal (a : K)) := by
  rw [artinSymbol, ofIdeal_span_singleton ha]

theorem IsRayClassField.rayIdeals_le_ker {m : Ideal (𝓞 K)} (h : IsRayClassField m H) :
    rayIdeals m ≤ (artinMap H).ker := h.ker ▸ inf_le_left

variable (H) in
theorem exists_artinSymbol_eq {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (s : Gal(H/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ artinSymbol H I = s := by
  obtain ⟨v, hu, hv, hvm⟩ := exists_isFrobeniusAbove_of_eventually s (eventually_cofinite_not_asIdeal_dvd m hm)
  refine ⟨v.asIdeal, v.ne_bot, (isCoprime_asIdeal_iff_not_dvd v m).2 hvm, ?_⟩
  rw [artinSymbol, ofIdeal_asIdeal, artinMap_ofPrime, (isFrobeniusAbove_iff_frobeniusElement_eq v hu s).1 hv]

theorem algHom_artinMap {E : Type} [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    (j : E →ₐ[K] H) {m : Ideal (𝓞 K)} (hH : UnramifiedOutside H m)
    {d : IdealGroup K} (hd : d ∈ coprimeIdeals m) (x : E) :
    j (artinMap E d x) = artinMap H d (j x) := by
  let _ : Algebra E H := j.toRingHom.toAlgebra
  have : IsScalarTower K E H := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  rw [artinMap_eq_restrictNormalHom (L := E) m hH d hd]
  exact AlgEquiv.restrictNormal_commutes (artinMap H d) E x

theorem idealCharacter_of_pos {m I : Ideal (𝓞 K)} (χ : Gal(H/K) →* ℂˣ) (h0 : I ≠ ⊥)
    (h : IsCoprime I m) : idealCharacter m χ I = χ (artinSymbol H I) := if_pos ⟨h0, h⟩

theorem idealCharacter_of_neg {m I : Ideal (𝓞 K)} (χ : Gal(H/K) →* ℂˣ)
    (h : ¬ (I ≠ ⊥ ∧ IsCoprime I m)) : idealCharacter m χ I = 0 := if_neg h

end Science.RayClassFields
