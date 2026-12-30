import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.ArtinSchreierExistence
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.RamificationIndex
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Different
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Derivations
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations Different₂ SeparableExtension RamificationIndexFormula
theorem df_of_e1_of_di_of_dd (h1 : E1) (hI : FieldOfCoverExists) (hD : DD) : DifferentInCovers := by
  intro l p _ ka K _ _ _ hB H s hH hs
  have E : LocalFrobeniusFacts p K := fun H hH => (h1 l p ka K hB H hH).2
  have L := lk hI hB
  have A := ak hI hB E
  obtain ⟨d, Ld, hd⟩ := der hI hB hD hs
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have := Fact.mk hp
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have lb : ∀ t, IsLeibnizOnSeparable ((AddMonoidHom.mulRight (d t)⁻¹).comp d) := fun t x y a b => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, Ld x y a b]; ring
  have dd : ∀ H, IsOpenGaloisSubgroup₂ H → ∀ t, IsUniformizerFixedBy H s t → ∀ y n, ProductFormulaTraceTheory.IsSeparableFixedBy H y → (IsOrderOfDifferential H y s n ↔ s.valuation (d y / d t) = s.valuation t ^ n) := fun H hH t ht y n hy => by
    refine ⟨fun h => (div_eq_mul_inv (d y) _).symm ▸ h t _ ht (lb t) (mul_inv_cancel₀ (hd H hH t ht).1), fun h τ δ hτ a b => ?_⟩
    have := dd0 L hH hs ht τ δ hτ a b
    rw [((hd H hH τ hτ).2 _ ht.1).2 δ a b, zpow_zero] at this
    rw [((hd H hH τ hτ).2 _ hy).2 δ a b, ← div_mul_div_cancel₀ (hd H hH t ht).1, map_mul, this, mul_one, h, valuation_eq_of_uf ht hτ]
  refine ⟨(A H hH).1 s hs, fun U hl e hU he => ?_⟩
  have hv : ∀ t t', IsUniformizerFixedBy H s t → IsUniformizerFixedBy U s t' → s.valuation t = s.valuation t' ^ e := fun t t' ht ht' => by
    obtain ⟨τ, hτ⟩ := (A _ (core hU)).1 s hs
    rw [idx L A E (core hU) (U.normalCore_le.trans hl) hs ht hτ, idx L A E (core hU) U.normalCore_le hs ht' hτ, ← pow_mul]
    congr 1
    refine mul_right_cancel₀ (E H hH s hs).2.2.1 ?_
    rw [← ramificationIdx_eq_relIndex_mul (U.normalCore_le.trans hl), mul_assoc, ← he, ← ramificationIdx_eq_relIndex_mul U.normalCore_le]
  obtain ⟨t, ht⟩ := (A H hH).1 s hs
  obtain ⟨τ, hτ⟩ := (A U hU).1 s hs
  obtain ⟨h0, c1, c2⟩ := (L U hU).2 s hs τ hτ
  have an := zpow_right_strictAnti₀ h0 hτ.2.1
  have n1 := (hd H hH t ht).1
  have n2 := (hd U hU τ hτ).1
  have hi : ∀ u, ProductFormulaTraceTheory.IsSeparableFixedBy U u → s.valuation u ≤ 1 → s.valuation (d u / d τ) ≤ 1 := fun u a b => (s.valuation_le_one_iff _).2
    ((div_eq_mul_inv (d u) _).symm ▸ c2 _ (lb τ) (mul_inv_cancel₀ n2) u a ((s.valuation_le_one_iff _).1 b))
  obtain ⟨k, hk⟩ := c1 _ ((hd U hU τ hτ).2 _ (fixedBy_of_le hl ht.1)).1 (div_ne_zero n1 n2)
  have k0 : 0 ≤ k := an.le_iff_ge.1 (by simpa only [← hk, zpow_zero] using hi t (fixedBy_of_le hl ht.1) ht.2.1.le)
  lift k to ℕ using k0
  refine ⟨k, fun y n n' hy h => ?_, fun hw => ?_, hv⟩
  · rw [dd H hH t ht y n hy, hv t τ ht hτ] at h
    rw [dd U hU τ hτ y n' (fixedBy_of_le hl hy), ← div_mul_div_cancel₀ n1, map_mul, h, hk, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ h0.ne', eq_comm]
    exact an.injective.eq_iff
  · have hp' := tame E hH hU hs hw
    rw [mul_right_cancel₀ (E H hH s hs).2.2.1 ((ramificationIdx_eq_relIndex_mul hl).symm.trans he)] at hp'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := e) (by rintro rfl; exact hp' (dvd_zero _))
    have τ0 : τ ≠ 0 := by simpa using h0.ne'
    have hτ' : ∀ n : ℕ, ProductFormulaTraceTheory.IsSeparableFixedBy U (τ ^ n) := fun n => (fx _).2 (pow_mem ((fx _).1 hτ.1) n)
    have hw : ∀ n : ℕ, d (τ ^ (n + 1)) = (n + 1 : ℕ) * τ ^ n * d τ := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Ld _ _ (fixedBy_of_le bot_le (hτ' _)) (fixedBy_of_le bot_le hτ.1), ih]; push_cast; ring
    have hu : ProductFormulaTraceTheory.IsSeparableFixedBy U (t / τ ^ (m + 1)) := (fx _).2 (div_mem ((fx _).1 (fixedBy_of_le hl ht.1)) ((fx _).1 (hτ' _)))
    have v : s.valuation (t / τ ^ (m + 1)) = 1 := by rw [map_div₀, hv t τ ht hτ, map_pow, div_self (pow_pos h0 _).ne']
    have := Ld _ _ (fixedBy_of_le bot_le hu) (fixedBy_of_le bot_le (hτ' (m + 1)))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ τ0), hw] at this
    have v' : s.valuation ((m + 1 : ℕ) : Cl K) = 1 := by
      have := (CharP.natCast_eq_natCast (Cl K) p).2 (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp).2 hp').symm)
      refine (pow_eq_one_iff.1 ?_).resolve_right (Nat.totient_pos.2 hp.pos).ne'
      rw [← map_pow, ← Nat.cast_pow, this, Nat.cast_one, map_one]
    have v2 : s.valuation (t / τ ^ (m + 1) * ((m + 1 : ℕ) * τ ^ m)) = s.valuation τ ^ m := by rw [map_mul, map_mul, v, v', map_pow, one_mul, one_mul]
    rw [this, add_div, mul_div_assoc, mul_div_cancel_right₀ _ n2, mul_div_assoc, Valuation.map_add_eq_of_lt_left, v2, ← zpow_natCast] at hk
    · have := an.injective hk
      omega
    · rw [v2, map_mul, map_pow]
      exact (mul_le_of_le_one_right' (hi _ hu v.le)).trans_lt (pow_lt_pow_right_of_lt_one₀ h0 hτ.2.1 (Nat.lt_succ_self m))
theorem differentImplication_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DifferentImplication := fun a b c => ⟨df_of_e1_of_di_of_dd a b c, ArtinSchreierExistence₃.has c⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
