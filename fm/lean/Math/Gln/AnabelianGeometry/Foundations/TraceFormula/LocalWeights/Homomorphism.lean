import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem pow_dvd_of_wittVector_pow_dvd_natCast (j t : ℕ) (h : (p : WittVector p k) ^ j ∣ t) : p ^ j ∣ t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have h1 := map_dvd WittVector.constantCoeff h
    rw [map_pow, map_natCast, map_natCast, CharP.cast_eq_zero, zero_pow j.succ_ne_zero, zero_dvd_iff, CharP.cast_eq_zero_iff k p] at h1
    obtain ⟨u, rfl⟩ := h1
    rw [pow_succ', Nat.cast_mul, mul_dvd_mul_iff_left (WittVector.p_nonzero p k)] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u h)

theorem exists_nat_congr_of_witt_frobenius_fixed [PerfectRing k p] (j : ℕ) (w : WittVector p k) (h : WittVector.frobenius w = w) : ∃ t : ℕ, (p : WittVector p k) ^ j ∣ w - t := by
  induction j generalizing w with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    have h1 : w.coeff 0 ^ p = w.coeff 0 := by rw [← WittVector.coeff_frobenius_charP, h]
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self k p).2 h1)
    have h2 : (((n : ZMod p).val : ℕ) : k) = w.coeff 0 := by
      rw [ZMod.natCast_val, ZMod.cast_intCast dvd_rfl, hn]
    have h3 : w - ((n : ZMod p).val : ℕ) ∈ Ideal.span {(p : WittVector p k)} := by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← WittVector.constantCoeff_apply, map_sub, map_natCast, h2]; simp
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.1 h3
    have h4 := congrArg WittVector.frobenius hv
    rw [map_sub, map_natCast, h, hv, map_mul, map_natCast] at h4
    obtain ⟨t, u, hu⟩ := ih v (mul_left_cancel₀ (WittVector.p_nonzero p k) h4).symm
    exact ⟨(n : ZMod p).val + p * t, u, by push_cast; linear_combination hv + p * hu⟩

theorem exists_addHom_wittVector_zmod_map_one (j : ℕ) : ∃ φ : WittVector p k →+ ZMod (p ^ j), φ 1 = 1 := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k) ^ j}
  have hc : CharP (WittVector p k ⧸ I) (p ^ j) := ⟨fun t => by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨pow_dvd_of_wittVector_pow_dvd_natCast j t, fun h => by exact_mod_cast Nat.cast_dvd_cast (α := WittVector p k) h⟩⟩
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (ZMod.castHom dvd_rfl (WittVector p k ⧸ I)).toAddMonoidHom (ZMod.castHom_injective _) (ZMod.toAddCircle (N := p ^ j))
  have h1 : ∀ z, ∃ m : ZMod (p ^ j), ZMod.toAddCircle m = ψ z := fun z => by
    have : (p ^ j) • ψ z = 0 := by rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos _)).1 this
    exact ⟨m, by rw [ZMod.toAddCircle_natCast, ← hm, mul_one]⟩
  choose m hm using h1
  refine ⟨AddMonoidHom.mk' (fun w => m (Ideal.Quotient.mk I w)) fun a b => ZMod.toAddCircle_injective _ ?_, ZMod.toAddCircle_injective _ ?_⟩
  · simp only [map_add, hm]
  · simp only [AddMonoidHom.mk'_apply, hm]
    simpa using DFunLike.congr_fun hψ 1

theorem localWeightHomomorphism_holds : WittCharacterProperty := by
  intro p j _ k Om _ _ _ _
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun ζ hζ => ?_, fun x f hx => exists_nat_congr_of_witt_frobenius_fixed j _ ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_addHom_wittVector_zmod_map_one (p := p) (k := k) j
    refine ⟨(AddChar.zmodChar (p ^ j) hζ).compAddMonoidHom φ, fun w => ?_, ?_⟩
    · rw [AddChar.compAddMonoidHom_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    · rw [AddChar.compAddMonoidHom_apply, hφ]
      simpa using AddChar.zmodChar_apply' hζ 1
  · have h1 : ∀ y : k, WittVector.frobenius (WittVector.teichmuller p y) = WittVector.teichmuller p (y ^ p) := fun y => by
      rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]; rfl
    have h2 := Finset.sum_range_succ' (fun i => WittVector.teichmuller p (x ^ p ^ i)) f
    rw [Finset.sum_range_succ, hx, pow_zero, pow_one, add_left_inj] at h2
    rw [map_sum]
    simp only [h1, ← pow_mul, ← pow_succ]
    exact h2.symm
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
