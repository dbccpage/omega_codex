import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Part01

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem card_finset_addChar_le_card {F R : Type} [AddCommGroup F] [Fintype F] [CommRing R] [IsDomain R]
    (s : Finset (AddChar F R)) : s.card ≤ Fintype.card F := by
  have hli := (linearIndependent_monoidHom (Multiplicative F) R).comp
    (fun i : s => AddChar.toMonoidHomEquiv i.1)
    (fun a b h => Subtype.ext (AddChar.toMonoidHomEquiv.injective h))
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at this
  simpa using this

theorem addChar_exists_eq_mulShift_of_ne_one {F R : Type} [Field F] [Fintype F] [CommRing R] [IsDomain R]
    {ψ : AddChar F R} (hψ : ψ ≠ 1) (ψ' : AddChar F R) : ∃ c : F, ψ' = ψ.mulShift c := by
  by_contra h
  push Not at h
  have hinj := AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ)
  have hnot : ψ' ∉ Finset.univ.image ψ.mulShift := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun c hc => h c hc.symm
  have h1 := card_finset_addChar_le_card (insert ψ' (Finset.univ.image ψ.mulShift))
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_univ] at h1
  omega

theorem exists_mulChar_pow_eq_one {F R : Type} [Field F] [Fintype F] [CommRing R] (χ : MulChar F R)
    (c : Fˣ) : ∃ k : ℕ, 0 < k ∧ (χ c) ^ k = 1 := by
  refine ⟨Fintype.card Fˣ, Fintype.card_pos, ?_⟩
  rw [← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one,
    Units.val_one]

theorem hasseDavenport_gaussSum_norm_div_pow_eq_one {F F' R : Type} [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']
    [Field R] [CharZero R] (χ : MulChar F R) (hχ : χ ≠ 1) {ψ : AddChar F R} (hψ : ψ ≠ 1)
    {ψ' : AddChar F' R} (hψ' : ψ' ≠ 1) :
    ∃ k : ℕ, 0 < k ∧ (gaussSum (MulChar.ofUnitHom (χ.toUnitHom.comp
      (Units.map (Algebra.norm F : F' →* F)))) ψ' / gaussSum χ ψ ^ Module.finrank F F') ^ k = 1 := by
  set χ' := MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm F : F' →* F))) with hχ'
  set ψ1 := ψ.compAddMonoidHom (Algebra.trace F F').toAddMonoidHom with hψ1d
  have hψ1 : ψ1 ≠ 1 := by
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
    obtain ⟨u, hu⟩ := Algebra.trace_surjective F F' t
    refine AddChar.ne_one_iff.2 ⟨u, ?_⟩
    simp only [ψ1, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, hu]
    exact ht
  obtain ⟨c, hc⟩ := addChar_exists_eq_mulShift_of_ne_one hψ1 ψ'
  have hc0 : c ≠ 0 := by
    rintro rfl; apply hψ'; rw [hc]; exact AddChar.mulShift_zero ψ1
  have hHD := functionFieldLFunctionRoots_HD_holds F F' R χ ψ hψ
  have hG : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hχ (AddChar.IsPrimitive.of_ne_one hψ)
  have hsh := gaussSum_mulShift χ' ψ1 (Units.mk0 c hc0)
  rw [Units.val_mk0, ← hc] at hsh
  have hχc : χ' c ≠ 0 := by
    have := (χ'.toUnitHom (Units.mk0 c hc0)).ne_zero
    rwa [MulChar.coe_toUnitHom, Units.val_mk0] at this
  have key : gaussSum χ' ψ' / gaussSum χ ψ ^ Module.finrank F F' =
      (-(-1 : R) ^ Module.finrank F F') / χ' c := by
    have e : gaussSum χ' ψ' = gaussSum χ' ψ1 / χ' c := by
      rw [← hsh]; field_simp
    have h2 : gaussSum χ' ψ1 = -(-gaussSum χ ψ) ^ Module.finrank F F' := by
      rw [← hHD]; ring
    rw [e, h2, neg_pow, div_div, div_eq_div_iff (mul_ne_zero hχc (pow_ne_zero _ hG)) hχc]
    ring
  rw [key]
  refine exists_div_pow_eq_one_of_exists_pow_eq_one ⟨2, two_pos, ?_⟩ ?_
  · rw [neg_sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · have := exists_mulChar_pow_eq_one χ' (Units.mk0 c hc0)
    simpa using this

end FunctionFieldLFunctionRoots
end G
end PadicSections
