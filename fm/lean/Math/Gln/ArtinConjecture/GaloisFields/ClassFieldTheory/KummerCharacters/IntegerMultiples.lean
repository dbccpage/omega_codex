import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.LocalValuations
set_option autoImplicit false
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
noncomputable section
namespace ArtinGaloisProofs.KummerLocalPowers

theorem exists_e {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ e : Qb, e ∈ F ∧ e ≠ 0 ∧ ∃ he : IsIntegral ℤ e, (⟨e, he⟩ : Zb) ∈ P := by
  have := hP
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (CharactersWithLocalConditions.under_ne_bot F P)
  have hi : IsIntegral ℤ (((x : F) : Qb)) := x.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ F Qb)
  refine ⟨((x : F) : Qb), (x : F).2, ?_, hi, ?_⟩
  · intro h
    apply hx0
    have h' : (x : F) = 0 := by exact_mod_cast h
    exact NumberField.RingOfIntegers.coe_eq_zero_iff.1 h'
  · have := Ideal.mem_comap.1 hx
    have e : (⟨((x : F) : Qb), hi⟩ : Zb) = algebraMap (NumberField.RingOfIntegers F) Zb x := by ext; rfl
    rw [e]; exact this

theorem exists_n {b : Qb} (b0 : b ≠ 0) (hb : IsIntegral ℤ b) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ w : Qb, IsIntegral ℤ w ∧ (n : Qb) = b * w := by
  let x : Zb := ⟨b, hb⟩
  have x0 : x ≠ 0 := fun h => b0 (congrArg (fun z : Zb => (z : Qb)) h)
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) (I := Ideal.span {x}) x0
    (Ideal.mem_span_singleton_self x) (Algebra.IsIntegral.isIntegral x)
  obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hn)
  refine ⟨n, n0, (a : Qb), a.isIntegral_coe, ?_⟩
  have e : (a : Qb) * b = (n : Qb) := by
    have h2 : ((a * x : Zb) : Qb) = (n : Qb) := by simpa [x] using congrArg (fun z : Zb => (z : Qb)) ha
    exact h2
  rw [← e, mul_comm]

end ArtinGaloisProofs.KummerLocalPowers
