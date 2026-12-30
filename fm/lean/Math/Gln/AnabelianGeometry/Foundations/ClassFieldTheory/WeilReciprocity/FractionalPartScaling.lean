import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WeilReciprocity.FractionalPartSum

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem pow_sub_one_dvd_pow_sub_one_of_dvd (p a' a'' : ℕ) (hd : a' ∣ a'') : p ^ a' - 1 ∣ p ^ a'' - 1 := by
  obtain ⟨k, rfl⟩ := hd
  have := Nat.sub_dvd_pow_sub_pow (p ^ a') 1 k
  simpa [one_pow, ← pow_mul] using this

theorem fract_eq_emod_div_pow_sub_one (p a' a'' i : ℕ) (hp : 2 ≤ p) (ha'' : 1 ≤ a'') (hd : a' ∣ a'') (o e : ℤ)
    (he : (p : ℤ) ^ i * o * (((p ^ a'' - 1) / (p ^ a' - 1) : ℕ) : ℤ) ≡ e [ZMOD ((p ^ a'' - 1 : ℕ) : ℤ)]) :
    Int.fract ((p : ℚ) ^ i * (o : ℚ) / ((p : ℚ) ^ a' - 1)) =
      ((e % ((p ^ a'' - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((p ^ a'' - 1 : ℕ) : ℚ) := by
  have h2 : 2 ≤ p ^ a'' := le_trans hp (Nat.le_self_pow (by omega) p)
  have hM'' : 0 < p ^ a'' - 1 := by omega
  have hr : p ^ a'' - 1 = (p ^ a' - 1) * ((p ^ a'' - 1) / (p ^ a' - 1)) :=
    (Nat.mul_div_cancel' (pow_sub_one_dvd_pow_sub_one_of_dvd p a' a'' hd)).symm
  have hM'q : ((p ^ a' - 1 : ℕ) : ℚ) = (p : ℚ) ^ a' - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
  have hx : (p : ℚ) ^ i * (o : ℚ) = (((p : ℤ) ^ i * o : ℤ) : ℚ) := by push_cast; ring
  rw [hx, ← hM'q]
  exact fract_div_eq_emod_div_of_level_dvd (p ^ a' - 1) (p ^ a'' - 1) ((p ^ a'' - 1) / (p ^ a' - 1)) hM'' hr _ e he

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
