import Gln.ForMathlib.Compatibility02.Lemmas

namespace Rat

variable {x : ℚ} {N : ℕ}

theorem den_dvd_iff_exists_intCast_eq : x.den ∣ N ↔ ∃ z : ℤ, z = N * x := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c * x.num, by simp [mul_comm _ (c : ℚ), mul_assoc]⟩
  · rintro ⟨z, hz⟩
    obtain rfl | ne := eq_or_ne N 0
    · exact dvd_zero _
    have eq : x = divInt z N := by simp [divInt_eq_div, hz, ne]
    rw [eq, ← Int.natCast_dvd_natCast]
    exact den_dvd z N

end Rat

variable {ι κ μ : Type*}

theorem Submodule.exists_intCast_eq_nsmul [Finite ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : ι → ℤ, (↑) ∘ a = m • x := by
  obtain ⟨⟨d, hd⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) x
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hd)
  choose a ha using integral
  exact ⟨m, Int.natCast_pos.mp hd, a, funext fun i ↦ by simpa using ha i⟩

open Matrix in
theorem Submodule.exists_int_dotProduct_ne_zero [Fintype ι] {W : Submodule ℚ (ι → ℚ)} {x : ι → ℚ}
    (hx : x ∉ W) : ∃ c : ι → ℤ, (↑) ∘ c ⬝ᵥ x ≠ 0 ∧ ∀ z ∈ W, (↑) ∘ c ⬝ᵥ z = 0 := by
  classical
  obtain ⟨f, ne_zero, map_eq⟩ := exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨a, rfl⟩ := (dotProductEquiv ℚ ι).surjective f
  obtain ⟨m, pos, c, hc⟩ := exists_intCast_eq_nsmul a
  have multiple (z : ι → ℚ) : (↑) ∘ c ⬝ᵥ z = 0 ↔ a ⬝ᵥ z = 0 := by
    rw [hc, smul_dotProduct, smul_eq_zero_iff_right pos.ne']
  exact ⟨c, (multiple x).not.2 ne_zero,
    fun z hz ↦ (multiple z).2 (LinearMap.le_ker_iff_map.mpr map_eq hz)⟩

namespace Matrix

variable {α : Matrix ι κ ℚ} {β : Matrix κ μ ℚ} {N : ℕ}

theorem map_intCast_eq_nsmul_map {A : Matrix ι κ ℤ} (eq : A.map (↑) = N • α) (K : Type*)
    [DivisionRing K] [CharZero K] : A.map (Int.cast : ℤ → K) = N • α.map (↑) := by
  ext i j
  simpa using congrArg (Rat.cast : ℚ → K) (congrFun₂ eq i j)

abbrev GeneralLinearGroup.toRat {ι : Type} [Fintype ι] [DecidableEq ι] : GL ι ℤ →* GL ι ℚ :=
  map (Int.castRingHom ℚ)

variable [Fintype ι] [Fintype κ] [Fintype μ]

theorem den_pos (α : Matrix ι κ ℚ) : 0 < α.den := α.den_ne_zero.bot_lt

theorem den_dvd_iff_exists_map_intCast_eq_smul : α.den ∣ N ↔ ∃ A :
    Matrix ι κ ℤ, A.map (↑) = (N : ℚ) • α := by
  simp only [den_dvd_iff, Rat.den_dvd_iff_exists_intCast_eq, Classical.skolem]
  exact exists_congr fun _ ↦ ext_iff

end Matrix
