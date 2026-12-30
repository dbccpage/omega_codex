import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterValuesInfiniteProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters

theorem unit_p (M p j : ℕ) (h : p.Coprime M) : IsUnit ((p : ℕ) : ZMod (M ^ (2 * j))) :=
  (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ h)

theorem main : DeepCharacters.HighlyRamifiedCharacterFamily → WhittakerExponentBound.CharacterValuesInfinite := by
  intro hdch M p j₀ hM hp hcop
  have hnorm : ∀ (j : ℕ) (χ : DirichletCharacter ℂ (M ^ (2 * j))), ‖χ p‖ = 1 := fun j χ => by
    obtain ⟨u, hu⟩ := unit_p M p j hcop
    rw [← hu]; exact χ.unit_norm_eq_one u
  refine ⟨?_, hnorm⟩
  intro hfin
  have hroot : ∀ ζ ∈ {ζ : ℂ | ∃ j ≥ j₀, ∃ χ : DirichletCharacter ℂ (M ^ (2 * j)), Dch M j χ ∧ ζ = χ p}, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 := by
    rintro ζ ⟨j, _, χ, _, rfl⟩
    obtain ⟨u, hu⟩ := unit_p M p j hcop
    haveI : NeZero (M ^ (2 * j)) := ⟨(pow_pos (by omega) _).ne'⟩
    refine ⟨Fintype.card (ZMod (M ^ (2 * j)))ˣ, Fintype.card_pos, ?_⟩
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  choose! nn hn0 hn1 using hroot
  set n₀ : ℕ := ∏ ζ ∈ hfin.toFinset, nn ζ with hn₀
  have hn₀pos : 0 < n₀ := Finset.prod_pos fun ζ hζ => hn0 ζ (hfin.mem_toFinset.1 hζ)
  have hall : ∀ ζ ∈ {ζ : ℂ | ∃ j ≥ j₀, ∃ χ : DirichletCharacter ℂ (M ^ (2 * j)), Dch M j χ ∧ ζ = χ p}, ζ ^ n₀ = 1 := by
    intro ζ hζ
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem nn (hfin.mem_toFinset.2 hζ)
    rw [hn₀, hc, pow_mul, hn1 ζ hζ, one_pow]
  set x : ℕ := p ^ n₀ with hx
  have hx2 : 2 ≤ x := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n₀ := Nat.pow_le_pow_right (by omega) hn₀pos
  set j : ℕ := max (max j₀ 2) (x + 2) with hj
  have hj0 : j₀ ≤ j := (le_max_left _ _).trans (le_max_left _ _)
  have hj2 : 2 ≤ j := (le_max_right _ _).trans (le_max_left _ _)
  have hjx : x + 2 ≤ j := le_max_right _ _
  obtain ⟨J, hJne, hJ, hsum⟩ := hdch M j hM hj2
  have norms_le_uniformBound : x + 1 < M ^ (2 * j - 1) := by
    have h1 : 2 * j - 1 < 2 ^ (2 * j - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * j - 1) ≤ M ^ (2 * j - 1) := Nat.pow_le_pow_left hM _
    omega
  have hnd1 : ¬ (M : ℤ) ^ (2 * j - 1) ∣ (x : ℤ) - 1 := by
    intro h
    have := Int.le_of_dvd (by omega) h
    have h3 : ((x + 1 : ℕ) : ℤ) < ((M ^ (2 * j - 1) : ℕ) : ℤ) := by exact_mod_cast norms_le_uniformBound
    push_cast at h3
    omega
  have hnd2 : ¬ (M : ℤ) ^ (2 * j - 1) ∣ (x : ℤ) + 1 := by
    intro h
    have := Int.le_of_dvd (by omega) h
    have h3 : ((x + 1 : ℕ) : ℤ) < ((M ^ (2 * j - 1) : ℕ) : ℤ) := by exact_mod_cast norms_le_uniformBound
    push_cast at h3
    omega
  have h0 := hsum (x : ℤ) hnd1 hnd2
  have h1 : ∀ χ ∈ J, χ ((x : ℤ) : ZMod (M ^ (2 * j))) = 1 := fun χ hχ => by
    have := hall (χ p) ⟨j, hj0, χ, hJ χ hχ, rfl⟩
    rw [hx]; push_cast; rw [map_pow]; exact this
  rw [Finset.sum_congr rfl h1] at h0
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h0
  have : J.card = 0 := by exact_mod_cast h0
  exact (Finset.card_pos.2 hJne).ne' this

end GeneralLinearForms.Proofs₂.CharacterValuesInfiniteProof
