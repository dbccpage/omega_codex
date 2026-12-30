import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.EqualizerField
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section IV
variable {l : ℕ} [Fact l.Prime]

theorem exists_common_order_mem_or_pow_eq_one (k : FinitePadicSubfield l) (T : Finset ℂ_[l])
    (hT : (T : Set ℂ_[l]) ⊆ (k.1 : Set ℂ_[l]) ∪ {z | ∃ n, 0 < n ∧ ¬ l ∣ n ∧ z ^ n = 1}) :
    ∃ N, 0 < N ∧ ¬ l ∣ N ∧ ∀ t ∈ T, t ∈ k.1 ∨ t ^ N = 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Nat.Prime.not_dvd_one Fact.out, by simp⟩
  | insert t T ht ih =>
    obtain ⟨N, hN, hlN, hTN⟩ := ih fun z hz => hT (by simp [hz])
    rcases hT (by simp : t ∈ ((insert t T : Finset ℂ_[l]) : Set ℂ_[l])) with h | ⟨m, hm, hlm, htm⟩
    · refine ⟨N, hN, hlN, fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl h
      · exact hTN s hs
    · refine ⟨N * m, Nat.mul_pos hN hm, fun h => ?_, fun s hs => ?_⟩
      · rcases (Nat.Prime.dvd_mul Fact.out).1 h with h | h
        exacts [hlN h, hlm h]
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · right; rw [mul_comm, pow_mul, htm, one_pow]
        · rcases hTN s hs with h | h
          exacts [Or.inl h, Or.inr (by rw [pow_mul, h, one_pow])]

theorem exists_rootOfUnity_generator_padicComplex {N : ℕ} (hN : 0 < N) : ∃ ζ : ℂ_[l], ζ ^ N = 1 ∧ ∀ t : ℂ_[l], t ^ N = 1 → ∃ m : ℕ, t = ζ ^ m := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity N ℂ_[l])
  refine ⟨((g : ℂ_[l]ˣ) : ℂ_[l]), ?_, fun t ht => ?_⟩
  · have := (mem_rootsOfUnity N (g : ℂ_[l]ˣ)).1 g.2
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  · have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at ht; exact zero_ne_one ht
    have hu : Units.mk0 t ht0 ∈ rootsOfUnity N ℂ_[l] :=
      (mem_rootsOfUnity N _).2 (Units.ext (by simp [ht]))
    obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.2 (hg ⟨_, hu⟩) : (⟨_, hu⟩ : rootsOfUnity N ℂ_[l]) ∈ Submonoid.powers g)
    refine ⟨m, ?_⟩
    have := congrArg (fun u : rootsOfUnity N ℂ_[l] => ((u : ℂ_[l]ˣ) : ℂ_[l])) hm
    simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, Units.val_mk0] at this
    exact this.symm
end IV
end PadicSections.G.LocalCurveModels
