import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.PurelyInseparable

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_kummer_generator₃ (hH9 : AffineCurveCorrespondences.H9) {K k L : Type} [Field K] [Field k] [Field L] [Algebra k L] [Algebra K L]
    (ι : L →ₐ[K] HE.Cl K) (η : HE.GK K →* kˣ) (hη : IsOpen (η.ker : Set (HE.GK K))) (N : ℕ) (hN : 0 < N)
    (hNη : ∀ g, η g ^ N = 1) (hcop : Nat.Coprime (ringExpChar ι.fieldRange) N) :
    ∃ β : HE.Cl K, β ≠ 0 ∧ β ^ N ∈ ι.fieldRange ∧
      ∀ g ∈ (ι.fieldRange).fixingSubgroup, g β = ι (algebraMap k L (η g)) * β := by
  obtain ⟨ψ, hψ0, hψ⟩ := exists_coboundary_hilbert90 hH9 ι η hη
  have hmod : ∀ g m, η g ^ m = η g ^ (m % N) := by
    intro g m
    conv_lhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hNη, one_pow, one_mul]
  have hfixN : ∀ g ∈ (ι.fieldRange).fixingSubgroup, g (ψ ^ N) = ψ ^ N := by
    intro g hg
    rw [map_pow, hψ g hg, mul_pow, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hNη, Units.val_one,
      map_one, map_one, one_mul]
  obtain ⟨e, he⟩ := exists_pow_expChar_mem_of_fixed ι.fieldRange (ψ ^ N) hfixN
  set Q := ringExpChar ι.fieldRange ^ e with hQ
  have hcQ : Nat.Coprime Q N := Nat.Coprime.pow_left e hcop
  obtain ⟨t, ht⟩ : ∃ t, Q * t % N = 1 % N := by
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcQ h1
      exact ⟨t, by rw [ht, Nat.mod_eq_of_lt h1]⟩
    · have : N = 1 := by omega
      subst this
      exact ⟨1, by simp [Nat.mod_one]⟩
  refine ⟨ψ ^ (Q * t), pow_ne_zero _ hψ0, ?_, fun g hg => ?_⟩
  · have : (ψ ^ (Q * t)) ^ N = ((ψ ^ N) ^ Q) ^ t := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    rw [this]
    exact pow_mem he t
  · rw [map_pow, hψ g hg, mul_pow, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hmod g, ht, ← hmod g, pow_one]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
