import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.ConstantTuples

noncomputable section

namespace PadicSections
namespace G
namespace CrossRatioConstants

open B

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem fixes_algebraMap_ratFunc (ρ : HR.MarkedLineTower l a →+* HR.MarkedLineTower l a) (h1 : ρ (HR.tM l a) = HR.tM l a)
    (h2 : ∀ c : k', ρ (HR.cM l a c) = HR.cM l a c) (r : RatFunc k') :
    ρ (algebraMap (RatFunc k') (HR.MarkedLineTower l a) r) = algebraMap (RatFunc k') (HR.MarkedLineTower l a) r := by
  have key : ρ.comp (algebraMap (RatFunc k') (HR.MarkedLineTower l a)) = algebraMap (RatFunc k') (HR.MarkedLineTower l a) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C]
      rw [← RatFunc.algebraMap_eq_C]
      exact h2 c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
      exact h1
  exact DFunLike.congr_fun key r

theorem cM_inj : Function.Injective (HR.cM l a : k' → HR.MarkedLineTower l a) := by
  intro x y h
  exact (algebraMap k' (RatFunc k')).injective ((algebraMap (RatFunc k') (HR.MarkedLineTower l a)).injective h)

theorem cM_mul (x y : k') : HR.cM l a (x * y) = HR.cM l a x * HR.cM l a y := by
  simp [HR.cM, map_mul]

theorem cM_sub (x y : k') : HR.cM l a (x - y) = HR.cM l a x - HR.cM l a y := by
  simp [HR.cM, map_sub]

theorem cM_pow (x : k') (m : ℕ) : HR.cM l a (x ^ m) = HR.cM l a x ^ m := by
  simp [HR.cM, map_pow]

theorem cM_one : HR.cM l a (1 : k') = 1 := by simp [HR.cM]

theorem cM_zero : HR.cM l a (0 : k') = 0 := by simp [HR.cM]

theorem const_of_pow [IsAlgClosed k'] {N : ℕ} (hN : 0 < N) (z : HR.MarkedLineTower l a) (b : k')
    (h : z ^ N = HR.cM l a b) : ∃ c : k', z = HR.cM l a c := by
  let f : k' →+* HR.MarkedLineTower l a := (algebraMap (RatFunc k') (HR.MarkedLineTower l a)).comp (algebraMap k' (RatFunc k'))
  have hf : ∀ c, f c = HR.cM l a c := fun c => rfl
  let P : Polynomial k' := Polynomial.X ^ N - Polynomial.C b
  have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN b
  have hroot : (P.map f).IsRoot z := by
    simp [P, Polynomial.map_sub, Polynomial.map_pow, hf, h]
  obtain ⟨c, hc⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hP hroot
  exact ⟨c, hc.symm⟩

theorem mu_kSet {K : Type} [Field K] (p l c₀ : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    (μ : HE.Cl K) (h : μ ^ (l ^ c₀) = 1) : μ ∈ HE.kSet (K := K) p := by
  have hc : Nat.Coprime p (l ^ c₀) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)
  have hN : 0 < l ^ c₀ := pow_pos hl.pos _
  refine ⟨Nat.totient (l ^ c₀), Nat.totient_pos.2 hN, ?_⟩
  have hm : p ^ Nat.totient (l ^ c₀) % (l ^ c₀) = 1 % (l ^ c₀) := Nat.ModEq.pow_totient hc
  rw [← Nat.div_add_mod (p ^ Nat.totient (l ^ c₀)) (l ^ c₀), hm, pow_add, pow_mul, h, one_pow, one_mul]
  rcases Nat.lt_or_ge 1 (l ^ c₀) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, pow_one]
  · have he : l ^ c₀ = 1 := by omega
    rw [he, pow_one] at h
    rw [h, one_pow]

end CrossRatioConstants
end G
end PadicSections
