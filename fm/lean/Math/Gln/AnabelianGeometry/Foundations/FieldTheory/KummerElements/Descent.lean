import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

variable {K : Type} [Field K]

private lemma mem_kSet_of_pow_eq_one_of_not_dvd (p : ℕ) [hp : Fact p.Prime] (ζ : HE.Cl K) (n : ℕ) (hn : ¬ p ∣ n) (hn0 : 0 < n)
    (hζ : ζ ^ n = 1) : ζ ∈ HE.kSet (K := K) p := by
  refine ⟨n.totient, Nat.totient_pos.2 hn0, ?_⟩
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp.out).2 hn
  have hmod : p ^ n.totient % n = 1 % n := Nat.ModEq.pow_totient hcop
  have h1 : ζ ^ (p ^ n.totient) = ζ ^ (p ^ n.totient % n) := by
    conv_lhs => rw [← Nat.div_add_mod (p ^ n.totient) n, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [h1, hmod]
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · have : n = 1 := by omega
    subst this
    simp only [pow_one] at hζ
    simp [hζ]

theorem fixed_geometricPart_of_fixed_prime_pow_index (p : ℕ) [hp : Fact p.Prime] (H U : Subgroup (HE.GK K)) (z : HE.Cl K) (n k : ℕ)
    (hn : ¬ p ∣ n) (hn0 : 0 < n) (hpow : ∀ g ∈ H, g ^ (p ^ k) ∈ U)
    (hzn : ∀ g ∈ HE.barPart (K := K) p H, g (z ^ n) = z ^ n)
    (hU : ∀ g ∈ HE.barPart (K := K) p H, g ∈ U → g z = z) :
    ∀ g ∈ HE.barPart (K := K) p H, g z = z := by
  intro g hg
  by_cases hz : z = 0
  · simp [hz]
  set ζ := g z / z with hζdef
  have hgz : g z = ζ * z := by rw [hζdef, div_mul_cancel₀ _ hz]
  have hζn : ζ ^ n = 1 := by
    have h := hzn g hg
    rw [map_pow, hgz, mul_pow] at h
    have hzn0 : z ^ n ≠ 0 := pow_ne_zero _ hz
    calc ζ ^ n = ζ ^ n * z ^ n / z ^ n := by rw [mul_div_cancel_right₀ _ hzn0]
      _ = 1 := by rw [h, div_self hzn0]
  have hζk : ζ ∈ HE.kSet (K := K) p := mem_kSet_of_pow_eq_one_of_not_dvd p ζ n hn hn0 hζn
  have hgζ : g ζ = ζ := hg.2 ζ hζk
  have hiter : ∀ m : ℕ, (g ^ m) z = ζ ^ m * z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hgζ, hgz]
      ring
  have hgm : g ^ (p ^ k) ∈ HE.barPart (K := K) p H := by
    refine ⟨H.pow_mem hg.1 _, fun x hx => ?_⟩
    have : ∀ m : ℕ, (g ^ m) x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hg.2 x hx]
    exact this _
  have hfix := hU _ hgm (hpow g hg.1)
  rw [hiter] at hfix
  have hζp : ζ ^ (p ^ k) = 1 := by
    have h2 : ζ ^ (p ^ k) * z = 1 * z := by rw [hfix, one_mul]
    exact mul_right_cancel₀ hz h2
  have hcop : Nat.Coprime n (p ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn))
  have h1 : ζ ^ (Nat.gcd n (p ^ k)) = 1 := pow_gcd_eq_one.2 ⟨hζn, hζp⟩
  rw [hcop, pow_one] at h1
  rw [hgz, h1, one_mul]

end AffineCurveCorrespondences
end G
end PadicSections
