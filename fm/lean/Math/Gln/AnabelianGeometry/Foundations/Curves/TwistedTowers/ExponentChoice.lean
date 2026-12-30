import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

namespace PadicSections.G.KummerPowerExponent

open PadicSections.B PadicSections.G.Mv

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

def fixedPointsSubfield (ρ : G →* RingAut X) (g : G) : Subfield X where
  carrier := {x | ρ g x = x}
  zero_mem' := map_zero _
  one_mem' := map_one _
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *; rw [map_add, ha, hb]
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *; rw [map_mul, ha, hb]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *; rw [map_neg, ha]
  inv_mem' := fun a ha => by
    simp only [Set.mem_setOf_eq] at *; rw [map_inv₀, ha]

theorem fix_of_mem (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X)
    (h0 : ∀ g c, ρ g (algebraMap k X c) = algebraMap k X (d g c)) (N : Subgroup G) (hN : N ≤ d.ker)
    (g : G) (hg : g ∈ N) (z : X) (hz : z ∈ fx k ρ N) : ρ g z = z := by
  have hle : (fx k ρ N).toSubfield ≤ fixedPointsSubfield ρ g := by
    change Subfield.closure (Set.range (algebraMap k X) ∪ Fxd ρ N) ≤ _
    rw [Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | hx)
    · change ρ g (algebraMap k X c) = algebraMap k X c
      rw [h0, (MonoidHom.mem_ker.1 (hN hg))]; rfl
    · exact hx g hg
  exact hle hz

theorem exists_pow_pow_eq_one_of_kummerClass (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X)
    (h0 : ∀ g c, ρ g (algebraMap k X c) = algebraMap k X (d g c)) (N : Subgroup G) (hN : N ≤ d.ker)
    (l : ℕ) (ψ : N →* kˣ) (x : Pic k (fx k ρ N)) (h : IsKummerClass₂ l ρ N ψ x) : ∃ n : ℕ, ψ ^ (l ^ n) = 1 := by
  obtain ⟨n, y, f, D, hy, hf, -, -, hg⟩ := h
  refine ⟨n, MonoidHom.ext fun g => Units.ext ?_⟩
  have hfix := fix_of_mem d ρ h0 N hN g g.2 (f : X) f.2
  have hf0 : (f : X) ≠ 0 := fun h => hf (Subtype.ext h)
  rw [← hy, map_pow, hg g, smul_pow, Algebra.smul_def] at hfix
  have h1 : algebraMap k X (((ψ g : kˣ) : k) ^ l ^ n) = 1 := by
    rw [map_pow]
    apply mul_right_cancel₀ (hy ▸ hf0 : y ^ l ^ n ≠ 0)
    rw [one_mul, ← map_pow] 
    exact hfix
  rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply, Units.val_one]
  exact (algebraMap k X).injective (h1.trans (map_one _).symm)

theorem exp_choice (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) {M : Type} [Monoid M]
    (χ : M) (a n : ℕ) (hla : ¬ l ∣ a) (hχ : (χ ^ a) ^ (l ^ n) = 1) :
    ∃ a' : ℕ, ¬ l ∣ a' ∧ (χ ^ a') ^ p = χ ^ a := by
  have hcop : Nat.Coprime p (l ^ n) := Nat.Coprime.pow_right n ((Nat.coprime_primes hp hl).2 hlp.symm)
  have ht : 0 < Nat.totient (l ^ n) := Nat.totient_pos.2 (pow_pos hl.pos n)
  refine ⟨a * p ^ (Nat.totient (l ^ n) - 1), ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hl).1 h with h1 | h1
    · exact hla h1
    · exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h1))
  · rw [← pow_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel ht, pow_mul,
      pow_eq_pow_mod _ hχ, Nat.ModEq.pow_totient hcop, ← pow_eq_pow_mod _ hχ, pow_one]

end PadicSections.G.KummerPowerExponent
