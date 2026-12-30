import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.KummerForm
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Part02

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem pow_pow_eq_of_mod_eq {k : Type} [Field k] {p : ℕ} {z : k} {D : ℕ} (h : z ^ (p ^ D) = z) {a b : ℕ}
    (hab : a % D = b % D) : z ^ (p ^ a) = z ^ (p ^ b) := by
  have hit : ∀ j : ℕ, z ^ (p ^ (D * j)) = z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
  have key : ∀ c : ℕ, z ^ (p ^ c) = z ^ (p ^ (c % D)) := by
    intro c
    conv_lhs => rw [← Nat.div_add_mod c D, pow_add, pow_mul, hit]
  rw [key a, key b, hab]

theorem orderOf_prime_zmod_prime_pow_pos (p l b : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) :
    0 < orderOf (p : ZMod (l ^ b)) := by
  have hcop : Nat.Coprime p (l ^ b) := ((Nat.coprime_primes hp hl).2 hpl).pow_right b
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hu : ((ZMod.unitOfCoprime p hcop : (ZMod (l ^ b))ˣ) : ZMod (l ^ b)) = (p : ZMod (l ^ b)) := rfl
  rw [← hu, orderOf_units]
  exact orderOf_pos _

theorem existsFrobeniusPowerLimit_holds : ExistsFrobeniusPowerLimit := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB z Si hT hPt
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HR.kF (K := K) p) p := ConstantFieldCharP.charP_constantField p
  obtain ⟨b0, hb0⟩ := hPt
  choose! m hm using hb0
  let V : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop : Filter ℕ)
  have hV : (V : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  have hres : ∀ D : ℕ, 0 < D → ∃ r, {b | m b % D = r} ∈ V := by
    intro D hD
    by_contra hno
    push Not at hno
    have huniv : (⋃ r ∈ (Set.range fun b => m b % D), {b | m b % D = r}) ∈ V := by
      apply Filter.mem_of_superset Filter.univ_mem
      intro b _
      exact Set.mem_biUnion (Set.mem_range_self b) rfl
    have hfin : (Set.range fun b => m b % D).Finite :=
      (Set.finite_Iio D).subset (by rintro _ ⟨b, rfl⟩; exact Nat.mod_lt _ hD)
    obtain ⟨r, -, hr⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).1 huniv
    exact hno r hr
  let be : ℕ → ℕ := fun D => if h : 0 < D then Classical.choose (hres D h) else 0
  have hbe : ∀ D, 0 < D → {b | m b % D = be D} ∈ V := by
    intro D hD
    simp only [be, dif_pos hD]
    exact Classical.choose_spec (hres D hD)
  have hc : ∀ D D', 0 < D → 0 < D' → 1 ∣ D → D ∣ D' → be D' % D = be D % D := by
    intro D D' hD hD' _ hDD
    obtain ⟨b, hb1, hb2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem (hbe D' hD') (hbe D hD))
    simp only [Set.mem_setOf_eq] at hb1 hb2
    rw [← hb1, ← hb2, Nat.mod_mod_of_dvd _ hDD, Nat.mod_mod]
  have hk : ∀ w : HR.kF (K := K) p, ∃ n : ℕ, 1 ≤ n ∧ w ^ (p ^ n) = w := by
    intro w
    obtain ⟨n, hn, hw⟩ := (ConstantFieldCharP.mem_constantField p).1 w.2
    exact ⟨n, hn, Subtype.ext (by simpa using hw)⟩
  obtain ⟨Fb, hFb⟩ := GenusZeroPrimeToP.exists_ringEquiv_eq_compatible_frobenius_pow (k := HR.kF (K := K) p) hk 1 one_pos be hc
  refine ⟨Fb, fun b1 => ?_⟩
  have hD := orderOf_prime_zmod_prime_pow_pos p l b1 hp hl hpl
  have hge : {b | max b0 b1 ≤ b} ∈ V := hV (Filter.eventually_ge_atTop _)
  obtain ⟨b, hbge, hbm⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hge (hbe (orderOf (p : ZMod (l ^ b1))) hD))
  simp only [Set.mem_setOf_eq, max_le_iff] at hbge hbm
  refine ⟨b, hbge.2, m b, hm b hbge.1, fun y hy => ?_⟩
  rw [hFb _ hD (one_dvd _) y hy]
  exact pow_pow_eq_of_mod_eq hy (by rw [← hbm, Nat.mod_mod])

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
