import Mathlib

namespace PadicSections
namespace G

theorem exists_pow_inv_mul_mem_of_characters {G : Type} [Group G] (N : Subgroup G) [N.Normal] (l : ℕ) (hl : l.Prime)
    (g : G) (hg : g ∉ N) (hgen : ∀ h : G, ∃ n ∈ N, ∃ m : ℤ, h = n * g ^ m) (b : ℕ)
    (hcard : Nat.card (G ⧸ N) ∣ l ^ b) (Y : Set G)
    (hY : ∀ ch : G →* Multiplicative (ZMod l), N ≤ ch.ker → (∀ y ∈ Y, ch y = 1) → ch g = 1) :
    ∃ τ ∈ Y, ∃ m : ℕ, (τ ^ m)⁻¹ * g ∈ N := by
  classical
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hl).1 hcard
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hgq : ∀ x : G ⧸ N, x ∈ Subgroup.zpowers (q g) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H h =>
      obtain ⟨n, hn, m, rfl⟩ := hgen h
      refine ⟨m, ?_⟩
      show q g ^ m = q (n * g ^ m)
      have hqn : q n = 1 := (QuotientGroup.eq_one_iff n).2 hn
      rw [map_mul, map_zpow, hqn, one_mul]
  let e := zmodMulEquivOfGenerator hgq ha
  have hdvd : l ∣ l ^ a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · exfalso
      apply hg
      rw [h0, pow_zero] at ha
      have : Subsingleton (G ⧸ N) := (Nat.card_eq_one_iff_unique.1 ha).1
      exact (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _)
    · exact dvd_pow_self l hpos.ne'
  let r : Multiplicative (ZMod (l ^ a)) →* Multiplicative (ZMod l) :=
    (ZMod.castHom hdvd (ZMod l)).toAddMonoidHom.toMultiplicative
  let ch : G →* Multiplicative (ZMod l) := (r.comp e.symm.toMonoidHom).comp q
  have hN : N ≤ ch.ker := by
    intro n hn
    rw [MonoidHom.mem_ker]
    show r (e.symm (q n)) = 1
    have hqn : q n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    rw [hqn, map_one, map_one]
  have hchg : ch g ≠ 1 := by
    show r (e.symm (q g)) ≠ 1
    rw [zmodMulEquivOfGenerator_symm_apply_generator]
    show Multiplicative.ofAdd (ZMod.castHom hdvd (ZMod l) 1) ≠ 1
    rw [map_one]
    have : Fact l.Prime := ⟨hl⟩
    exact fun h => one_ne_zero (Multiplicative.ofAdd.injective h)
  by_contra hno
  push Not at hno
  apply hchg
  apply hY ch hN
  intro y hy
  by_contra hy1
  set j := Multiplicative.toAdd (e.symm (q y)) with hj
  have hjy : e (Multiplicative.ofAdd j) = q y := by rw [hj]; simp
  have hcast : ZMod.castHom hdvd (ZMod l) j ≠ 0 := by
    intro h0
    apply hy1
    show Multiplicative.ofAdd (ZMod.castHom hdvd (ZMod l) j) = 1
    rw [h0]; rfl
  have : NeZero (l ^ a) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have hnd : ¬ l ∣ j.val := by
    intro hd
    apply hcast
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hd
  have hcop : Nat.Coprime j.val (l ^ a) :=
    Nat.Coprime.pow_right a ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hnd)))
  let u := ZMod.unitOfCoprime j.val hcop
  have hu : j * ((u⁻¹ : (ZMod (l ^ a))ˣ) : ZMod (l ^ a)) = 1 := by
    have h1 : ((u : (ZMod (l ^ a))ˣ) : ZMod (l ^ a)) = j := by
      simp [u, ZMod.coe_unitOfCoprime]
    rw [← h1, Units.mul_inv]
  set m := ((u⁻¹ : (ZMod (l ^ a))ˣ) : ZMod (l ^ a)).val
  have hq : q g = q (y ^ m) := by
    rw [map_pow, ← hjy, ← map_pow, ← zmodMulEquivOfGenerator_apply_ofAdd_one hgq ha]
    congr 1
    show Multiplicative.ofAdd (1 : ZMod (l ^ a)) = Multiplicative.ofAdd (m • j)
    congr 1
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, hu]
  exact hno y hy m ((QuotientGroup.eq).1 hq.symm)

end G
end PadicSections
