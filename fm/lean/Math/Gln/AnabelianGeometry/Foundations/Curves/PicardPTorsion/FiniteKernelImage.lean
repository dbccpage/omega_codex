import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DivisibleGroupEndomorphism

variable {M : Type*} [AddCommGroup M]

def nsmulEndomorphism (M : Type*) [AddCommGroup M] (n : ℕ) : M →+ M where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' x y := nsmul_add x y n

theorem nsm_apply_eq_nsmul (n : ℕ) (x : M) : nsmulEndomorphism M n x = n • x := rfl

theorem mem_ker_nsm_iff_nsmul_eq_zero (n : ℕ) (x : M) : x ∈ (nsmulEndomorphism M n).ker ↔ n • x = 0 := Iff.rfl

theorem card_gen (f : M →+ M) (S : AddSubgroup M) :
    Nat.card S = Nat.card (f.ker.addSubgroupOf S) * Nat.card (S.map f) := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (f.comp S.subtype).ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (f.comp S.subtype)).toEquiv,
    AddMonoidHom.range_comp, AddSubgroup.range_subtype, ← AddMonoidHom.comap_ker, mul_comm]
  rfl

theorem card_le (f : M →+ M) (S : AddSubgroup M) (h : f.ker ≤ S) :
    Nat.card S = Nat.card f.ker * Nat.card (S.map f) := by
  rw [card_gen f S, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]

theorem ker_le_tor (p : ℕ) (hp : p.Prime) (τ : M →+ M) (hprim : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
    [Finite τ.ker] : τ.ker ≤ (nsmulEndomorphism M (p ^ Nat.card τ.ker)).ker := by
  intro x hx
  rw [mem_ker_nsm_iff_nsmul_eq_zero]
  obtain ⟨m, hm⟩ := hprim x
  have h1 : addOrderOf x ∣ p ^ m := addOrderOf_dvd_of_nsmul_eq_zero hm
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 h1
  have h2 : addOrderOf x ∣ Nat.card τ.ker := by
    have h5 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard (⟨x, hx⟩ : τ.ker))
    have h6 := congrArg Subtype.val h5
    rw [AddSubgroup.coe_nsmul] at h6
    exact addOrderOf_dvd_of_nsmul_eq_zero h6
  have hc : 0 < Nat.card τ.ker := Nat.card_pos
  have h3 : p ^ k ≤ Nat.card τ.ker := hk ▸ Nat.le_of_dvd hc h2
  have h4 : k ≤ Nat.card τ.ker := le_trans (Nat.lt_pow_self hp.one_lt).le h3
  apply addOrderOf_dvd_iff_nsmul_eq_zero.1
  rw [hk]; exact pow_dvd_pow p h4

theorem tor_le_range (p : ℕ) (hp : p.Prime) (τ : M →+ M)
    (hprim : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0) (hdiv : ∀ x : M, ∃ y : M, p • y = x)
    (hfin : ∀ n : ℕ, Finite (nsmulEndomorphism M (p ^ n)).ker) [Finite τ.ker] :
    (nsmulEndomorphism M p).ker ≤ τ.range := by
  set N := Nat.card τ.ker with hNdef
  set S0 := (nsmulEndomorphism M (p ^ N)).ker with hS0
  set S1 := (nsmulEndomorphism M (p ^ (N + 1))).ker with hS1
  have hK0 : τ.ker ≤ S0 := ker_le_tor p hp τ hprim
  have h01 : S0 ≤ S1 := fun x hx => by
    have hx' : p ^ N • x = 0 := hx
    show p ^ (N + 1) • x = 0
    rw [pow_succ, mul_comm, mul_smul, hx', smul_zero]
  have hp1 : (nsmulEndomorphism M p).ker ≤ S1 := fun x hx => by
    have hx' : p • x = 0 := hx
    show p ^ (N + 1) • x = 0
    rw [pow_succ, mul_smul, hx', smul_zero]
  have hmap1 : S1.map (nsmulEndomorphism M p) = S0 := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : p ^ (N + 1) • x = 0 := hx
      show p ^ N • p • x = 0
      rw [← mul_smul, ← pow_succ]; exact hx'
    · intro hz
      have hz' : p ^ N • z = 0 := hz
      obtain ⟨y, rfl⟩ := hdiv z
      refine ⟨y, ?_, rfl⟩
      show p ^ (N + 1) • y = 0
      rw [pow_succ, mul_smul]; exact hz'
  have hmapτ : (S1.map τ).map (nsmulEndomorphism M p) = S0.map τ := by
    ext z; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : p ^ (N + 1) • x = 0 := hx
      refine ⟨p • x, ?_, ?_⟩
      · show p ^ N • p • x = 0
        rw [← mul_smul, ← pow_succ]; exact hx'
      · rw [nsm_apply_eq_nsmul, map_nsmul]
    · rintro ⟨x, hx, rfl⟩
      have hx' : p ^ N • x = 0 := hx
      obtain ⟨y, rfl⟩ := hdiv x
      refine ⟨τ y, ⟨y, ?_, rfl⟩, ?_⟩
      · show p ^ (N + 1) • y = 0
        rw [pow_succ, mul_smul]; exact hx'
      · rw [nsm_apply_eq_nsmul, map_nsmul]
  haveI : Finite S0 := hfin N
  haveI : Finite S1 := hfin (N + 1)
  have c1 := card_le τ S1 (hK0.trans h01)
  have c0 := card_le τ S0 hK0
  have c2 := card_gen (nsmulEndomorphism M p) (S1.map τ)
  rw [hmapτ] at c2
  have c3 := card_le (nsmulEndomorphism M p) S1 hp1
  rw [hmap1] at c3
  have pos0 : 0 < Nat.card S0 := Nat.card_pos
  have hN : 0 < N * Nat.card (S0.map τ) := c0 ▸ pos0
  have ha : Nat.card ((nsmulEndomorphism M p).ker.addSubgroupOf (S1.map τ)) = Nat.card (nsmulEndomorphism M p).ker := by
    have e : N * Nat.card (S0.map τ) * Nat.card ((nsmulEndomorphism M p).ker.addSubgroupOf (S1.map τ)) =
        N * Nat.card (S0.map τ) * Nat.card (nsmulEndomorphism M p).ker := by
      calc _ = Nat.card S1 := by rw [c1, c2]; ring
        _ = _ := by rw [c3, c0]; ring
    exact Nat.eq_of_mul_eq_mul_left hN e
  haveI : Finite (nsmulEndomorphism M p).ker := by
    have h := hfin 1
    rwa [pow_one] at h
  let ι : (nsmulEndomorphism M p).ker.addSubgroupOf (S1.map τ) → (nsmulEndomorphism M p).ker := fun x => ⟨x.1.1, x.2⟩
  have hι : Function.Injective ι := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : (nsmulEndomorphism M p).ker => (y : M)) h))
  have hb := hι.bijective_of_nat_card_le ha.ge
  intro z hz
  obtain ⟨a, ha'⟩ := hb.2 ⟨z, hz⟩
  have hz1 : z ∈ S1.map τ := by
    have h7 : (a.1.1 : M) = z := congrArg Subtype.val ha'
    rw [← h7]; exact a.1.2
  obtain ⟨x, -, hx⟩ := hz1
  exact ⟨x, hx⟩

end DivisibleGroupEndomorphism
end G
end PadicSections
