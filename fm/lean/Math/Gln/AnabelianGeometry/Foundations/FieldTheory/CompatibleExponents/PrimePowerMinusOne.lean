import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsRootsOfUnity

open HE

variable {K : Type} [Field K]

theorem kSet_of_pow_one {p : ℕ} (hp : p.Prime) {e : ℕ} (he : ¬ p ∣ e) {x : Cl K}
    (hx : x ^ e = 1) : x ∈ kSet (K := K) p := by
  have he0 : e ≠ 0 := by rintro rfl; exact he (dvd_zero p)
  have hcop : Nat.Coprime p e := (Nat.Prime.coprime_iff_not_dvd hp).mpr he
  have hmod : p ^ Nat.totient e ≡ 1 [MOD e] := Nat.ModEq.pow_totient hcop
  refine ⟨Nat.totient e, Nat.totient_pos.mpr (Nat.pos_of_ne_zero he0), ?_⟩
  rw [pow_eq_pow_mod _ hx, hmod, ← pow_eq_pow_mod _ hx, pow_one]

theorem kSet_iff_per {p f : ℕ} (hf : 1 ≤ f) (x : Cl K) :
    x ∈ kSet (K := K) p ↔ x ∈ FrobeniusIteratePowers.Per (L := Cl K) (p ^ f) := by
  constructor
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [← pow_mul, Nat.mul_comm f n]
    exact FrobeniusIteratePowers.pow_iter p x n hx f
  · rintro ⟨M, hM, hx⟩
    refine ⟨f * M, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [pow_mul]; exact hx

theorem kSet_mul {p : ℕ} {x y : Cl K} (hx : x ∈ kSet (K := K) p) (hy : y ∈ kSet (K := K) p) :
    x * y ∈ kSet (K := K) p := by
  obtain ⟨n1, h1, hx⟩ := hx
  obtain ⟨n2, h2, hy⟩ := hy
  obtain ⟨a, b⟩ := FrobeniusIteratePowers.per_common (q := p) hx hy
  exact ⟨n1 * n2, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    by rw [mul_pow, a, b]⟩

theorem kSet_one (p : ℕ) : (1 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, one_pow _⟩

theorem kSet_pow {p : ℕ} {x : Cl K} (hx : x ∈ kSet (K := K) p) (d : ℕ) :
    x ^ d ∈ kSet (K := K) p := by
  induction d with
  | zero => rw [pow_zero]; exact kSet_one p
  | succ d ih => rw [pow_succ]; exact kSet_mul ih hx

theorem constIso_pow {C D : Type} [Field C] [Field D] {p : ℕ} {j : Cl C → Cl D}
    (hj : ConstIso p j) {u : Cl C} (hu : u ∈ kSet (K := C) p) (d : ℕ) : j (u ^ d) = j u ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero]; exact hj.2.1
  | succ d ih => rw [pow_succ, (hj.2.2 _ (kSet_pow hu d) _ hu).2, ih, pow_succ]

theorem card_eq {p : ℕ} (k : Type) [Field k] [Finite k] [CharP k p] (hp : p.Prime) :
    ∃ f : ℕ, 1 ≤ f ∧ Nat.card k = p ^ f := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨n, _, hn⟩ := FiniteField.card k p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem dvd_pow_sub_one {p f n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    ∃ m : ℕ, 1 ≤ m ∧ n ∣ (p ^ f) ^ m - 1 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have hcop : Nat.Coprime (p ^ f) n :=
    Nat.Coprime.pow_left f ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
  have hmod : (p ^ f) ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient hcop
  refine ⟨Nat.totient n, Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn0), ?_⟩
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (pow_pos hp.pos f))).mp hmod.symm

theorem not_dvd_pow_sub_one {p f m : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hm : 1 ≤ m) :
    ¬ p ∣ (p ^ f) ^ m - 1 := by
  intro h
  have h1 : p ∣ (p ^ f) ^ m := by
    rw [← pow_mul]; exact dvd_pow_self p (Nat.mul_ne_zero (by omega) (by omega))
  have h2 : 1 ≤ (p ^ f) ^ m := Nat.one_le_pow _ _ (pow_pos hp.pos f)
  have := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self h2] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end ConstantsRootsOfUnity
end G
end PadicSections
