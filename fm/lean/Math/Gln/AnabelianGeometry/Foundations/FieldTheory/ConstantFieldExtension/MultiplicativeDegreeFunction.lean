import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.CompositumStatements

noncomputable section

namespace PadicSections
namespace G

open HE

def NonconstantHasNonzeroDegree : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ (E : IntermediateField K (Cl K)), FiniteDimensional K E →
    ∀ s0 ∈ CompositumWithConstants p E, s0 ∉ kSet (K := K) p →
    ∃ φ : Cl K → ℤ, (∀ a ∈ CompositumWithConstants p E, ∀ b ∈ CompositumWithConstants p E, a ≠ 0 → b ≠ 0 →
      φ (a * b) = φ a + φ b) ∧ φ s0 ≠ 0

theorem map_pow_succ_eq_mul_of_map_mul_eq_add {L : Type} [Field L] (S : Subfield L) (φ : L → ℤ)
    (hφ : ∀ a ∈ S, ∀ b ∈ S, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b) {s : L} (hs : s ∈ S)
    (h0 : s ≠ 0) (n : ℕ) : φ (s ^ (n + 1)) = (n + 1 : ℕ) * φ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hφ _ (S.pow_mem hs _) _ hs (pow_ne_zero _ h0) h0, ih]
    push_cast; ring

theorem mem_kSet_of_pow_mem {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] {y : Cl K}
    (e : ℕ) (h : y ^ p ^ e ∈ kSet (K := K) p) : y ∈ kSet (K := K) p := by
  have : ExpChar (Cl K) p := ExpChar.prime hp
  obtain ⟨n, hn, hy⟩ := h
  refine ⟨n, hn, ?_⟩
  apply iterateFrobenius_inj (Cl K) p e
  simp only [iterateFrobenius_def]
  rw [← pow_mul, mul_comm, pow_mul, hy]

theorem nonConstantRootNotRadicial_of_nonzero_degree (h : NonconstantHasNonzeroDegree) : NonConstantRootNotRadicial := by
  intro p l hp hl hpl ka K _ _ _ _ _ hF E hfin y hy
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  by_cases h0 : ∀ e : ℕ, y ^ p ^ e ∉ CompositumWithConstants p E
  · refine ⟨0, fun w hw e => ?_⟩
    rw [pow_zero, pow_one] at hw
    rw [hw]; exact h0 e
  push Not at h0
  obtain ⟨e0, hs0⟩ := h0
  have hk0 : y ^ p ^ e0 ∉ kSet (K := K) p := fun hk => hy (mem_kSet_of_pow_mem hp e0 hk)
  have hne0 : y ^ p ^ e0 ≠ 0 := by
    rintro h0'
    exact hk0 ⟨1, le_rfl, by rw [h0', zero_pow (pow_ne_zero _ hp.ne_zero)]⟩
  obtain ⟨φ, hφ, ha⟩ := h p hp ka K hF E hfin _ hs0 hk0
  set a := φ (y ^ p ^ e0)
  refine ⟨a.natAbs, fun w hw e hwe => ?_⟩
  set c := a.natAbs
  set s := w ^ p ^ e
  have hsne : s ≠ 0 := by
    intro hs'
    apply hne0
    have : w = 0 := pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 hs'
    rw [← hw, this, zero_pow (pow_ne_zero _ hl.ne_zero), zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hrel : s ^ (l ^ c * p ^ e0) = (y ^ p ^ e0) ^ p ^ e := by
    simp only [s, ← hw, ← pow_mul]
    congr 1; ring
  obtain ⟨m, hm⟩ : ∃ m, l ^ c * p ^ e0 = m + 1 :=
    ⟨l ^ c * p ^ e0 - 1, by have := Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero c hl.ne_zero)
      (pow_ne_zero e0 hp.ne_zero)); omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', p ^ e = m' + 1 := ⟨p ^ e - 1, by
    have := Nat.pos_of_ne_zero (pow_ne_zero e hp.ne_zero); omega⟩
  have hv := congrArg φ hrel
  rw [hm, hm', map_pow_succ_eq_mul_of_map_mul_eq_add _ φ hφ hwe hsne, map_pow_succ_eq_mul_of_map_mul_eq_add _ φ hφ hs0 hne0] at hv
  rw [← hm, ← hm'] at hv
  push_cast at hv
  have hdvd : ((l : ℤ) ^ c) ∣ (p : ℤ) ^ e * a := ⟨(p : ℤ) ^ e0 * φ s, by rw [← hv]; ring⟩
  have hcop : IsCoprime ((l : ℤ) ^ c) ((p : ℤ) ^ e) := by
    have := Nat.Coprime.pow c e ((Nat.coprime_primes hl hp).2 hpl.symm)
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  have hla := hcop.dvd_of_dvd_mul_left hdvd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natAbs_dvd_natAbs.2 hla)
  rw [Int.natAbs_pow] at hle
  have hlt : c < l ^ c := Nat.lt_pow_self hl.one_lt
  simp at hle
  omega

end G
end PadicSections

end
