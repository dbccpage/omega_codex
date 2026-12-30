import Gln.ArtinConjecture.GaloisFields.Assembly.LargeScalars.PrincipalUnitRoots
set_option autoImplicit false
noncomputable section
open Polynomial

namespace ArtinGaloisProofs.LocalCharacterNearOne

lemma conj_pow_mem {Γ : Type*} [Group Γ] {G H : Subgroup Γ} {n : ℕ} (hn : H.relIndex G = n) (hn0 : n ≠ 0)
    {g x : Γ} (hg : g ∈ G) (hx : x ∈ G) : x⁻¹ * g ^ (n.factorial) * x ∈ H := by
  set H' := H.subgroupOf G
  have hi : H'.index = n := hn
  have : H'.FiniteIndex := ⟨by rw [hi]; exact hn0⟩
  have : Finite (G ⧸ H') := Subgroup.finite_quotient_of_finiteIndex
  have hc : Nat.card (Equiv.Perm (G ⧸ H')) = n.factorial := by
    rw [Nat.card_perm, ← Subgroup.index, hi]
  have h1 : (MulAction.toPermHom G (G ⧸ H') ⟨g, hg⟩) ^ n.factorial = 1 := by
    rw [← hc]; exact pow_card_eq_one'
  have h2 : ((⟨g, hg⟩ : G) ^ n.factorial) • (QuotientGroup.mk ⟨x, hx⟩ : G ⧸ H') = QuotientGroup.mk ⟨x, hx⟩ := by
    have h1' : MulAction.toPermHom G (G ⧸ H') ((⟨g, hg⟩ : G) ^ n.factorial) = 1 := by rw [map_pow]; exact h1
    have := congrArg (fun σ : Equiv.Perm (G ⧸ H') => σ (QuotientGroup.mk ⟨x, hx⟩)) h1'
    exact this
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at h2
  have h3 : ((((⟨g, hg⟩ : G) ^ n.factorial * ⟨x, hx⟩)⁻¹ * ⟨x, hx⟩ : G) : Γ) ∈ H := Subgroup.mem_subgroupOf.1 h2
  have h4 := H.inv_mem h3
  simpa [mul_assoc] using h4

lemma norm_pow_sub_one_lt_one₇ {S : Type*} [NormedField S] [IsUltrametricDist S] {u : S} (hu : ‖u - 1‖ < 1) (s : ℕ) :
    ‖u ^ s - 1‖ < 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hn : ‖u‖ = 1 := norm_one_of_sub_lt hu
    have e : u ^ (s + 1) - 1 = u ^ s * (u - 1) + (u ^ s - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
    rw [norm_mul, norm_pow, hn, one_pow, one_mul]; exact hu

end ArtinGaloisProofs.LocalCharacterNearOne

namespace ArtinGaloisProofs.LocalCharacterNearOne
open Matrix

lemma eval_charpolyRev' {K : Type*} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (t : K) :
    eval t N.charpolyRev = (1 - t • N).det := by
  rw [charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j; rcases eq_or_ne i j with hij | hij <;> simp [hij, one_apply] <;> ring

lemma eig_of_charpolyRev {K : Type*} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) {l : K} (hl : l ≠ 0)
    (h : eval l⁻¹ N.charpolyRev = 0) : ∃ v : Fin n → K, v ≠ 0 ∧ N *ᵥ v = l • v := by
  rw [eval_charpolyRev'] at h
  obtain ⟨v, hv, hv0⟩ := (exists_mulVec_eq_zero_iff (M := 1 - l⁻¹ • N)).2 h
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at hv0
  calc N *ᵥ v = l • (l⁻¹ • N *ᵥ v) := by rw [smul_smul, mul_inv_cancel₀ hl, one_smul]
    _ = l • v := by rw [← hv0]

lemma eig_pow {K : Type*} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) {l : K} {v : Fin n → K}
    (h : N *ᵥ v = l • v) (k : ℕ) : (N ^ k) *ᵥ v = l ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

lemma eig_diag {K : Type*} [Field K] {n : ℕ} (d : Fin n → K) {l : K} {v : Fin n → K} (hv : v ≠ 0)
    (h : diagonal d *ᵥ v = l • v) : ∃ a, d a = l := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
  refine ⟨a, ?_⟩
  have := congrFun h a
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ ha this

lemma coeff_prod_mem {R : Type*} [CommRing R] (S : Subring R) (s : Multiset R) (hs : ∀ y ∈ s, y ∈ S) (i : ℕ) :
    ((s.map fun y => 1 - C y * X).prod).coeff i ∈ S := by
  revert i
  refine Multiset.prod_induction (fun q : R[X] => ∀ i, q.coeff i ∈ S) _ ?_ ?_ ?_
  · intro a b ha hb i
    rw [coeff_mul]
    exact S.sum_mem fun x _ => S.mul_mem (ha _) (hb _)
  · intro i; rw [coeff_one]; split_ifs <;> simp
  · intro q hq i
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hq
    rw [coeff_sub, coeff_one, coeff_C_mul_X]
    refine S.sub_mem ?_ ?_ <;> split_ifs <;> simp [hs y hy]

end ArtinGaloisProofs.LocalCharacterNearOne
