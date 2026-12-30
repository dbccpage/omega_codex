import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
set_option autoImplicit false
open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.RelativeIndexOrder

variable {P : Ideal Zb} {p : ℕ} {F : Fld}

lemma max_smul (g : G) (hP : P.IsMaximal) : (g • P).IsMaximal := by
  have := hP
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv G Zb g⁻¹).surjective

lemma frob_pow_mk (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {φ : G} (hφ : IsFrob ⊥ P φ)
    (m : ℕ) (x : Zb) : Ideal.Quotient.mk P (φ ^ m • x) = Ideal.Quotient.mk P x ^ (p ^ m) := by
  rw [CharactersWithLocalConditions.frob_pow hφ m x, AutomorphyLiftingStatement.card_bot hp hP h]

lemma card_le_of_mem (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P)
    {φ : G} (hφ : IsFrob ⊥ P φ) {m : ℕ} (hm : 0 < m) (hmem : φ ^ m ∈ Gal F) :
    Nat.card (𝓞 F ⧸ P.under (𝓞 F)) ≤ p ^ m := by
  have := hP
  have := CharactersWithLocalConditions.nf F
  let R := 𝓞 F ⧸ P.under (𝓞 F)
  let _ : Field R := Ideal.Quotient.field _
  have : Finite R := Ideal.finiteQuotientOfFreeOfNeBot _ (CharactersWithLocalConditions.under_ne_bot F P)
  let _ := Fintype.ofFinite R
  have hq : 1 < p ^ m := Nat.one_lt_pow hm.ne' hp.one_lt
  have hx : ∀ x : R, x ^ (p ^ m) = x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq]
    have h1 := frob_pow_mk hP hp h hφ m (algebraMap (𝓞 F) Zb a)
    rw [CharactersWithLocalConditions.smul_alg hmem, ← map_pow, Ideal.Quotient.eq] at h1
    rw [Ideal.mem_comap, map_sub, map_pow]
    have := P.neg_mem h1
    rwa [neg_sub] at this
  rw [Nat.card_eq_fintype_card]
  have hd := Polynomial.card_le_degree_of_subset_roots (p := (Polynomial.X ^ (p ^ m) - Polynomial.X : Polynomial R))
    (Z := Finset.univ) (fun x _ => by
      rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero R hq)]
      simp [hx x])
  rwa [FiniteField.X_pow_card_sub_X_natDegree_eq R hq, Finset.card_univ] at hd

lemma pow_mem_of_card (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P)
    (hI : Ine P ≤ Gal F) {φ : G} (hφ : IsFrob ⊥ P φ) {f : ℕ}
    (hf : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = p ^ f) : φ ^ f ∈ Gal F := by
  have := hP
  have := CharactersWithLocalConditions.nf F
  have := CharactersWithLocalConditions.nf ⊥
  obtain ⟨ψ, hψ⟩ := CharactersWithLocalConditions.exists_frob F P
  have hD : φ ^ f ∈ Dec P := pow_mem (CharactersWithLocalConditions.frob_Dec hφ) f
  have hi : (φ ^ f)⁻¹ * ψ ∈ Ine P := by
    refine CharactersWithLocalConditions.mem_Ine.2 fun x => ?_
    rw [← CharactersWithLocalConditions.smul_mem_iff_of_Dec hD, smul_sub, mul_smul, smul_inv_smul, ← Ideal.Quotient.eq,
      frob_pow_mk hP hp h hφ, Ideal.Quotient.eq.2 (hψ.2 x), map_pow, hf]
  have := mul_mem hψ.1 (inv_mem (hI hi))
  simpa [mul_assoc] using this

lemma card_eq (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P)
    (hI : Ine P ≤ Gal F) {φ : G} (hφ : IsFrob ⊥ P φ) {m : ℕ} (hm : 0 < m) (hmem : φ ^ m ∈ Gal F)
    (hmin : ∀ j : ℕ, 0 < j → φ ^ j ∈ Gal F → m ≤ j) :
    Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = p ^ m := by
  obtain ⟨f, f1, hf⟩ := AutomorphyLiftingStatement.card_pow hF hP hp h
  have h1 := card_le_of_mem hF hP hp h hφ hm hmem
  rw [hf] at h1 ⊢
  have h2 : f ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).1 h1
  rw [le_antisymm h2 (hmin f f1 (pow_mem_of_card hF hP hp h hI hφ hf))]

lemma order_mod {Γ : Type} [Group Γ] {H K : Subgroup Γ} {ψ : Γ} (hψ : ψ ∈ K)
    (h0 : H.relIndex K ≠ 0) (hgen : ∀ σ ∈ K, ∃ r : ℕ, (ψ ^ r)⁻¹ * σ ∈ H) :
    ψ ^ H.relIndex K ∈ H ∧ ∀ i : ℕ, 0 < i → ψ ^ i ∈ H → H.relIndex K ≤ i := by
  have hle : ∀ i : ℕ, 0 < i → ψ ^ i ∈ H → H.relIndex K ≤ i := fun i hi hmem => by
    let c : Fin i → K ⧸ H.subgroupOf K := fun r => QuotientGroup.mk (⟨ψ, hψ⟩ ^ (r : ℕ))
    have hc : Function.Surjective c := fun x => by
      obtain ⟨⟨σ, hσ⟩, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨r, hr⟩ := hgen σ hσ
      refine ⟨⟨r % i, Nat.mod_lt _ hi⟩, QuotientGroup.eq.2 ?_⟩
      rw [Subgroup.mem_subgroupOf]
      have e : ψ ^ r = ψ ^ (r % i) * (ψ ^ i) ^ (r / i) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      have := mul_mem (pow_mem hmem (r / i)) hr
      rw [e, mul_inv_rev, mul_assoc] at this
      simpa using this
    have := Nat.card_le_card_of_surjective c hc
    rwa [Nat.card_fin] at this
  refine ⟨?_, hle⟩
  obtain ⟨i, hi, hile, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := H.subgroupOf K) h0 ⟨ψ, hψ⟩
  have hmem' : ψ ^ i ∈ H := by simpa [Subgroup.mem_subgroupOf] using hmem
  have : H.relIndex K = i := le_antisymm (hle i hi hmem') hile
  rwa [this]

lemma relIndex_eq {F' : Fld} (hF : FiniteDimensional ℚ F) (hle : F ≤ F') {n : ℕ}
    (hn : Module.finrank ℚ F' = n * Module.finrank ℚ F) : (Gal F').relIndex (Gal F) = n := by
  have h1 := Subgroup.relIndex_mul_index (Gal_anti hle)
  have e : ∀ L : Fld, (Gal L).index = Module.finrank ℚ L :=
    fun L => (IntermediateField.finrank_eq_fixingSubgroup_index (E' := Qb) L).symm
  rw [e, e, hn] at h1
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1

end ArtinGaloisProofs.RelativeIndexOrder
