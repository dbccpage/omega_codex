import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction

lemma smul_max (g : G) (P : Ideal Zb) [P.IsMaximal] : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

lemma under_smul {k : Fld} {τ : G} (hτ : τ ∈ Gal k) (P : Ideal Zb) :
    (τ • P).under (𝓞 k) = P.under (𝓞 k) := by
  ext x
  change algebraMap (𝓞 k) Zb x ∈ τ • P ↔ algebraMap (𝓞 k) Zb x ∈ P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_alg (inv_mem hτ)]

lemma nat_smul_mem (τ : G) (P : Ideal Zb) (n : ℕ) : (n : Zb) ∈ τ • P ↔ (n : Zb) ∈ P := by
  have e : τ⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb τ⁻¹) n
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]

lemma conj_mem_inertia_smul₁₃ {τ g : G} {P : Ideal Zb} (hg : g ∈ Ine P) : τ * g * τ⁻¹ ∈ Ine (τ • P) := by
  intro x
  change (τ * g * τ⁻¹) • x - x ∈ τ • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, ← mul_smul]
  have := hg (τ⁻¹ • x)
  rw [show τ⁻¹ * (τ * g * τ⁻¹) = g * τ⁻¹ by group, mul_smul]
  exact this

lemma conj_mem_inertia_of_mem_smul₂ {τ g : G} {P : Ideal Zb} (hg : g ∈ Ine (τ • P)) : τ⁻¹ * g * τ ∈ Ine P := by
  have := conj_mem_inertia_smul₁₃ (τ := τ⁻¹) hg
  rwa [inv_inv, inv_smul_smul] at this

lemma dec_conj {τ g : G} {P : Ideal Zb} (hg : g ∈ Dec P) : τ * g * τ⁻¹ ∈ Dec (τ • P) := by
  rw [mem_Dec, mul_smul, mul_smul, inv_smul_smul, mem_Dec.1 hg]

lemma under_mono {k₀ k : Fld} (hk : k₀ ≤ k) (P P' : Ideal Zb) [P.IsPrime] [P'.IsPrime]
    (h : P.under (𝓞 k) = P'.under (𝓞 k)) : P.under (𝓞 k₀) = P'.under (𝓞 k₀) := by
  obtain ⟨τ, hτ, rfl⟩ := trans_primes k P P' h
  exact (under_smul (Gal_anti hk hτ) P).symm

end ArtinGaloisProofs.DihedralFieldConstruction
