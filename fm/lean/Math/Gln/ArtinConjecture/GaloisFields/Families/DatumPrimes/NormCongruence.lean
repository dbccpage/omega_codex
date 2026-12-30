import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.ExistsPrimes
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (LieOverSamePlace)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat

lemma spl_of {k F' Kb K : Fld} (hle : k ≤ F') (hK : K ≤ Kb ⊔ F') (hstab : ∀ g ∈ Gal k, ∀ x ∈ Kb, g x ∈ Kb)
    (Q0 : Ideal Zb) [Q0.IsMaximal] (hQ : ∀ h ∈ DecompositionGroupAt Q0 ⊓ Gal k, ∀ x ∈ Kb, h x = x)
    (σ : AbsGaloisRat) (hσ : σ ∈ Gal k) (P : Ideal Zb) (hP : P.IsMaximal)
    (hPu : P.under (𝓞 F') = (σ • Q0).under (𝓞 F')) : DecompositionGroupAt P ⊓ Gal F' ≤ Gal K := by
  have : (σ • Q0).IsMaximal := smul_max _ _
  obtain ⟨τ, hτ, hPτ⟩ := CharactersWithLocalConditions.trans_primes F' (σ • Q0) P hPu.symm
  have hτk : τ ∈ Gal k := Gal_anti hle hτ
  set ρ := τ * σ with hρ
  have hρk : ρ ∈ Gal k := mul_mem hτk hσ
  have hPρ : P = ρ • Q0 := by rw [hPτ, hρ, mul_smul]
  intro h hh
  obtain ⟨hD, hF⟩ := Subgroup.mem_inf.1 hh
  refine Gal_anti hK ?_
  rw [ArtinGaloisProofs.F0_join.gal_sup]
  refine Subgroup.mem_inf.2 ⟨mem_Gal.2 fun x hx => ?_, hF⟩
  have hhk : h ∈ Gal k := Gal_anti hle hF
  have hD' : ρ⁻¹ * h * ρ ∈ DecompositionGroupAt Q0 ⊓ Gal k := by
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hρk) hhk) hρk⟩
    show (ρ⁻¹ * h * ρ) • Q0 = Q0
    have hhP : h • P = P := hD
    rw [mul_smul, mul_smul, ← hPρ, hhP, hPρ, inv_smul_smul]
  have hx' : ρ⁻¹ x ∈ Kb := hstab _ (inv_mem hρk) x hx
  have := hQ _ hD' _ hx'
  have hinv : ∀ y, ρ (ρ⁻¹ y) = y := fun y => by rw [AlgEquiv.aut_inv]; exact ρ.apply_symm_apply y
  have e : h x = ρ ((ρ⁻¹ * h * ρ) (ρ⁻¹ x)) := by
    simp only [AlgEquiv.mul_apply, hinv]
  rw [e, this, hinv]

lemma natCast_not_mem_smul (P : Ideal Zb) (σ : AbsGaloisRat) (p : ℕ) (h : (p : Zb) ∉ P) : (p : Zb) ∉ σ • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : σ⁻¹ • (p : Zb) = p := by
    apply NumberField.RingOfIntegers.ext
    rw [CharactersWithLocalConditions.coe_smul]; simp
  rw [e]; exact h

lemma residueNorm_smul {k : Fld} {σ : AbsGaloisRat} (hσ : σ ∈ Gal k) (P : Ideal Zb) : qN k (σ • P) = qN k P := by
  unfold qN; rw [under_smul hσ]

lemma zmod_one_of_le {a n m p : ℕ} (hnm : n ≤ m) (h : (a : ZMod (p ^ m)) = 1) : (a : ZMod (p ^ n)) = 1 := by
  have := congrArg (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) h
  rwa [map_natCast, map_one] at this

end ArtinGaloisProofs.F0K_dat
