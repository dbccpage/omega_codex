import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.PowersAreNorms
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (WeightGroup Dg atv)

variable {B : ArtinGalois.Fam.Base} {D D' : ArtinGalois.Fam.Datum B}

set_option maxHeartbeats 800000 in
theorem exists_prime_pow_mem_range_norm [ArtinGalois.Fam.CanP] (hF : FIn) (L : ArtinGalois.Fam.DatumLiesOver D D') : ∃ a : ℕ, ∀ w : WeightGroup D, ∃ g', L.ν g' = (w ^ B.p ^ a, 1) := by
  have hp : B.p.Prime := Fact.out
  obtain ⟨N, hN, hW⟩ := exists_pow_mem_range_norm L
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN B.p hp.one_lt.ne'
  let c0 : ArtinGalois.Fam.Coef B := ⟨⊥, inferInstance⟩
  obtain ⟨r, ⟨φ⟩⟩ := (hF.weightRingProperties₂ B D c0).1
  have hunit : IsUnit (u : ℤ_[B.p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))
  refine ⟨a, fun w => ?_⟩
  let w₀ : WeightGroup D := φ.symm (Multiplicative.ofAdd (((hunit.unit⁻¹ : ℤ_[B.p]ˣ) : ℤ_[B.p]) •
    Multiplicative.toAdd (φ w)))
  obtain ⟨g', hg'⟩ := hW w₀
  refine ⟨g', ?_⟩
  rw [hg']
  congr 1
  apply φ.injective
  rw [map_pow, map_pow, ContinuousMulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_pow, toAdd_ofAdd, mul_comm, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[B.p] u, smul_smul]
  have h1 : (u : ℤ_[B.p]) * ((hunit.unit⁻¹ : ℤ_[B.p]ˣ) : ℤ_[B.p]) = 1 := by
    exact hunit.mul_val_inv
  rw [h1, one_smul]

set_option maxHeartbeats 800000 in
theorem exists_norm_eq_one_mk (L : ArtinGalois.Fam.DatumLiesOver D D') (δ : Dg D) : ∃ δ' : Dg D', L.ν (1, δ') = (1, δ) := by
  classical
  have hρ : ∀ i, ∃ i', L.ρ i' = i := by
    intro i
    obtain ⟨n, hn⟩ := L.hR.exists
    letI : Algebra D.F D'.F := (IntermediateField.inclusion L.hF).toRingHom.toAlgebra
    obtain ⟨w, hw⟩ := ArtinGaloisProofs.e_e51.exists_over (K := D'.F) (D.q i n)
    have hOv : ArtinGalois.Fam.PlaceLiesAbove w (D.q i n) := (ArtinGaloisProofs.PlacesOverExtension.placeOver_iff L.hF w (D.q i n)).2 (by rw [← hw]; rfl)
    obtain ⟨i', hi', -⟩ := hn.2.1 i w hOv
    exact ⟨i', hi'⟩
  choose s hs using hρ
  refine ⟨Multiplicative.ofAdd fun i' => if s (L.ρ i') = i' then Multiplicative.toAdd δ (L.ρ i') else 0, ?_⟩
  rw [L.νD]
  congr 1
  apply Multiplicative.toAdd.injective
  funext i
  rw [toAdd_ofAdd]
  rw [Finset.sum_eq_single_of_mem (s i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs i⟩)]
  · rw [hs i, if_pos rfl]
  · intro i' hi' hne
    have h2 : L.ρ i' = i := (Finset.mem_filter.1 hi').2
    rw [h2, if_neg (Ne.symm hne)]

theorem nuOpen : NuOpen := by
  intro _ hF B D D' L
  obtain ⟨a, ha⟩ := exists_prime_pow_mem_range_norm hF L
  refine ⟨a, fun g => ?_⟩
  obtain ⟨g1, h1⟩ := ha g.1
  obtain ⟨g2, h2⟩ := exists_norm_eq_one_mk L (g.2 ^ B.p ^ a)
  refine ⟨g1 * (1, g2), ?_⟩
  rw [map_mul, h1, h2]
  ext <;> simp

end ArtinGaloisProofs.rk_l2
