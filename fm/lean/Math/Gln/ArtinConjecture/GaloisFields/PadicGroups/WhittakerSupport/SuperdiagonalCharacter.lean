import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.Nonvanishing
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

def sdS (t : Fin n → x.Kˣ) (c : x.K) (Y : Matrix (Fin n) (Fin n) x.K) : x.K :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then (t i : x.K) * (c * Y i j) * ((t j : x.K))⁻¹ else 0

theorem key (L : Lam x n) {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (a0 : L.V)
    (hθ : ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X g → L.ρ g a0 = thetaV ψ₀ β X • a0)
    (t : Fin n → x.Kˣ) (Dg : x.G n) (hD : Dg.val = diagonal (fun i => (t i : x.K)))
    (ψ : AddChar x.K Circle) (φ : L.V →ₗ[ℂ] ℂ)
    (hφ : ∀ u g : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → g ∈ CenterMulIntegralPoints x n → g = Dg⁻¹ * u * Dg →
      ∀ v, φ (L.ρ g v) = genericCharacter₂ ψ u * φ v)
    (g0 : x.G n) (hg0 : g0 ∈ CenterMulIntegralPoints x n) (hne : φ (L.ρ g0 a0) ≠ 0) :
    ∃ β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x), β'.charpoly = β.charpoly ∧ ∀ X : IntegralLocalMatrix x n,
      (∀ i j, j ≤ i → X i j = 0) →
      (ψ (sdS t ((ϖ : x.K) ^ (e - 1)) (X.map (fun y => (y : x.K)))) : ℂ)
        = ψ₀ (trace (β' * X.map (IsLocalRing.residue _))) := by
  obtain ⟨z, k0, hk0, rfl⟩ := hg0
  have hk0' := (mem_maximalCompact_iff_mem_integralLinearSubgroup k0).1 hk0
  obtain ⟨K0, K0i, h1, h2, hKK⟩ := exists_integral_lift_and_inverse hk0'
  refine ⟨(IsLocalRing.residue (OO x)).mapMatrix K0 * β * (IsLocalRing.residue (OO x)).mapMatrix K0i, ?_,
    fun X hX => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, ← map_mul, hKK, map_one, Matrix.mul_one]
  obtain ⟨h, hh⟩ := exists_inKm_of_one_le hϖ (by omega : 1 ≤ e - 1) X
  have hhK : h ∈ CenterMulIntegralPoints x n := mem_centreCompact_of_mem_integralLinearSubgroup (mem_KG_of_inKm hϖ (by omega) hh)
  set u := Dg * h * Dg⁻¹ with hu
  have hue : ∀ i j, u.val i j = (t i : x.K) * ((1 : Matrix (Fin n) (Fin n) x.K) i j +
      (ϖ : x.K) ^ (e - 1) * (X i j : x.K)) * ((t j : x.K))⁻¹ := by
    intro i j; rw [hu, u_entry t Dg h hD, hh]; simp
  have hu1 : u.val.BlockTriangular id := fun i j hij => by
    rw [hue, hX i j (le_of_lt hij)]
    have : i ≠ j := fun h' => by subst h'; exact lt_irrefl _ hij
    simp [this]
  have hu2 : ∀ i, u.val i i = 1 := fun i => by
    rw [hue, hX i i le_rfl]; simp
  have hgu : h = Dg⁻¹ * u * Dg := by rw [hu]; group
  have hg0 : RamanujanSelberg.blockScalarDiagonal n z * k0 ∈ CenterMulIntegralPoints x n := ⟨z, k0, hk0, rfl⟩
  have E1 := hφ u h hu1 hu2 hhK hgu (L.ρ (RamanujanSelberg.blockScalarDiagonal n z * k0) a0)
  have hw : InCongruenceSubgroup₂ ϖ (e - 1) (K0i * X * K0) (k0⁻¹ * h * k0) := conj_k0 hh h1 h2
  have hwK : k0⁻¹ * h * k0 ∈ CenterMulIntegralPoints x n := mul_mem_centreCompact (mul_mem_centreCompact (mem_centreCompact_of_mem_integralLinearSubgroup (inv_mem hk0')) hhK) (mem_centreCompact_of_mem_integralLinearSubgroup hk0')
  have eg : h * (RamanujanSelberg.blockScalarDiagonal n z * k0) = (RamanujanSelberg.blockScalarDiagonal n z * k0) * (k0⁻¹ * h * k0) := by
    have := scalarMatrix_commute (n := n) z h
    calc h * (RamanujanSelberg.blockScalarDiagonal n z * k0) = (h * RamanujanSelberg.blockScalarDiagonal n z) * k0 := by group
      _ = (RamanujanSelberg.blockScalarDiagonal n z * h) * k0 := by rw [this]
      _ = _ := by group
  have E2 : L.ρ h (L.ρ (RamanujanSelberg.blockScalarDiagonal n z * k0) a0) = L.ρ (RamanujanSelberg.blockScalarDiagonal n z * k0) (thetaV ψ₀ β (K0i * X * K0) • a0) := by
    rw [← LinearMap.comp_apply, ← L.mul h hhK _ hg0, eg, L.mul _ hg0 _ hwK, LinearMap.comp_apply, hθ _ _ hw]
  rw [E2, map_smul, map_smul, smul_eq_mul] at E1
  have E3 : genericCharacter₂ ψ u = thetaV ψ₀ β (K0i * X * K0) := (mul_right_cancel₀ hne E1).symm
  have E4 : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0) =
      sdS t ((ϖ : x.K) ^ (e - 1)) (X.map (fun y => (y : x.K))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · have : i ≠ j := fun h' => by subst h'; omega
      rw [hue]; simp [this]
    · rfl
  rw [← E4]
  change genericCharacter₂ ψ u = _
  rw [E3]
  unfold thetaV
  congr 1
  have e5 : (K0i * X * K0).map (IsLocalRing.residue (OO x)) =
      (IsLocalRing.residue (OO x)).mapMatrix K0i * X.map (IsLocalRing.residue (OO x)) *
        (IsLocalRing.residue (OO x)).mapMatrix K0 := by
    change (IsLocalRing.residue (OO x)).mapMatrix (K0i * X * K0) = _
    rw [map_mul, map_mul]; rfl
  rw [e5, show β * ((IsLocalRing.residue (OO x)).mapMatrix K0i * X.map (IsLocalRing.residue (OO x)) *
      (IsLocalRing.residue (OO x)).mapMatrix K0) = (β * (IsLocalRing.residue (OO x)).mapMatrix K0i *
      X.map (IsLocalRing.residue (OO x))) * (IsLocalRing.residue (OO x)).mapMatrix K0 by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end ArtinGaloisProofs.TorusConjugationUnipotent
