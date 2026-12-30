import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.LevelCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem conj_scalarMatrix_mul_eq (z : x.Kˣ) (K g : x.G n) :
    (RamanujanSelberg.blockScalarDiagonal n z * K)⁻¹ * g * (RamanujanSelberg.blockScalarDiagonal n z * K) = K⁻¹ * g * K := by
  rw [scalarMatrix_mul_eq_mul z K]
  calc (K * RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * g * (K * RamanujanSelberg.blockScalarDiagonal n z) = (RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * ((K⁻¹ * g * K) * RamanujanSelberg.blockScalarDiagonal n z) := by group
    _ = (RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * (RamanujanSelberg.blockScalarDiagonal n z * (K⁻¹ * g * K)) := by rw [scalarMatrix_mul_eq_mul]
    _ = K⁻¹ * g * K := by group

theorem levelCharacter_conj_centreCompact {ϖ : x.Kˣ} {e : ℕ} (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (hβ : Irreducible β.charpoly) {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) :
    ∃ β' : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x), Irreducible β'.charpoly ∧ ∀ (X : IntegralLocalMatrix x n) (g : x.G n),
      InCongruenceSubgroup₂ ϖ (e - 1) X g → ∃ Y : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ (e - 1) Y (k⁻¹ * g * k) ∧ thetaV ψ₀ β Y = thetaV ψ₀ β' X := by
  obtain ⟨z, k', hk', rfl⟩ := hk
  obtain ⟨k₀, rfl⟩ := mem_maximalCompact_iff_mem_integralGL.1 hk'
  let f : O x →+* x.K := ιO x
  let res : O x →+* ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x := IsLocalRing.residue _
  let kb : GL (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := GeneralLinearGroup.map res k₀
  have hβ' : Irreducible (kb.val * β * (kb⁻¹).val).charpoly := by
    have := Matrix.charpoly_units_conj kb β
    simp only [Matrix.coe_units_inv] at this ⊢
    rw [this]; exact hβ
  refine ⟨kb.val * β * (kb⁻¹).val, hβ', fun X g hg => ⟨(k₀⁻¹).val * X * k₀.val, ?_, ?_⟩⟩
  · rw [conj_scalarMatrix_mul_eq]
    unfold InCongruenceSubgroup₂ at hg ⊢
    have e1 : (GeneralLinearGroup.map f k₀).val = k₀.val.map f := rfl
    have e2 : ((GeneralLinearGroup.map f k₀)⁻¹).val = (k₀⁻¹).val.map f := by rw [← map_inv]; rfl
    show _ = 1 + ((ϖ : x.K) ^ (e - 1)) • ((k₀⁻¹).val * X * k₀.val).map f
    rw [Units.val_mul, Units.val_mul, hg, e1, e2, Matrix.map_mul, Matrix.map_mul]
    change (k₀⁻¹).val.map f * (1 + ((ϖ : x.K) ^ (e - 1)) • X.map f) * k₀.val.map f = _
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
      Units.inv_mul, Matrix.map_one _ (map_zero f) (map_one f)]
  · have e1 : kb.val = k₀.val.map res := rfl
    have e2 : (kb⁻¹).val = (k₀⁻¹).val.map res := by rw [← map_inv]; rfl
    unfold thetaV
    congr 1
    simp only [Matrix.map_mul]
    change Matrix.trace (β * ((kb⁻¹).val * X.map res * kb.val)) = Matrix.trace (kb.val * β * (kb⁻¹).val * X.map res)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem kill {V : Type} [AddCommGroup V] [Module ℂ V] {T ι : Type} (A : T → V →ₗ[ℂ] V) (c : T → ℂ)
    (χ : ι → T → ℂ) (s : Finset ι) : ∀ (w : ι → V) (v : V), (∀ i ∈ s, ∀ t, A t (w i) = χ i t • w i) →
      (∀ t, A t v = c t • v) → v = ∑ i ∈ s, w i → (∀ i ∈ s, ∃ t, χ i t ≠ c t) → v = 0 := by
  induction s using Finset.induction_on with
  | empty => intro w v _ _ hv _; simpa using hv
  | insert j s hj ih =>
    intro w v hw hv hsum hsep
    obtain ⟨t, ht⟩ := hsep j (Finset.mem_insert_self j s)
    let w' : ι → V := fun i => (χ i t - χ j t) • w i
    have hv' : (c t - χ j t) • v = ∑ i ∈ s, w' i := by
      have h1 : A t v = ∑ i ∈ insert j s, χ i t • w i := by
        rw [hsum, map_sum]; exact Finset.sum_congr rfl fun i hi => hw i hi t
      have h2 : (c t - χ j t) • v = A t v - χ j t • v := by rw [hv, sub_smul]
      rw [h2, h1]
      rw [hsum]
      simp only [Finset.sum_insert hj, smul_add, Finset.smul_sum, w', sub_smul, Finset.sum_sub_distrib]
      abel
    have h0 := ih w' ((c t - χ j t) • v)
      (fun i hi t' => by simp only [w', map_smul, hw i (Finset.mem_insert_of_mem hi) t', smul_comm (χ i t' : ℂ)])
      (fun t' => by rw [map_smul, hv t', smul_comm]) hv'
      (fun i hi => hsep i (Finset.mem_insert_of_mem hi))
    rcases smul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h).symm ht
    · exact h

end ArtinGaloisProofs.a5_e1b
