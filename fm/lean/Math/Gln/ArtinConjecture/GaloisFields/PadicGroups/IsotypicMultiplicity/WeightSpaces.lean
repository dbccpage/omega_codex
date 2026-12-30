import Gln.ArtinConjecture.GaloisFields.PadicGroups.IsotypicMultiplicity.IndependentEigenvectors
import Gln.ArtinConjecture.GaloisFields.PadicGroups.IsotypicMultiplicity.CharacterConjugation
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.a5_e1e
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev res (x : LocalCorrespondence.LF) : x.v.adicCompletionIntegers x.F →+* ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x := IsLocalRing.residue _

def CharacterEigenspace₂ (L : Lam x n) (e : ℕ) (ϖ : x.Kˣ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (γ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) : Submodule ℂ L.V where
  carrier := {v | ∀ (X : IntegralLocalMatrix x n) (h : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X h → L.ρ h v = thetaV ψ₀ γ X • v}
  add_mem' := by
    intro a b ha hb X h hh
    rw [map_add, ha X h hh, hb X h hh, smul_add]
  zero_mem' := by intro X h _; rw [map_zero, smul_zero]
  smul_mem' := by
    intro c a ha X h hh
    rw [LinearMap.map_smul, ha X h hh, smul_comm]

theorem mem_ZK_of_inKm_pred {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e) {X : IntegralLocalMatrix x n} {h : x.G n}
    (hh : InCongruenceSubgroup₂ ϖ (e - 1) X h) : h ∈ CenterMulIntegralPoints x n :=
  mem_ZK_of_mem_KO (mem_KO_of_inKm hϖ (by omega) X h hh)

theorem Wt_conj (L : Lam x n) {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (γ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (z : x.Kˣ) {k : x.G n} (hk : k ∈ IntegralPointsGL x n) {A B : IntegralLocalMatrix x n}
    (hA : A.map (fun y => (y : x.K)) = k.val) (hB : B.map (fun y => (y : x.K)) = (k⁻¹).val) {v : L.V}
    (hv : v ∈ CharacterEigenspace₂ L e ϖ ψ₀ γ) :
    L.ρ (RamanujanSelberg.blockScalarDiagonal n z * k) v ∈ CharacterEigenspace₂ L e ϖ ψ₀ (A.map (res x) * γ * B.map (res x)) := by
  intro X h hh
  set g := RamanujanSelberg.blockScalarDiagonal n z * k with hgdef
  have hg : g ∈ CenterMulIntegralPoints x n := ⟨z, k, hk, rfl⟩
  have hc : InCongruenceSubgroup₂ ϖ (e - 1) (B * X * A) (g⁻¹ * h * g) := by rw [hgdef, conj_scalarMatrix_mul]; exact levelCongruence_conj hA hB hh
  have e1 : h * g = g * (g⁻¹ * h * g) := by group
  have s1 : L.ρ h (L.ρ g v) = L.ρ (h * g) v := by rw [L.mul h (mem_ZK_of_inKm_pred hϖ he hh) g hg]; rfl
  have s2 : L.ρ (g * (g⁻¹ * h * g)) v = L.ρ g (L.ρ (g⁻¹ * h * g) v) := by
    rw [L.mul g hg _ (mem_ZK_of_inKm_pred hϖ he hc)]; rfl
  rw [s1, e1, s2, hv _ _ hc, LinearMap.map_smul, theta_conj]

def Orb (δ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) : Set (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) :=
  {γ | ∃ (k : x.G n) (A B : IntegralLocalMatrix x n), k ∈ IntegralPointsGL x n ∧ A.map (fun y => (y : x.K)) = k.val ∧
    B.map (fun y => (y : x.K)) = (k⁻¹).val ∧ γ = A.map (res x) * δ * B.map (res x)}

def OrbitFinset₂ (δ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) : Finset (Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) :=
  (Set.toFinite (Orb δ)).toFinset

theorem mem_orbitFinset₂ {δ γ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} : γ ∈ OrbitFinset₂ δ ↔ γ ∈ Orb δ :=
  Set.Finite.mem_toFinset _

theorem Orb_self (δ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) : δ ∈ Orb δ := by
  refine ⟨1, 1, 1, one_mem_KO₂, ?_, ?_, ?_⟩
  · rw [map_coe_eq_map_integerInclusion, Matrix.map_one _ (map_zero _) (map_one _)]; rfl
  · rw [map_coe_eq_map_integerInclusion, Matrix.map_one _ (map_zero _) (map_one _), inv_one]; rfl
  · rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]

theorem Orb_step {δ γ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hγ : γ ∈ Orb δ) {k : x.G n} (hk : k ∈ IntegralPointsGL x n)
    {A B : IntegralLocalMatrix x n} (hA : A.map (fun y => (y : x.K)) = k.val) (hB : B.map (fun y => (y : x.K)) = (k⁻¹).val) :
    A.map (res x) * γ * B.map (res x) ∈ Orb δ := by
  obtain ⟨k', A', B', hk', hA', hB', rfl⟩ := hγ
  refine ⟨k * k', A * A', B' * B, mul_mem_KO hk hk', ?_, ?_, ?_⟩
  · rw [map_coe_eq_map_integerInclusion, Matrix.map_mul, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, hA, hA', Units.val_mul]
  · rw [map_coe_eq_map_integerInclusion, Matrix.map_mul, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, hB, hB', mul_inv_rev, Units.val_mul]
  · simp only [Matrix.map_mul, Matrix.mul_assoc]

theorem span_top (L : Lam x n) {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (δ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (hδ : CharacterEigenspace₂ L e ϖ ψ₀ δ ≠ ⊥) :
    (OrbitFinset₂ δ).sup (CharacterEigenspace₂ L e ϖ ψ₀) = ⊤ := by
  have hinv : ∀ g ∈ CenterMulIntegralPoints x n, ∀ a ∈ (OrbitFinset₂ δ).sup (CharacterEigenspace₂ L e ϖ ψ₀), L.ρ g a ∈ (OrbitFinset₂ δ).sup (CharacterEigenspace₂ L e ϖ ψ₀) := by
    rintro g ⟨z, k, hk, rfl⟩ a ha
    obtain ⟨A, B, hA, hB⟩ := (mem_maximalCompact_iff_exists_integral k).1 hk
    refine sup_maps (CharacterEigenspace₂ L e ϖ ψ₀) (L.ρ (RamanujanSelberg.blockScalarDiagonal n z * k)) _ (OrbitFinset₂ δ) (fun γ hγ v hv => ?_) a ha
    exact Finset.le_sup (f := CharacterEigenspace₂ L e ϖ ψ₀) (mem_orbitFinset₂.2 (Orb_step (mem_orbitFinset₂.1 hγ) hk hA hB))
      (Wt_conj L he hϖ ψ₀ γ z hk hA hB hv)
  rcases L.irr _ hinv with h | h
  · exfalso; apply hδ
    rw [eq_bot_iff, ← h]
    exact Finset.le_sup (f := CharacterEigenspace₂ L e ϖ ψ₀) (mem_orbitFinset₂.2 (Orb_self δ))
  · exact h

theorem Wt_dim (L : Lam x n) {e : ℕ} (he : 2 ≤ e) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) {δ γ : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hγ : γ ∈ Orb δ) :
    Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ γ) ≤ Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ δ) := by
  obtain ⟨k, A, B, hk, hA, hB, rfl⟩ := hγ
  have hBA1 : B * A = 1 := by
    have : (B * A).map (cO x) = (1 : IntegralLocalMatrix x n).map (cO x) := by
      rw [Matrix.map_mul, ← map_coe_eq_map_integerInclusion, ← map_coe_eq_map_integerInclusion, hA, hB, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.map_injective Subtype.val_injective this
  have hBA : B.map (res x) * A.map (res x) = 1 := by
    rw [← Matrix.map_mul, hBA1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hA' : A.map (fun y => (y : x.K)) = ((k⁻¹)⁻¹).val := by rw [inv_inv]; exact hA
  set T := L.ρ (RamanujanSelberg.blockScalarDiagonal n 1 * k⁻¹) with hT
  have hkZ : k ∈ CenterMulIntegralPoints x n := mem_ZK_of_mem_KO hk
  have hinj : Function.Injective T := by
    have : ∀ v, L.ρ k (T v) = v := by
      intro v
      rw [hT, scalarElement_one_eq_one, one_mul, ← LinearMap.comp_apply, ← L.mul k hkZ _ (inv_mem_ZK hkZ), mul_inv_cancel, L.one]
      rfl
    exact Function.LeftInverse.injective this
  have hle : (CharacterEigenspace₂ L e ϖ ψ₀ (A.map (res x) * δ * B.map (res x))).map T ≤ CharacterEigenspace₂ L e ϖ ψ₀ δ := by
    rintro _ ⟨v, hv, rfl⟩
    have := Wt_conj L he hϖ ψ₀ _ 1 (inv_mem_KO hk) hB hA' hv
    have e2 : B.map (res x) * (A.map (res x) * δ * B.map (res x)) * A.map (res x) = δ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBA, Matrix.one_mul, Matrix.mul_assoc, hBA, Matrix.mul_one]
    rw [e2] at this
    exact this
  calc Module.finrank ℂ (CharacterEigenspace₂ L e ϖ ψ₀ (A.map (res x) * δ * B.map (res x)))
      = Module.finrank ℂ ((CharacterEigenspace₂ L e ϖ ψ₀ (A.map (res x) * δ * B.map (res x))).map T) :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective T hinj _)
    _ ≤ _ := Submodule.finrank_mono hle

end ArtinGaloisProofs.a5_e1e
