import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.AffineCombination

noncomputable section

open Classical

namespace PadicSections.G.EigenSymmetricSections

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def EigenSectionWithThetaNormalForm : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M), l.Prime → l ≠ p → 1 ≤ m → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    ∃ (f₀ : T.M → Ω) (r N : ℕ) (ζ : Fin r → Ω) (d : Fin r → T.M) (q : Fin r → Ω),
      f₀ ∈ T.Sec (k0 K k Ω) (l ^ (2 * m)) 0 ∧ f₀ ≠ 0 ∧
      (∀ w ∈ W, ∃ a : Ω, T.Tr (l ^ (2 * m)) w f₀ = a • f₀) ∧
      ¬ p ∣ N ∧ (∀ i, ζ i ^ N = 1) ∧ (∀ i, IsNormalisingRoot p T (d i) (q i)) ∧ (∀ i, l ^ m • d i ∈ T.Λ) ∧
      ∀ X, f₀ X = ∑ i, ζ i * T.ϑ (l ^ m • X + d i) / (q i * T.χx (l ^ m • d i) X)

def EigenSectionSymmetricAfterTranslation : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m : ℕ) (W : AddSubgroup T.M), l.Prime → l ≠ p → 1 ≤ m → IsStableMaximalIsotropic T (l ^ (2 * m)) W →
    ∀ f₀ : T.M → Ω, f₀ ∈ T.Sec (k0 K k Ω) (l ^ (2 * m)) 0 → f₀ ≠ 0 →
      (∀ w ∈ W, ∃ a : Ω, T.Tr (l ^ (2 * m)) w f₀ = a • f₀) →
      ∃ β : T.M, T.IsFixedOverSubfield (k0 K k Ω) β ∧ β ∈ T.TorsionPreimageSubgroup (l * l ^ (2 * m)) ∧
        Sim (T := T) (fun X => f₀ (X + β)) fun X => f₀ (-X + β)

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem χx_add_right (T : ThetaVarietyData K Ω) {y : T.M} (hy : y ∈ T.Λ) (X Y : T.M) :
    T.χx y (X + Y) = T.χx y X * T.χx y Y := by
  unfold ThetaVarietyData.χx; simp only [dif_pos hy, ThetaVarietyData.χv, map_add, toMul_add, Units.val_mul]

theorem χx_ne (T : ThetaVarietyData K Ω) (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx; split_ifs <;> simp [ThetaVarietyData.χv]

theorem isNormalisingRoot_div_rootOfUnity {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hp : p.Prime)
    {Y : T.M} {q ζ : Ω} {N : ℕ} (hY : IsNormalisingRoot p T Y q) (hN : ¬ p ∣ N) (hζ : ζ ^ N = 1) :
    IsNormalisingRoot p T Y (q / ζ) := by
  obtain ⟨n, hpn, hnY, hq⟩ := hY
  refine ⟨n * N, fun hd => (hp.dvd_mul.mp hd).elim hpn hN, ?_, ?_⟩
  · rw [mul_comm, mul_smul]; exact T.Λ.nsmul_mem hnY N
  · have e : (n * N) • Y = N • (n • Y) := by rw [mul_comm, mul_smul]
    rw [e, PadicSections.G.CharacterMembership.cx_nsmul_eq_pow_sq hT N _ hnY, ← hq, div_pow, ← pow_mul,
      show (n * N) ^ 2 = N * (N * n ^ 2) by ring, pow_mul ζ, hζ, one_pow, div_one,
      show n ^ 2 * (N ^ 2) = N * (N * n ^ 2) by ring]

end PadicSections.G.EigenSymmetricSections
