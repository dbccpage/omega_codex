import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.CoverCount
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.HeightQuadratic

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace DivisionFieldCount

def DivisionFieldZeroCount : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g →
  ∃ (τ : Ω) (z : T.M) (E₁ : IntermediateField k Ω), Transcendental k τ ∧ B.IsFunField k E₁ ∧
    τ ∈ E₁ ∧ (∀ a ∈ T.fl z, a ∈ E₁) ∧ ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ z ∧
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : T.M, j ^ 2 • x - z ∈ T.Λ →
    ∀ E : IntermediateField k Ω, B.IsFunField k E → τ ∈ E → E₁ ≤ E → (∀ a ∈ T.fl x, a ∈ E) →
    ∀ n : ℕ, 2 ≤ n → ∀ (A : T.M), ∀ f ∈ T.Sec (k0 K k Ω) n A, T.IsFixedOverSubfield (k0 K k Ω) A → f ≠ 0 →
      n + 2 ≤ j ^ 2 →
      ∃ (N : ℕ) (ψ : Fin N → T.M → Ω) (c : Ω) (a : Fin N → E) (D : B.HDiv k E),
        ZarhinThetaJacobians.IsBasePointFreeFamily k T n A ψ ∧ (∀ i, ψ i x = c * a i) ∧ ZarhinThetaJacobians.IsPolarDivisorOfFamily E a D ∧
        ((Set.ncard {t : T.TorsionQuotient (j ^ 2) | f ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0} : ℕ) : ℤ) ≤
          D.deg

def DivisionFieldDegreeBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g →
  ∀ (τ : Ω) (z : T.M) (E₁ : IntermediateField k Ω), Transcendental k τ → B.IsFunField k E₁ →
    τ ∈ E₁ → (∀ a ∈ T.fl z, a ∈ E₁) → ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ z →
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : T.M, j ^ 2 • x - z ∈ T.Λ →
    ∃ E : IntermediateField k Ω, E₁ ≤ E ∧ B.IsFunField k E ∧ (∀ a ∈ T.fl x, a ∈ E) ∧
      IntermediateField.relfinrank E₁ E ≤ j ^ (4 * C.g) ∧ ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ x

end DivisionFieldCount

theorem divisionFieldCount_of (hYz : DivisionFieldCount.DivisionFieldZeroCount) (hYf : DivisionFieldCount.DivisionFieldDegreeBound) (hHt : ZarhinThetaJacobians.HeightStatement) (hDv : Dv) :
    CoverCount.CoverZeroCount := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hT
  obtain ⟨τ, z, E₁, hτ, hE₁, hτE₁, hzE₁, hOvz, hcnt⟩ := hYz p K k Ω hp hU C hC T hJ hT
  obtain ⟨-, hz0, -, -, -, hint⟩ := hHt p K k Ω hp hU C.g T hT τ hτ z z hOvz hOvz
  obtain ⟨zz, hzz⟩ := hint E₁ hE₁ hτE₁ hzE₁
  have hzz0 : 0 ≤ zz := by
    have : (0 : ℚ) ≤ zz := by rw [← hzz]; positivity
    exact_mod_cast this
  refine ⟨zz.toNat, ?_⟩
  intro n hn j A f hf hA hf0 hpj hj
  have hpm : ¬ p ∣ j ^ 2 := fun d => hpj (hp.dvd_of_dvd_pow d)
  obtain ⟨hdiv, -, -⟩ := hDv p K k Ω hp hU C.g T hT (j ^ 2) hpm
  obtain ⟨x, hx⟩ := hdiv z
  obtain ⟨E, hE₁E, hE, hxE, hrk, hOvx⟩ := hYf p K k Ω hp hU C hC T hJ hT τ z E₁ hτ hE₁ hτE₁ hzE₁ hOvz j hpj x hx
  obtain ⟨N, ψ, c, a, D, hBf, hψ, hPD, hcount⟩ :=
    hcnt j hpj x hx E hE (hE₁E hτE₁) hE₁E hxE n hn A f hf hA hf0 hj
  obtain ⟨hIx, -, -, -, -, -⟩ := hHt p K k Ω hp hU C.g T hT τ hτ x x hOvx hOvx
  have h2 := hIx E hE (hE₁E hτE₁) hxE n A N ψ c a D hBf hψ hPD
  have hOvm := PointFieldNsmul.point_over_nsmul T hT hOvx (j ^ 2)
  have hmz : ZarhinThetaJacobians.ht k T τ (j ^ 2 • x) = ZarhinThetaJacobians.ht k T τ z :=
    (hHt p K k Ω hp hU C.g T hT τ hτ _ _ hOvm hOvz).2.2.2.1 hx
  have hm := PointFieldNsmul.ht_nsmul hHt hp hU T hT hτ hOvx (j ^ 2)
  have htow := IntermediateField.relfinrank_mul_relfinrank
    (IntermediateField.adjoin_simple_le_iff.2 hτE₁) hE₁E
  have hD0 : 0 ≤ D.deg := le_trans (Int.natCast_nonneg _) hcount
  refine ⟨D.deg.toNat, IntermediateField.relfinrank E₁ E, ?_, ?_, hrk⟩
  · have := hcount; omega
  · have hq : ((2 * D.deg.toNat * j ^ 4 : ℕ) : ℚ) = ((n * zz.toNat * IntermediateField.relfinrank E₁ E : ℕ) : ℚ) := by
      have e1 : ((D.deg.toNat : ℕ) : ℚ) = (D.deg : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hD0
      have e2 : ((zz.toNat : ℕ) : ℚ) = (zz : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hzz0
      have e3 : (((IntermediateField.adjoin k {τ}).relfinrank E : ℕ) : ℚ) = (((IntermediateField.adjoin k {τ}).relfinrank E₁ : ℕ) : ℚ) * ((E₁.relfinrank E : ℕ) : ℚ) := by
        exact_mod_cast htow.symm
      push_cast
      rw [e1, e2, ← hzz, ← hmz, hm]
      rw [e3] at h2
      push_cast
      linear_combination ((j : ℚ) ^ 4) * h2
    exact_mod_cast hq

end PadicSections.G.Mv
