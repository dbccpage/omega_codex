import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ClassOfProduct
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def SinglePointCoefficientPower : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (x' y' : S.K) (e : Fin (r + 1) → ℕ),
  IsModelMapWithOrders E S x' y' e → ∀ δ' < (1 : ℝ), ∀ φ : Pt E.la.1 → S.C.toCe.Q,
  (∀ p ∈ NearOriginSubgroup E.la.1 1, φ p ∈ S.C.toCe.G 1 ∧ (p ∈ NearOriginSubgroup E.la.1 ρ → φ p ∈ S.C.toCe.G δ') ∧ ∀ p' ∈ NearOriginSubgroup E.la.1 1, φ (p + p') - φ p - φ p' ∈ S.C.toCe.G δ') →
  (∀ p₀ p₁ x₀ y₀ x₁ y₁, HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → IsAwayFromConstantTerms S x' e x₀ → ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
    φ (p₁ - p₀) + S.C.toCe.cl (ep S x' y' x₀ y₀ x₁ y₁) ∈ S.C.toCe.G δ') →
  ∃ δ₂ < (1 : ℝ), δ' ≤ δ₂ ∧ ρ ≤ δ₂ ∧ ∀ (j : Fin (0 + 1)) (w : ℂ_[l]), ‖w‖ < 1 → ∃ u u' : S.K, U1 u ∧ U1 u' ∧
    φ (E.γ (E.C.toCe.cl (E.C.pt j w))) - S.C.toCe.cl u ∈ S.C.toCe.G δ₂ ∧
    φ (E.γ (E.C.toCe.cl (E.C.pt j (w ^ l ^ (2 * f))))) - S.C.toCe.cl u' ∈ S.C.toCe.G δ₂ ∧ HasPowerCoefficients S.C (l ^ (2 * f)) δ₂ u u'

theorem map_sum_of_additive_on_addSubgroup {A B ι : Type} [AddCommGroup A] [AddCommGroup B] (H : AddSubgroup A) (γ : A → B)
    (hγ : ∀ g ∈ H, ∀ g' ∈ H, γ (g + g') = γ g + γ g') (s : Finset ι) (g : ι → A) (hg : ∀ i ∈ s, g i ∈ H) :
    γ (∑ i ∈ s, g i) = ∑ i ∈ s, γ (g i) := by
  classical
  have h0 : γ 0 = 0 := by
    have h := hγ 0 H.zero_mem 0 H.zero_mem
    rw [add_zero] at h
    have h2 : γ 0 + 0 = γ 0 + γ 0 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, hγ _ (hg b (Finset.mem_insert_self b s)) _
      (AddSubgroup.sum_mem H fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem map_sum_sub_sum_mem_of_add_sub_mem {A B ι : Type} [AddCommGroup A] [AddCommGroup B] (H : AddSubgroup A) (G : AddSubgroup B) (φ : A → B)
    (hφ : ∀ p ∈ H, ∀ p' ∈ H, φ (p + p') - φ p - φ p' ∈ G) (s : Finset ι) (p : ι → A) (hp : ∀ i ∈ s, p i ∈ H) :
    φ (∑ i ∈ s, p i) - ∑ i ∈ s, φ (p i) ∈ G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hφ 0 H.zero_mem 0 H.zero_mem
    rw [add_zero, sub_self, zero_sub, neg_mem_iff] at h
    simpa using h
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have h1 := hφ _ (hp b (Finset.mem_insert_self b s)) _ (AddSubgroup.sum_mem H fun i hi => hp i (Finset.mem_insert_of_mem hi))
    have h2 := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have h3 := add_mem h1 h2
    convert h3 using 1
    abel

end PadicSections.G.LocalCurveModels
