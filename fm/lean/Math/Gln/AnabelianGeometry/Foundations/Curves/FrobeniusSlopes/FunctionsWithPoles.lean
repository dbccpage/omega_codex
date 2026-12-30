import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.LeastOrder

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open PowerSeries

structure FunctionsWithPolesData (O K A Z B : Type) [CommRing O] [Field K] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] where
  (N : ℕ) (ι : A →ₐ[O] B) (F : B →ₐ[O] B) (ev : Z → (B →ₗ[O] O)) (rg : Z → Subalgebra O B) (lv : B → ℕ → Prop) (ps : Z → B) (al be : Z → K) (Q : Polynomial K)
namespace FunctionsWithPolesData
variable {O K A Z B : Type} [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] (D : FrobeniusSlopeData O K A Z) (E : FunctionsWithPolesData O K A Z B)
def tau (n : ℕ) (T : Set Z) (L : ℕ) (h : B) : K := ∑ᶠ (z : Z) (_ : z ∉ T ∧ 0 < L ∧ D.pe z ∣ n * L), (E.al z ^ (n * L / D.pe z) + E.be z ^ (n * L / D.pe z)) * algebraMap O K (E.ev z h)
def PoleTraceSeries (n : ℕ) (T : Set Z) (h : B) : PowerSeries K := PowerSeries.mk fun L => tau D E n T L h
def CoeffTendsTo (S : PowerSeries K) (y : K) : Prop := ∀ M : ℕ, ∃ L₀, ∀ L ≥ L₀, HasOrderAtLeast₃ D.π M (y - coeff L S)
def Bd (n : ℕ) (T : Set Z) (P : PowerSeries K) (d c : ℕ) : Prop := ∀ h (k L : ℕ), (∀ z ∉ T, h ∈ E.rg z) → E.lv h k →
  HasOrderAtLeast₃ D.π (E.N / 4 * (9 / 10 * (n * L) - k - d) - E.N / 10 ^ 6 * (n * L) - c) (coeff L (P * PoleTraceSeries D E n T h))
def Fn : Prop := 1 ≤ E.N ∧ (∀ h, E.F (E.ι h) = E.ι (D.F h)) ∧ (∀ z h, E.ι h ∈ E.rg z ∧ E.ev z (E.ι h) = D.ev z h) ∧ (∀ z, ∀ h ∈ E.rg z, ∀ h' ∈ E.rg z, E.ev z (h * h') = E.ev z h * E.ev z h') ∧
  (∀ z, ∀ h ∈ E.rg (D.fr z), E.F h ∈ E.rg z ∧ E.ev z (E.F h) = E.ev (D.fr z) h) ∧ (∀ h, ∃ k, E.lv h k) ∧ (∀ h k, E.lv h k → E.lv h (k + 1) ∧ E.lv (E.F h) (k + 1)) ∧
  (∀ h h' k, E.lv h k → E.lv h' k → E.lv (h * h') (k + D.C)) ∧ (∀ (c d k : ℕ) h, d + c ≤ D.q ^ k → D.HasLinearDegreeGrowth c d h → E.lv (E.ι h) (k + D.C)) ∧
  ∀ z, E.lv (E.ps z) D.C ∧ (∀ z' ≠ z, E.ps z ∈ E.rg z') ∧ E.ι (D.t - algebraMap O A (D.ev z D.t)) * E.ps z = E.ι (∑ x, D.ev z (D.eb x) • D.ea x)
def WeightOrderConditions : Prop := (∀ z, E.al (D.fr z) = E.al z ∧ E.be (D.fr z) = E.be z ∧ HasOrderAtLeast₃ D.π (-(E.N * D.pe z : ℚ)) (E.al z ^ 10 ^ 6) ∧ HasOrderAtLeast₃ D.π (E.N * D.pe z) (E.be z ^ 4) ∧
    (z ∈ D.low ↔ ¬ HasOrderAtLeast₃ D.π (E.N * D.pe z) (E.al z ^ 2000))) ∧ D.ε = 2 * E.N / 10 ^ 6 ∧ D.s = E.N / 100 ∧ E.Q.coeff 0 = 1 ∧ E.Q.natDegree < D.c ∧
  (∀ i, D.κ i = ((1 - Polynomial.X) * E.Q).coeff i) ∧ (∀ h, CoeffTendsTo D ((E.Q : PowerSeries K) * PoleTraceSeries D E 1 ∅ (E.ι h)) (D.φ h)) ∧ D.φ 1 ≠ 0
def RationalSeriesBounds : Prop := ∃ (T₀ : Finset Z) (c : ℕ), Bd D E 1 ∅ ((1 - X) * (E.Q : PowerSeries K)) 0 c ∧ ∀ z, (∃ c', (z ∉ T₀ → c' = c) ∧ Bd D E 1 {y | ∃ i, D.fr^[i] z = y}
    ((1 - X) * (E.Q : PowerSeries K) * (1 - C (E.al z) * X ^ D.pe z) * (1 - C (E.be z) * X ^ D.pe z)) (D.pe z) c') ∧ (z ∈ D.low → z ∉ T₀ → E.al z ≠ 1 ∧ HasOrderAtLeast₃ D.π 0 (1 - E.al z)⁻¹ ∧
  ∃ (Q' : Polynomial K) (c' : ℕ), E.Q ∣ Polynomial.expand K (D.pe z) Q' ∧ Q'.eval 1 ≠ 0 ∧ Q'.eval (E.al z)⁻¹ ≠ 0 ∧ Bd D E (D.pe z) {z} ((1 - X) * (1 - C (E.al z) * X) * (Q' : PowerSeries K)) 0 c' ∧
    ∀ h h', (∀ y ≠ z, h ∈ E.rg y ∧ h' ∈ E.rg y) → ∃ c'' : ℕ, ∀ L : ℕ, HasOrderAtLeast₃ D.π (E.N / 10 * (D.pe z * L) - c'') (coeff L ((1 - X) * (1 - C (E.al z) * X) * (Q' : PowerSeries K) *
      (PoleTraceSeries D E (D.pe z) {z} h * PoleTraceSeries D E (D.pe z) {z} h' + PowerSeries.mk fun i => ∑ e ∈ Finset.range i, tau D E (D.pe z) {z} i (h * E.F^[D.pe z * e] h')))))
end FunctionsWithPolesData
def ForAllPoleExtensions (P : ∀ (O K A Z : Type) [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] (_ : FrobeniusSlopeData O K A Z), Prop) : Prop := ∀ (O K A Z B : Type) [CommRing O] [IsDomain O] [CharZero O]
  [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] (D : FrobeniusSlopeData O K A Z) [IsAdicComplete (Ideal.span {D.π}) O]
  (E : FunctionsWithPolesData O K A Z B), Irreducible D.π → D.IsFrobeniusFilteredRing → FunctionsWithPolesData.Fn D E → FunctionsWithPolesData.WeightOrderConditions D E → FunctionsWithPolesData.RationalSeriesBounds D E → P O K A Z D
def FrobeniusInvariantFunctionalBound : Prop := ForAllPoleExtensions fun _ _ _ _ _ _ _ _ _ D => (∀ h, D.φ (D.F h) = D.φ h) ∧ ∃ c₀ : ℕ, ∀ (c d k : ℕ) h, d + c ≤ D.q ^ k → D.HasLinearDegreeGrowth c d h → HasOrderAtLeast₃ D.π (-D.ε * k - c₀) (D.φ h)
def LwX : Prop := ForAllPoleExtensions fun _ _ _ _ _ _ _ _ _ D => D.Lw
def R1X : Prop := ForAllPoleExtensions fun _ _ _ _ _ _ _ _ _ D => D.R1
def FunctionsWithPolesStatement : Prop := ForAllPoleExtensions fun _ _ _ _ _ _ _ _ _ D => D.IsNullOffLowPoints
def RankOneImplication : Prop := RankOneStatement → R1X

end FrobeniusSlopes
end G
end PadicSections
