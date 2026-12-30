import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace EulerProductAndPowerSums

def Adm {I : Type} (dg : I → ℕ) : Prop := (∀ i, 1 ≤ dg i) ∧ ∀ n : ℕ, {i | dg i = n}.Finite
def EulerProductSeries {I R : Type} [CommRing R] (dg : I → ℕ) (f : I → R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ᶠ D ∈ {D : I →₀ ℕ | (D.sum fun i m => m * dg i) = n}, D.prod fun i m => f i ^ m
def HasLogDerivativePowerSums {R : Type} [CommRing R] (Λ : PowerSeries R) (s : ℕ → R) : Prop := PowerSeries.constantCoeff Λ = 1 ∧
  PowerSeries.X * PowerSeries.derivativeFun Λ = Λ * PowerSeries.mk fun n => if n = 0 then 0 else s n
def EulerProductLogDerivative : Prop := ∀ (I R : Type) [CommRing R] (dg : I → ℕ) (f : I → R), Adm dg →
  HasLogDerivativePowerSums (EulerProductSeries dg f) (fun n => ∑ᶠ i ∈ {i | dg i ∣ n}, (dg i : R) * f i ^ (n / dg i)) ∧
  (∀ (R' : Type) [CommRing R'] (h : R →+* R'), PowerSeries.map h (EulerProductSeries dg f) = EulerProductSeries dg (h ∘ f)) ∧
  (∀ P : Set I, EulerProductSeries dg f = EulerProductSeries (fun i : P => dg i) (fun i => f i) * EulerProductSeries (fun i : (Pᶜ : Set I) => dg i) fun i => f i) ∧
  (∀ (J : Type) (e : J ≃ I), EulerProductSeries (dg ∘ e) (f ∘ e) = EulerProductSeries dg f) ∧ (∀ q : R, (∀ i, q ^ dg i ∣ f i) → ∀ n, q ^ n ∣ PowerSeries.coeff n (EulerProductSeries dg f)) ∧
  ∀ _ : Fintype I, EulerProductSeries dg f * ∏ i, (1 - PowerSeries.C (f i) * PowerSeries.X ^ dg i) = 1
def LogDerivativeLaws : Prop := ∀ (R : Type) [CommRing R], (∀ Λ Λ' s s', HasLogDerivativePowerSums (R := R) Λ s → HasLogDerivativePowerSums Λ' s' → HasLogDerivativePowerSums (Λ * Λ') (s + s') ∧
    ∀ (n : ℕ) (q : R), (∀ i, 1 ≤ i → i ≤ n → q ∣ s i - s' i) → q ∣ (n.factorial : R) * (PowerSeries.coeff n Λ - PowerSeries.coeff n Λ')) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (M : Matrix J J R), HasLogDerivativePowerSums (M.charpolyRev : PowerSeries R) fun n => -(M ^ n).trace
def Rst {R : Type} [CommRing R] (π : R) (Λ : PowerSeries R) : Prop := ∀ κ : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → π ^ κ ∣ PowerSeries.coeff n Λ
def IsAdicZeroOfSeries {R : Type} [CommRing R] (π : R) (Λ : PowerSeries R) (T₀ : R) : Prop :=
  ∀ κ : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → π ^ κ ∣ (PowerSeries.trunc n Λ).eval T₀
def RestrictedSeriesZerosOfProduct : Prop := ∀ (R : Type) [CommRing R] (π T₀ : R) (Λ Λ' : PowerSeries R), Rst π Λ → Rst π Λ' → Rst π (Λ * Λ') ∧ (IsAdicZeroOfSeries π Λ T₀ → IsAdicZeroOfSeries π (Λ * Λ') T₀)
def ForallFiniteResidueDomain (P : ∀ (p : ℕ) (O : Type) [CommRing O] (_ : O), Prop) : Prop := ∀ (p : ℕ) (O : Type) [CommRing O] [IsDomain O] (π : O), p.Prime →
  (Ideal.span {π}).IsMaximal → Finite (O ⧸ Ideal.span {π}) → IsAdicComplete (Ideal.span {π}) O → π ∣ (p : O) → (p : O) ≠ 0 → P p O π
open Classical in
def H1 : Prop := ForallFiniteResidueDomain fun _ O _ π => ∀ r m : ℕ, ∃ j : ℕ, ∀ a : O, ∃ P : Polynomial O, ∀ x : O, π ^ (j + m) ∣ P.eval x - if π ^ r ∣ x - a then π ^ j else 0
def PowersToFiniteLevelCharacters : Prop := ForallFiniteResidueDomain fun _ O _ π => ∀ (I J : Type) (dX : I → ℕ) (dY : J → ℕ) (s : ℕ) (uX : I → Fin s → Oˣ) (uY : J → Fin s → Oˣ) (tX : I → O) (tY : J → O)
  (k₀ : ℕ), Adm dX → Adm dY → (∀ k : Fin s → ℕ, (∀ i, k₀ ≤ k i) → ∃ D, Rst π D ∧
    EulerProductSeries dX (fun v => tX v * ∏ i, (uX v i : O) ^ k i) = EulerProductSeries dY (fun v => tY v * ∏ i, (uY v i : O) ^ k i) * D) →
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] (h : O →+* O') (χ : (Fin s → Oˣ) →* O'ˣ) (r : ℕ), h π ≠ 0 → (∀ u, (∀ i, π ^ r ∣ (u i : O) - 1) → χ u = 1) →
    ∃ D, Rst (h π) D ∧ EulerProductSeries dX (fun v => h (tX v) * (χ (uX v) : O')) = EulerProductSeries dY (fun v => h (tY v) * (χ (uY v) : O')) * D
def H4 : Prop := ForallFiniteResidueDomain fun p O _ π => (∃ N : ℕ, 1 ≤ N ∧ ∀ u : Oˣ, IsOfFinOrder u → u ^ N = 1) ∧ (∃ r : ℕ, ∀ u : Oˣ, IsOfFinOrder u → π ^ r ∣ (u : O) - 1 → u = 1) ∧
  ∀ T : Finset Oˣ, (∀ u ∈ T, ¬ IsOfFinOrder u) → ∃ (O' : Type) (_ : CommRing O') (h : O →+* O') (χ : Oˣ →* O'ˣ) (r e : ℕ), IsDomain O' ∧
    Function.Injective h ∧ (∀ x : O', (∀ n : ℕ, h π ^ n ∣ x) → x = 0) ∧ (∀ u : Oˣ, π ^ r ∣ (u : O) - 1 → χ u = 1) ∧ (∀ u, χ u ^ p ^ e = 1) ∧ ∀ u ∈ T, χ u ≠ 1
def EulerProductBoundPassesToLimit : Prop := ∀ (R I J : Type) [CommRing R] (q : R) (i₁ : ℕ) (dX : I → ℕ) (dY : J → ℕ) (fX : I → R) (fY : J → R), Adm dX → Adm dY →
  (∀ κ : ℕ, ∃ fX' fY' D, (∀ v, q ^ κ ∣ fX v - fX' v) ∧ (∀ v, q ^ κ ∣ fY v - fY' v) ∧ EulerProductSeries dX fX' = EulerProductSeries dY fY' * D ∧ ∀ n, q ^ (n - i₁) ∣ PowerSeries.coeff n D) →
  ∃ D, EulerProductSeries dX fX = EulerProductSeries dY fY * D ∧ ∀ n, q ^ (n - i₁) ∣ PowerSeries.coeff n D
def GaussLemmaValuationSubring : Prop := ∀ (Ω : Type) [Field Ω] (𝒪 : ValuationSubring Ω) (q : Ω) (i : ℕ) (P P' : Polynomial Ω), q ≠ 0 → P'.coeff 0 = 1 →
  (∀ n, (P * P').coeff n * q ^ i / q ^ n ∈ 𝒪) → ∀ n, P.coeff n * q ^ i / q ^ n ∈ 𝒪
def GaussSumEulerProductReduction : Prop := EulerProductLogDerivative → H1 → PowersToFiniteLevelCharacters
def EulerProductReduction₃ : Prop := EulerProductLogDerivative → EulerProductBoundPassesToLimit

end EulerProductAndPowerSums
end G
end PadicSections
