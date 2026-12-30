import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.RamifiedWittVectors
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
def nrm {R R' : Type} [CommRing R] [CommRing R'] (si : R ≃+* R) (F : R →+* R') (n : ℕ) {ι : Type} [Fintype ι] (Φ : Matrix ι ι R) : R' :=
  (((List.range n).map fun i => Φ.map fun x => F (si^[i] x)).prod).trace
def SplittingFixedPointUnique : Prop := ∀ (R : Type) [CommRing R] (π : R) (si : R ≃+* R) (ι ι' : Type) [Fintype ι] [Fintype ι'] (A : Matrix ι ι R) (B : Matrix ι ι' R) (C : Matrix ι' ι R) (D : Matrix ι' ι' R), si π = π → IsUnit A →
  (∀ [IsAdicComplete (Ideal.span {π}) R], ∃ X : Matrix ι' ι R, X * (A + π • B * X.map si) = C + π • D * X.map si) ∧ ∀ (c : ℕ) (X X' : Matrix ι' ι R),
    (∀ i j, π ^ c ∣ (X * (A + π • B * X.map si) - C - π • D * X.map si) i j ∧ π ^ c ∣ (X' * (A + π • B * X'.map si) - C - π • D * X'.map si) i j) → ∀ i j, π ^ c ∣ (X - X') i j
def Blk : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (π : R) [IsAdicComplete (Ideal.span {π}) R] (si : R ≃+* R) (Ψ : ℕ → ℕ → R) (sl : ℕ → ℕ) (D B : ℕ), si π = π → Dec π Ψ →
  (∀ u, (D ≤ u → sl u = B) ∧ (u < D → sl u < B)) → (∀ u w, sl u ≠ sl w → π ∣ Ψ u w) → IsUnit (cut Ψ D) →
  ∃ (N : ℕ) (d s : Fin N → ℕ) (U : (i : Fin N) → GL (Fin (d i)) R), ∀ c, ∃ h₀, ∀ h, h₀ ≤ h → ∀ (R' : Type) [CommRing R'] (F : R →+* R') (n : ℕ), 1 ≤ n → (∀ x, F (si^[n] x) = F x) →
    nrm si F n (cut (fun u w => π ^ sl u * Ψ u w) h) - ∑ i, F π ^ (s i * n) * nrm si F n (U i).val ∈ Ideal.span {F π ^ c, F π ^ (B * n)}
def PerfectRingExhaustion := ForAllCharts fun K _ C _ S e => CharP (HE.Cl K) C.p ∧ IsField (RegularFixedFunctions C (Set.univ \ {⊤}) e) ∧ (∀ S' : ValuationSubringSet K, Function.Bijective fun x : RegularFixedFunctions C S' e => x ^ C.p) ∧
  (∀ T : Finset (HE.Cl K), (∀ x ∈ T, x ∈ RegularFixedFunctions C (Set.univ \ {⊤}) e) → ∃ S' : ValuationSubringSet K, S ⊆ S' ∧ S'.Finite ∧ ∀ x ∈ T, x ∈ RegularFixedFunctions C S' e ∧ x⁻¹ ∈ RegularFixedFunctions C S' e) ∧
  ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S n, (∀ b, ∃! f, Val C S e z b f) ∧ ∀ b f f', Val C S e z 0 f → Val C S e z b f' → ∀ x, f' x = f x ^ (C.p ^ (C.f * b)) ∧ Fx C n (f x)
def Tor := ForAllCharts fun K _ C _ _ e => ∀ (σ : Type) (T : Term C e σ), ∃ L : List (Term C e σ), (∀ T' ∈ L, ∀ y ∈ T'.L, ∃ u c, y.2 = MvPolynomial.monomial u c ∧ ∃ i, u (Sum.inr i) ≠ 0) ∧
  ∀ n, 1 ≤ n → e ∣ n → ∀ x : σ → HE.Cl K, (∀ i, Fx C n (x i)) → T.val n x = (L.map fun T' => T'.a * (T'.ga : HR.Qb) ^ (n / e) * ∑ᶠ (z : Fin T'.M → HE.Cl K) (_ : ∀ i, Fx C n (z i) ∧ z i ≠ 0),
    (T'.L.map fun y => y.1 (∑ i ∈ Finset.range (C.f * n), WittVector.teichmuller C.p ((MvPolynomial.eval (Sum.elim x z) y.2) ^ (C.p ^ i)))).prod).sum
def DOf : Prop := (SplittingFixedPointUnique → Blk) ∧ (D1 → PerfectRingExhaustion → SymmetricFunctionAlgebra.Slope → Blk → D3) ∧ (D1 → PerfectRingExhaustion → ArtinHasseSplitting → Tr → Tor → D2) ∧ (D1 → PerfectRingExhaustion → Lang → D4)
end PadicSections.G.FunctionFieldLanglands.DworkTheory
