import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ShiftedDegreeIdentity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def ReciprocityOnePlus : Prop := ∀ p b : ℕ, p.Prime → ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ _ => ∀ (T : UnitRootTestData ka K k) (R : Type) [CommRing R] [Algebra k R] (γ : Fin T.m → R) (d μ : ℕ), T.IsBoundedTestData p b →
  Ideal.span (Set.range γ) ^ (d + 1) = ⊥ → T.s * d < μ → ∃ Y : Ide ka K →* Rˣ, (∀ x ∈ RaySubgroupOfDivisor (Finsupp.single T.a₀ (μ : ℤ)), Y x = 1) ∧ ∀ x ≠ T.a₀, (Y (piE T.pi (Finsupp.single x 1)) : R) = T.NormOnePlusAtPlace γ x
structure FrobeniusShiftedData (k L κ F : Type) [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra κ F] (n m : ℕ) where
  (φ : F →ₐ[κ] F) (fr : B.HPlace κ F ≃ B.HPlace κ F) (up : B.HPlace k L → B.HPlace κ F) (θ : B.HPlace κ F) (r : F) (c : B.HDiv κ F) (w : L)
  (Γ : Option (Fin n) → Option (Fin m) → F) (A : Option (Fin n) → Option (Fin m) → Fin n → κ)
section
variable {ka K k L κ F : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
  {R : Type} [CommRing R] [Algebra κ R] (T : UnitRootTestData ka K k) (c : GeometricCurveData ka K k L) (D : DualNodeData k L T.m) (M : FrobeniusShiftedData k L κ F D.n T.m)
def FrobeniusShiftedData.j (f : K) : F := algebraMap L F (algebraMap K L f)
def FrobeniusShiftedData.pt (l : ℕ) : B.HPlace κ F := M.fr.symm^[l] M.θ
def FrobeniusShiftedData.xi (a : Option (Fin D.n)) : B.HPlace κ F → F := a.elim (Pi.single (M.fr M.θ) 1) fun a => Function.extend M.up (fun x => algebraMap L F (D.ξ (some a) x)) 0
def FrobeniusShiftedData.MovedDivisor : B.HDiv κ F := Finsupp.mapDomain M.up (D.E - Finsupp.single D.a₀ (T.δ : ℤ)) + M.c
def FrobeniusShiftedData.IsAdmissibleMovedData (Y : Finset (B.HPlace ka K)) (N₂ : ℕ) : Prop := B.IsFunField κ F ∧ (∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) ∧
  Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤ ∧ (∀ f, M.φ (algebraMap L F f) = algebraMap L F (c.φ f)) ∧ (∀ x, (M.fr x).1 = x.1.comap (M.φ : F →+* F)) ∧
  (∀ x, (M.up x).1.comap (algebraMap L F) = x.1) ∧ M.r ≠ 0 ∧ (∀ x, dvF κ M.r x = (Finsupp.single M.θ 1 - Finsupp.single (M.up D.z) 1 + M.c : B.HDiv κ F) x - Nat.card ka * M.c (M.fr x)) ∧
  (∀ x, c.bl x ∈ insert T.z Y → M.c (M.up x) = 0 ∧ M.θ ≠ M.up x) ∧ M.c (M.fr M.θ) = 0 ∧ (∀ l ≤ N₂, M.c (FrobeniusShiftedData.pt T D M l) = 0) ∧ T.a₀ ∈ Y ∧ T.z ∉ Y ∧
  (∀ x, c.bl x ∉ Y → D.E x = 0 ∧ c.K0 x = 0 ∧ (∀ a, D.ξ (some a) x = 0) ∧ dvF k M.w x = 0 ∧ algebraMap K L (T.pi T.z) ∈ x.1 ∧
    c.om (Pi.single x (algebraMap K L (T.pi T.z) - algebraMap k L (vl x (algebraMap K L (T.pi T.z))))⁻¹) = vl x M.w) ∧ M.w ≠ 0 ∧
  (∀ η ∈ PadicSections.K.RepartitionSpace κ F, ∃! y : Fin D.n → κ, ∃ f, η - PadicSections.K.PrincipalRepartition κ f - ∑ a, y a • FrobeniusShiftedData.xi T D M (some a) ∈ PadicSections.K.RrA (FrobeniusShiftedData.MovedDivisor T D M)) ∧
  ∀ a i, (fun x => M.φ (FrobeniusShiftedData.xi T D M a (M.fr x)) * i.elim 1 (fun i => FrobeniusShiftedData.j (L := L) (T.e i)) / (algebraMap L F D.g₀ * M.r)) - PadicSections.K.PrincipalRepartition κ (M.Γ a i) -
    ∑ b, M.A a i b • FrobeniusShiftedData.xi T D M (some b) ∈ PadicSections.K.RrA (FrobeniusShiftedData.MovedDivisor T D M)
def FrobeniusShiftedData.divisorValueProduct (E : B.HDiv ka K) : κ := ∏ᶠ x : B.HPlace k L, vl (M.up x) M.r ^ E (c.bl x)
def FrobeniusShiftedData.G1 (γ : Fin T.m → R) (l : ℕ) : R := 1 + ∑ i, vl (FrobeniusShiftedData.pt T D M l) (FrobeniusShiftedData.j (L := L) (T.e i)) • γ i
def FrobeniusShiftedData.ShiftedMatrixEntry₂ (γ : Fin T.m → R) (a : Option (Fin D.n)) (b : Fin D.n) : Polynomial R := Polynomial.X * Polynomial.C (algebraMap κ R (M.A a none b) - ∑ i, M.A a (some i) b • γ i)
def FrobeniusShiftedData.MovedPointIdentity (γ : Fin T.m → R) (μ : ℕ) (X : Ide ka K →* Rˣ) (Rp : ℕ → Finset (B.HDiv ka K)) (N : ℕ) : Prop :=
  ∑ E ∈ Rp N, ∑ᶠ u, (FrobeniusShiftedData.divisorValueProduct T c D M E * vl (FrobeniusShiftedData.pt T D M (μ + N - 1)) (FrobeniusShiftedData.j (L := L) (∏ᶠ (w : K) (_ : w ∈ B.LSp (E + Finsupp.single T.a₀ (μ : ℤ)) ∧ T.om (w • onF {T.a₀} (unitIdeleRepresentative {T.a₀} μ u)) = 1), w))) •
      (X (piE T.pi E * unitIdeleRepresentative {T.a₀} μ u) : R) =
    -(FrobeniusShiftedData.divisorValueProduct T c D M T.K0 * vl M.θ (algebraMap L F (D.g₀ / M.w) * M.r / (FrobeniusShiftedData.j (L := L) (T.pi T.z : K) - algebraMap κ F (vl M.θ (FrobeniusShiftedData.j (L := L) (T.pi T.z : K)))))) • (X (piE T.pi T.K0) : R) * FrobeniusShiftedData.G1 T D M γ 0 *
    ∑ j ∈ Finset.range (D.n + 1), ∑ a : Option (Fin D.n), (a.elim (1 - Matrix.of fun a b => FrobeniusShiftedData.ShiftedMatrixEntry₂ T D M γ (some a) b).det
        (Matrix.vecMul (FrobeniusShiftedData.ShiftedMatrixEntry₂ T D M γ none) (1 - Matrix.of fun a b => FrobeniusShiftedData.ShiftedMatrixEntry₂ T D M γ (some a) b).adjugate)).coeff j *
      (algebraMap κ R (vl (FrobeniusShiftedData.pt T D M (N + 1 - T.g.toNat + j)) (M.Γ a none)) - ∑ i, vl (FrobeniusShiftedData.pt T D M (N + 1 - T.g.toNat + j)) (M.Γ a (some i)) • γ i) *
      ∏ l ∈ Finset.Icc 1 (N + 1 - T.g.toNat + j), vl (FrobeniusShiftedData.pt T D M l) (algebraMap L F D.g₀ * M.r) • FrobeniusShiftedData.G1 T D M γ l
end
def ForAllDualData (P : ∀ (_ _ : ℕ) (ka K k L : Type) [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (T : UnitRootTestData ka K k) (_ : GeometricCurveData ka K k L) (_ : DualNodeData k L T.m), Prop) : Prop :=
  ∀ p b : ℕ, p.Prime → ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ (T : UnitRootTestData ka K k) (L : Type) [Field L] [Algebra k L] [Algebra K L] c D, b + 2 ≤ f → T.IsBoundedTestData p b → 2 ≤ T.δ → DualNodeData.IsCompatibleDualData T c D → P p b ka K k L T c D
def ReciprocityOverBaseField : Prop := ForAllDualData fun _ _ _ _ k L _ _ _ _ _ _ _ _ T c D => ∀ (M : FrobeniusShiftedData k L k L D.n T.m) Y (R : Type) [CommRing R] [Algebra k R] (γ : Fin T.m → R) μ X Rp (N : ℕ), FrobeniusShiftedData.IsAdmissibleMovedData T c D M Y (μ + N + D.n + 1) →
  T.XX γ μ X Rp → T.IsSquareZeroTuple γ → T.g + 1 < N → (∀ E ∈ Rp N, E.support ⊆ Y) → (μ + N + D.n + 1 + T.g : ℤ) < (c.bl M.θ).deg → FrobeniusShiftedData.MovedPointIdentity T c D M γ μ X Rp N
def ReciprocityOverExtensionField : Prop := ForAllDualData fun _ _ _ _ k L _ _ _ _ _ _ _ _ T c D => ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F] (M : FrobeniusShiftedData k L κ F D.n T.m) Y
  (R : Type) [CommRing R] [Algebra k R] [Module.Finite k R] (γ : Fin T.m → R) μ X Rp (N : ℕ) (R' : Type) [CommRing R'] [Algebra κ R'] (h : R →+* R'), Algebra.trdeg k κ = 1 →
  (∀ a, h (algebraMap k R a) = algebraMap κ R' (algebraMap k κ a)) → FrobeniusShiftedData.IsAdmissibleMovedData T c D M Y (μ + N + D.n + 1) → M.θ ∉ Set.range M.up → T.XX γ μ X Rp → T.IsSquareZeroTuple γ → T.g + 1 < N →
  (∀ E ∈ Rp N, E.support ⊆ Y) → FrobeniusShiftedData.MovedPointIdentity T c D M (h ∘ γ) μ ((Units.map (h : R →* R')).comp X) Rp N
def Q1x : Prop := ForAllDualData fun p b _ K k L _ _ _ _ _ _ _ _ T c D => ∀ Y₀ (N₂ : ℕ), T.z ∉ Y₀ → ∃ (κ F : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : Field F) (_ : Algebra k κ) (_ : Algebra κ F) (_ : Algebra L F)
  (M : FrobeniusShiftedData k L κ F D.n T.m) (ι : κ →ₐ[k] HahnSeries ℚ k), ∃ Y ⊇ Y₀, Algebra.trdeg k κ = 1 ∧ FrobeniusShiftedData.IsAdmissibleMovedData T c D M Y N₂ ∧ M.θ ∉ Set.range M.up ∧
    (∀ l f, ι (vl (FrobeniusShiftedData.pt T D M l) (algebraMap L F f)) = DualNodeData.th T D l f) ∧ ∀ cl : HahnSeries ℚ k → Prop, (cl = fun x => ∀ r : ℚ, r * p ^ b < 1 → x.coeff r = 0) →
    (∀ x, c.bl x ∈ Y → cl (ι (vl (M.up x) M.r) - 1)) ∧ (∀ a i e, cl (ι (M.A a i e - algebraMap k κ (D.A a i e)))) ∧
    cl (ι (vl M.θ (FrobeniusShiftedData.j (L := L) (T.pi T.z : K) * M.r / (FrobeniusShiftedData.j (L := L) (T.pi T.z : K) - algebraMap κ F (vl M.θ (FrobeniusShiftedData.j (L := L) (T.pi T.z : K)))))) - 1) ∧
    ∀ l, cl (ι (vl (FrobeniusShiftedData.pt T D M l) (algebraMap L F D.g₀ * (M.r - 1)))) ∧ ∀ a i, cl (ι (vl (FrobeniusShiftedData.pt T D M l) (algebraMap L F D.g₀ * (M.r * M.Γ a i - algebraMap L F (D.Γ a i)))))
def XExOf : Prop := ReciprocityOnePlus → AffineHyperplaneProductFirst → AffineHyperplaneProductSecond → XEx
def ReciprocityBaseFieldReduction : Prop := ReciprocityOnePlus → AffineHyperplaneProductSecond → CzL → TraceFormulaModP → Cyc → ReciprocityOverBaseField
def ReciprocityExtensionOfBaseField : Prop := ReciprocityOverBaseField → ReciprocityOverExtensionField
def ShiftedDegreeSecondOfReciprocity : Prop := ReciprocityOverExtensionField → Q1x → ShiftedDegreeSecondProperty

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
