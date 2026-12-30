import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def sameVanishingIdeal (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ}
    (a b : Fin n → Ω) : Prop :=
  ∀ P : MvPolynomial (Fin n) k, eval₂ (algebraMap k Ω) a P = 0 ↔ eval₂ (algebraMap k Ω) b P = 0

def presentsGeometricComponent (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} (v : Fin n → Ω) (b : Fin n) (G : Type) [Field G] [Algebra k G]
    [Algebra (RatFunc k) G] (ι : G →ₐ[k] Ω) : Prop :=
  Set.range ι = (IntermediateField.adjoin k (Set.range v) : Set Ω) ∧
    ι (algebraMap (RatFunc k) G RatFunc.X) = v b

def placeLiesOver {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} (v : Fin n → Ω) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G] (ι : G →ₐ[k] Ω)
    (q : Fin n → k) (a : Fin n) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G) : Prop :=
  ∀ j (t : G), ι t = v j / v a →
    t ∈ V.1 ∧ V.1.valuation (t - algebraMap k G (q j / q a)) < 1

def formCoeffMemFunctionField : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (y : Y) (b i : Fin (d + 1)) (hi : D' i (u y b) ≠ 0) (w : Fin (d + 1) → K),
    M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i / D' i (u y b) ∈ pointFunctionField K HH (u y)

def geometricComponentExists : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω] (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c)) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k) (y : Y),
    ∃ (b : Fin (d + 1)) (i : Fin (d + 1)) (G : Type) (_ : Field G) (_ : Algebra k G)
      (_ : Algebra (RatFunc k) G) (_ : FiniteDimensional (RatFunc k) G)
      (_ : IsScalarTower k (RatFunc k) G) (ι : G →ₐ[k] Ω),
      D' i (u y b) ≠ 0 ∧ presentsGeometricComponent k (fun j => algebraMap HH Ω (u y j)) b G ι

def placesOverPointFinite : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} (v : Fin n → Ω) (hv : ∀ j, v j ≠ 0) (l : Fin n) (hl : v l = 1) (b : Fin n) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G] [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G] (ι : G →ₐ[k] Ω) (hι : presentsGeometricComponent k v b G ι) (q : Fin n → k) (a : Fin n) (hqa : q a ≠ 0),
    {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | placeLiesOver v G ι q a V}.Finite

open scoped Classical in
def localResidueSumFormula : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω] (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c)) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y) (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j)) (fun j => algebraMap HH Ω (u (yr r) j))) (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0) (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)] [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)] (ι : ∀ r, G r →ₐ[k] Ω) (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0) (n : ℕ) (A B : MvPolynomial (Fin (d + 1)) k) (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous n) (hBq : eval q B ≠ 0) (φ : ∀ r, G r) (hφ : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 → ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A / eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B * algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) / D' (i r) (u (yr r) (b r)))),
    ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0)

def componentPresentationsExist : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω] (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c)) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k),
    ∃ (N : ℕ) (yr : Fin N → Y) (b i : Fin N → Fin (d + 1)) (G : Fin N → Type)
      (_ : ∀ r, Field (G r)) (_ : ∀ r, Algebra k (G r)) (_ : ∀ r, Algebra (RatFunc k) (G r))
      (_ : ∀ r, FiniteDimensional (RatFunc k) (G r)) (_ : ∀ r, IsScalarTower k (RatFunc k) (G r))
      (ι : ∀ r, G r →ₐ[k] Ω),
      (∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
        (fun j => algebraMap HH Ω (u (yr r) j))) ∧
      (∀ r, D' (i r) (u (yr r) (b r)) ≠ 0) ∧
      ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)

def FormDxCoeffsExist : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH) (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x) [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω] (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c)) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y) (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0) (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)] [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)] (ι : ∀ r, G r →ₐ[k] Ω) (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) (w : Fin (d + 1) → K) (A B : MvPolynomial (Fin (d + 1)) k),
    ∃ φ : ∀ r, G r, ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r)))

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
