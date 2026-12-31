import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Defs

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

open scoped Classical

def omitVarAlgClosureProperties : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)),
    (∀ l, l ≠ a → algebraMap HH Ω (extensionVar K d HH l) ∈ (omitVarAlgClosure K d HH Ω k a)) ∧
      IsAlgClosed (omitVarAlgClosure K d HH Ω k a) ∧ Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (extensionVar K d HH a))

def residuePlacesComparison : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)))
    (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0)
    (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω)
    (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0) (n : ℕ) (A B : MvPolynomial (Fin (d + 1)) k) (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous n)
    (hBq : eval q B ≠ 0) (φ : ∀ r, G r)
    (hφ : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r))))
    [∀ r, Algebra (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))]
    [∀ r, IsScalarTower (omitVarAlgClosure K d HH Ω k a) (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))]
    [∀ r, FiniteDimensional (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))]
    (hX : ∀ r, (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) RatFunc.X : Ω) =
      algebraMap HH Ω (extensionVar K d HH a)) (r : Fin N),
    eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
    ∑ V ∈ (AbsoluteGrothendieck.ResiduesAndForms.C.Res.finite_liesOver_thm (F := (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))) (Polynomial.monic_X_sub_C (incidenceParameter K d HH Ω k a q))
        (Polynomial.irreducible_X_sub_C (incidenceParameter K d HH Ω k a q))).toFinset, AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V (scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) (A) (B)) =
      algebraMap k (omitVarAlgClosure K d HH Ω k a) (∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V}, AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r))

def incidenceTraceIdentity : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)))
    (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0) (n : ℕ) (μ : MvPolynomial (Fin (d + 1)) k) (hμ : μ.IsHomogeneous n)
    [∀ r, Algebra (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))]
    [∀ r, IsScalarTower (omitVarAlgClosure K d HH Ω k a) (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))]
    [∀ r, FiniteDimensional (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))]
    (hX : ∀ r, (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) RatFunc.X : Ω) =
      algebraMap HH Ω (extensionVar K d HH a)),
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (Polynomial.X - Polynomial.C (incidenceParameter K d HH Ω k a q))
        (∑ r, Algebra.trace (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) (scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) (μ) (X a ^ n))) =
      algebraMap k (omitVarAlgClosure K d HH Ω k a) (eval q μ / eval q (X a ^ n : MvPolynomial (Fin (d + 1)) k) *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0))

def noPlaceOnVanishingComponent : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω] (n : ℕ) (v : Fin n → Ω)
    (hv : ∀ j, v j ≠ 0) (b : Fin n) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G] (ι : G →ₐ[k] Ω)
    (hι : presentsGeometricComponent k v b G ι) (q : Fin n → k) (a : Fin n) (hqa : q a ≠ 0) (m : ℕ)
    (B : MvPolynomial (Fin n) k) (hB : B.IsHomogeneous m) (hBq : eval q B ≠ 0)
    (hBv : eval₂ (algebraMap k Ω) v B = 0) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G), ¬ placeLiesOver v G ι q a V

def homogeneousTaylorExpansion : Prop :=
  ∀ (k : Type) [Field k] (n : ℕ) (q : Fin n → k) (a : Fin n), q a ≠ 0 →
    ∀ (m : ℕ) (A B : MvPolynomial (Fin n) k), A.IsHomogeneous m → B.IsHomogeneous m →
      eval q B ≠ 0 → ∀ N : ℕ, ∃ (m' : ℕ) (μ : MvPolynomial (Fin n) k), μ.IsHomogeneous m' ∧
        A * X a ^ m' - μ * B ∈
          Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a) ^ N

def highOrderVanishingResidueSum : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)))
    (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0)
    (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω)
    (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0) (r : Fin N),
    ∃ N₀ : ℕ, ∀ (m : ℕ) (A' B' : MvPolynomial (Fin (d + 1)) k), A'.IsHomogeneous m →
      B'.IsHomogeneous m → eval q B' ≠ 0 →
      A' ∈ Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a) ^ N₀ →
      ∀ φ' : G r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B' ≠ 0 →
        ι r φ' = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A' / eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B' *
          algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
            D' (i r) (u (yr r) (b r))) →
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) // placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 φ' = 0

def residueFormulaPowerCase : Prop :=
  omitVarAlgClosureProperties → residuePlacesComparison → incidenceTraceIdentity →
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)))
    (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0)
    (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω)
    (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0) (n : ℕ) (A B : MvPolynomial (Fin (d + 1)) k) (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous n)
    (hBq : eval q B ≠ 0) (φ : ∀ r, G r)
    (hφ : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r)))),
    B = X a ^ n → ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0)

def residueFormulaGeneralCase : Prop :=
  (∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)))
    (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0)
    (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω)
    (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0) (n : ℕ) (A B : MvPolynomial (Fin (d + 1)) k) (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous n)
    (hBq : eval q B ≠ 0) (φ : ∀ r, G r)
    (hφ : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r)))),
    B = X a ^ n → ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0)) →
  homogeneousTaylorExpansion → highOrderVanishingResidueSum → noPlaceOnVanishingComponent →
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (N : ℕ) (yr : Fin N → Y)
    (hyr : ∀ y, ∃! r, sameVanishingIdeal k (fun j => algebraMap HH Ω (u y j))
      (fun j => algebraMap HH Ω (u (yr r) j)))
    (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0)
    (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω)
    (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r)) (w : Fin (d + 1) → K) (q : Fin (d + 1) → k) (a : Fin (d + 1)) (hqa : q a ≠ 0) (n : ℕ) (A B : MvPolynomial (Fin (d + 1)) k) (hA : A.IsHomogeneous n) (hB : B.IsHomogeneous n)
    (hBq : eval q B ≠ 0) (φ : ∀ r, G r)
    (hφ : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r)))),
    ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0)

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
