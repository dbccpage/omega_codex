import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionStatement

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedVariables false

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

open scoped Classical

def presentationChainRule : Prop :=
  ∀ (k : Type) [Field k] [CharZero k]
    (F₁ : Type) [Field F₁] [Algebra k F₁] [Algebra (RatFunc k) F₁]
    [FiniteDimensional (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
    (F₂ : Type) [Field F₂] [Algebra k F₂] [Algebra (RatFunc k) F₂]
    [FiniteDimensional (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
    (e : F₁ ≃ₐ[k] F₂) (f : F₁),
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx k F₂ (e f) =
      e (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx k F₁ f) * AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx k F₂ (e (algebraMap (RatFunc k) F₁ RatFunc.X))

def placesUnderIsomorphism : Prop :=
  ∀ (k : Type) [Field k] [CharZero k]
    (F₁ : Type) [Field F₁] [Algebra k F₁] [Algebra (RatFunc k) F₁]
    [FiniteDimensional (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
    (F₂ : Type) [Field F₂] [Algebra k F₂] [Algebra (RatFunc k) F₂]
    [FiniteDimensional (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
    (e : F₁ ≃ₐ[k] F₂),
    ∃ p : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F₁ ≃ AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F₂,
      ∀ V, (p V).1.comap (e : F₁ →+* F₂) = V.1

def residueChangeOfVariable : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (F₁ : Type) [Field F₁] [Algebra k F₁] [Algebra (RatFunc k) F₁]
    [FiniteDimensional (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
    (F₂ : Type) [Field F₂] [Algebra k F₂] [Algebra (RatFunc k) F₂]
    [FiniteDimensional (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
    (e : F₁ ≃ₐ[k] F₂) (V₁ : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F₁) (V₂ : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F₂)
    (hV : V₂.1.comap (e : F₁ →+* F₂) = V₁.1) (f : F₁),
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V₁ f =
      AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V₂ (e f * AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx k F₂ (e (algebraMap (RatFunc k) F₁ RatFunc.X)))

def residueSumConstantExtension : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k]
    (F : Type) [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    (F' : Type) [Field F'] [Algebra k' F'] [Algebra (RatFunc k') F']
    [FiniteDimensional (RatFunc k') F'] [IsScalarTower k' (RatFunc k') F']
    (ι : F →+* F') (hι : AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsConstExt k k' ι) (P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F → Prop)
    (S : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k' F'))
    (h1 : ∀ V' ∈ S, ∀ V, AbsoluteGrothendieck.ResiduesAndForms.C.Res.Over ι V' V → P V)
    (h2 : ∀ V, P V → ∀ V', AbsoluteGrothendieck.ResiduesAndForms.C.Res.Over ι V' V → V' ∈ S) (f : F),
    ∑ V' ∈ S, AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V' (ι f) =
      algebraMap k k' (∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F // P V}, AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 f)

def constantFieldIsAlgClosed : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω]
    (k : Type) [Field k] [Algebra k Ω] (a : Fin (d + 1)), IsAlgClosed (omitVarAlgClosure K d HH Ω k a)

def coordinateTranscendence : Prop :=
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
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)) (y : Y) (b i : Fin (d + 1)) (hi : D' i (u y b) ≠ 0),
    Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (u y b))

def presentationConstantExtension : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω]
    (k' : IntermediateField k Ω) {n : ℕ} (v : Fin n → Ω) (b : Fin n)
    (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
    (ι : G →ₐ[k] Ω) (hι : presentsGeometricComponent k v b G ι) (hb : Transcendental k' (v b)),
    ∃ (Fx : Type) (_ : Field Fx) (_ : Algebra k' Fx) (_ : Algebra (RatFunc k') Fx)
      (_ : FiniteDimensional (RatFunc k') Fx) (_ : IsScalarTower k' (RatFunc k') Fx)
      (e : Fx ≃ₐ[k'] IntermediateField.adjoin k' (Set.range v)) (ι' : G →+* Fx),
      AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsConstExt k k' ι' ∧ ((e (algebraMap (RatFunc k') Fx RatFunc.X) : Ω) = v b) ∧
        ∀ g : G, ((e (ι' g) : IntermediateField.adjoin k' (Set.range v)) : Ω) = ι g

def placeLiesOverIncidenceIff : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (d : ℕ) (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω]
    (hk : Algebra.IsAlgebraic K k)
    (hkΩ : ∀ c : K, algebraMap k Ω (algebraMap K k c) = algebraMap HH Ω (extensionConstHom K d HH c))
    (a : Fin (d + 1)) (v : Fin (d + 1) → HH) (hv : ∀ j, v j ≠ 0)
    (hrel : ∑ j, extensionVar K d HH j * v j = 0) (b : Fin (d + 1))
    (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
    (ι : G →ₐ[k] Ω) (hι : presentsGeometricComponent k (fun j => algebraMap HH Ω (v j)) b G ι)
    [Algebra (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (v j)))]
    [IsScalarTower (omitVarAlgClosure K d HH Ω k a) (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (v j)))]
    [FiniteDimensional (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (v j)))]
    (hX : (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (v j))) RatFunc.X : Ω) =
      algebraMap HH Ω (extensionVar K d HH a))
    (q : Fin (d + 1) → k) (hqa : q a ≠ 0)
    (V' : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (v j)))) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G)
    (hVV' : ∀ (g : G) (z : (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (v j)))), (z : Ω) = ι g → (z ∈ V'.1 ↔ g ∈ V.1)),
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOver V' (Polynomial.X - Polynomial.C (incidenceParameter K d HH Ω k a q)) ↔
      placeLiesOver (fun j => algebraMap HH Ω (v j)) G ι q a V

def derivationOnCoordinates : Prop :=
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
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)) (y : Y)
    [Algebra (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j)))]
    [IsScalarTower (omitVarAlgClosure K d HH Ω k a) (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j)))]
    [FiniteDimensional (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j)))]
    (hX : (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j))) RatFunc.X : Ω) =
      algebraMap HH Ω (extensionVar K d HH a))
    (j : Fin (d + 1)),
    (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u y j)))
        ⟨algebraMap HH Ω (u y j), IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : Ω) =
      algebraMap HH Ω (D' a (u y j))

def scaledFormCoeffFormula : Prop :=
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
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)) (y : Y) (w : Fin (d + 1) → K) (A B : MvPolynomial (Fin (d + 1)) k),
    (scaledFormCoeffInComponentField K d HH u M Ω k a w y A B : Ω) =
      eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u y j)) B *
        algebraMap HH Ω (M y * (∑ j, algebraMap K HH (w j) * u y j) * u y a)

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
