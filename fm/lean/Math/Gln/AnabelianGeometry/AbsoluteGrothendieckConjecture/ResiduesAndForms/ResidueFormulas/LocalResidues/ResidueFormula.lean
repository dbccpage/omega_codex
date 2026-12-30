import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonProof
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.TraceIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.HomogeneousTaylorExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.HighOrderVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.VanishingComponent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.MonomialDenominatorCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.LocalRingCase

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

open scoped Classical in
theorem localResidueSumFormula_of (hKA : omitVarAlgClosureProperties) (hT56 : residuePlacesComparison) (hT3 : incidenceTraceIdentity) (htay : homogeneousTaylorExpansion) (hreg : highOrderVanishingResidueSum)
    (hemp : noPlaceOnVanishingComponent) (hpa : residueFormulaPowerCase) (hga : residueFormulaGeneralCase)
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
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
          D' (i r) (u (yr r) (b r)))) :
    ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0) :=
  hga (hpa hKA hT56 hT3) htay hreg hemp K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr hyr b i hi G ι hι
    w q a hqa n A B hA hB hBq φ hφ

open scoped Classical in
theorem localResidueSumFormula_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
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
          D' (i r) (u (yr r) (b r)))) :
    ∑ r, (if eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 then
        ∑ᶠ V : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r) //
          placeLiesOver (fun j => algebraMap HH Ω (u (yr r) j)) (G r) (ι r) q a V},
          AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V.1 (φ r)
      else 0) =
      eval q A / eval q B *
        ∑ c, (if areProportional (fun j => algebraMap K k (x c j)) q then
          ∑ j, algebraMap K k (w j) * algebraMap K k (x c j) else 0) :=
  localResidueSumFormula_of omitVarAlgClosureProperties_holds residuePlacesComparison_holds incidenceTraceIdentity_holds homogeneousTaylorExpansion_holds highOrderVanishingResidueSum_holds noPlaceOnVanishingComponent_holds residueFormulaPowerCase_thm
    residueFormulaGeneralCase_thm K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr hyr b i hi G ι hι w q a hqa n A B hA hB
    hBq φ hφ

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
