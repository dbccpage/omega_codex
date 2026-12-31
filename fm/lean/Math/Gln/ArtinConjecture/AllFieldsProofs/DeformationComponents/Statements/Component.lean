import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

def ST.comp_exists : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (V : PadicHodge.LRep p C.N)
    (hV : IsCrys 𝒦 (hodge C w) V) (hL : IsLiftQ fun s : 𝒦.fixingSubgroup => (V s).val),
    ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁, ∀ (_ : FiniteDimensional ℚ_[p] E),
      ∃ (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w) X ρ ∧
        ∀ W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p), IsLiftQ W → Conj W (fun s : 𝒦.fixingSubgroup => (V s.1).val) →
          ∃ x : X.Pt, pt ρ x = W

def ST.comp_connects : Prop := ∀ {C : Const p} {w : ℕ} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {E : PField p} {X : Dom E}
    {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X} (hX : IsComp 𝒦 (hodge C w) X ρ) {U U' : PadicHodge.LRep p C.N}
    (hc : Connects 𝒦 (hodge C w) U U') (hU : ∃ x : X.Pt, pt ρ x = fun s => (U s.1).val),
    ∃ x : X.Pt, pt ρ x = fun s => (U' s.1).val

def ST.lemma4 : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p} (X : Dom E)
    (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (hX : IsComp 𝒦 (hodge C w) X ρ),
    ∃ (P : Polynomial X) (k : ℕ), FrobPoly C 𝒦 ρ P k ∧ ∀ i < C.N, P.coeff i ∈ Ideal.span {(p : X)}

def ST.lemma5a : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦),
    ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁, ∀ (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X)
      (P : Polynomial X) (k : ℕ), IsComp 𝒦 (hodge C w) X ρ → ContainsCompanionCrystallineReps C 𝒦 w ρ → FrobPoly C 𝒦 ρ P k →
        IsDomain (Polynomial X ⧸ Ideal.span {P})

def ST.lemma5b : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦) {E : PField p}
    (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (hX : IsComp 𝒦 (hodge C w) X ρ) (hVa : ContainsCompanionCrystallineReps C 𝒦 w ρ)
    (c : ℝ) (hc : c < 1),
    X.Dense fun x => ∃ α, Roots 𝒦 (pt ρ x) α ∧ ∃ i, c < rsize C 𝒦 w (α i)

def ST.prodFam : Prop := ∀ {E : PField p} (X : Dom E) (hX : GeomIrr X) (I : Type) [Finite I],
    ∃ (Y : Dom E) (f : I → X →+* Y), (∀ u, IsMap (f u)) ∧
      (∀ x : I → X.Pt, ∃ y : Y.Pt, ∀ u, y.f.comp (f u) = (x u).f) ∧
      (∀ y y' : Y.Pt, (∀ u, y.f.comp (f u) = y'.f.comp (f u)) → y = y') ∧
      ∀ Z : X.Pt → Prop, X.Dense Z → Y.Dense fun y => ∀ u, ∃ x : X.Pt, x.f = y.f.comp (f u) ∧ Z x

end ArtinAllFieldsProofs.CrystallinePath
