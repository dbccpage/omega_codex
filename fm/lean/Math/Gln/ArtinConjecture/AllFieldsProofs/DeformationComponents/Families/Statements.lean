import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LeavingOrdinaryComponent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

def zs (C : Const p) (i : Fin C.N) : PadicAlgCl p := (1 + (p : PadicAlgCl p)) ^ (2 ^ (i.val + 1))

def basePointMarks (C : Const p) (𝒦 : PField p) (i : Fin C.N) : PadicAlgCl p := zs C i ^ (resDeg 𝒦 / 2)

def IsUniformiserCubeDvd {E : PField p} (ϖ : IntegerSubring₂ E) : Prop :=
  ‖(ϖ : PadicAlgCl p)‖ < 1 ∧ (∀ o : IntegerSubring₂ E, ‖(o : PadicAlgCl p)‖ < 1 → ϖ ∣ o) ∧ ϖ ^ 3 ∣ (p : IntegerSubring₂ E)

def IsLargeCoefficientField (C : Const p) (𝒦 : PField p) {E : PField p} (ϖ : IntegerSubring₂ E) : Prop :=
  FiniteDimensional ℚ_[p] E ∧ UnramifiedQuadraticBase C ≤ E ∧
    (∀ a : PadicAlgCl p, (∀ s ∈ 𝒦.fixingSubgroup, s a = a) → ∀ γ : PadicAbsoluteGaloisGroup₂ p, γ a ∈ E) ∧ IsUniformiserCubeDvd ϖ

def Big (C : Const p) (𝒦 : PField p) : Prop :=
  UnramifiedQuadraticBase C ≤ 𝒦 ∧ ∀ s ∈ 𝒦.fixingSubgroup, (p : ℤ_[p]) ∣ (epsL s : ℤ_[p]) - 1

def ThroughV (C : Const p) {𝒦 : PField p} {E : PField p} {I : Type} {B : Dom E} (w : B)
    (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B) (w₀ : PadicAlgCl p) (V : PadicHodge.LRep p C.N)
    (z₀ : Fin C.N → PadicAlgCl p) : Prop :=
  Through w ρ z w₀ (fun _ s => (V s.1).val) fun _ => z₀

structure BaseRep (C : Const p) (𝒦 : PField p) (w₀ : ℕ) (V : PadicHodge.LRep p C.N) : Prop where
  wt : (p ^ 2 - 1) ∣ w₀ ∧ (w₀ = 0 ∨ 2 * (C.h 0 - C.h (Fin.last _)) < (w₀ : ℤ)) ∧ p ^ 2 ∣ w₀
  crys : IsCrys 𝒦 (hodge C w₀) V
  roots : Roots 𝒦 (fun s => (V s.1).val) (psiRoots C 𝒦 w₀ (basePointMarks C 𝒦))
  one : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, ‖((V s).val - 1) i j‖ ≤ ‖(p : PadicAlgCl p)‖

def TwoCrystallineFamiliesAt (C : Const p) (𝒦 : PField p) (w₀ : ℕ) (V : PadicHodge.LRep p C.N) : Prop :=
  ∀ (I : Type) [Finite I] (E : PField p) (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
    ∀ (Z Z' : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z)
      (w' : Z') (ρ' : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z') (z' : I → Fin C.N → Z'),
      DilationQuotientFamily C 𝒦 ϖ Z w ρ z → DilationQuotientFamily C 𝒦 ϖ Z' w' ρ' z' → IsCrysFam w ρ z → IsCrysFam w' ρ' z' →
      ThroughV C w ρ z w₀ V (basePointMarks C 𝒦) → ThroughV C w' ρ' z' w₀ V (basePointMarks C 𝒦) →
      ((crystallineFamilyDimension C 𝒦 I + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Z →
      ∃ f : Z →+* Z', IsMap f ∧ f w = w' ∧ (∀ u s, (ρ u s).map f = ρ' u s) ∧ ∀ u i, f (z u i) = z' u i

def twistedOrdinaryCharacter (C : Const p) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (w : ℕ) (j : Fin C.N)
    (g : PadicHodge.Γ p) : (PadicHodge.Qp p)ˣ :=
  DworkFamily.St.localCyclotomicCharacter g ^ C.h j * u j g * (if j = Fin.last _ then χ g ^ w else 1)

structure SumAndPoleConditionAt (C : Const p) (w₀ : ℕ) (V : PadicHodge.LRep p C.N) : Prop where
  coef : ∀ g ∈ H0 p, ∀ i j, (V g).val i j ∈ K0 p
  chi : ∃ χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ, IsChi χ ∧ ∃ u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ,
    (∀ j, IsUnr (u j) ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1))) ∧
    (∀ g ∈ H0 p, ∀ i j : Fin C.N, ((0 < i.val ∧ i.val < C.N - 1) ∨ (0 < j.val ∧ j.val < C.N - 1)) →
      (V g).val i j = if i = j then (twistedOrdinaryCharacter C χ u w₀ i g : PadicHodge.Qp p) else 0) ∧
    ∃ x : Fin C.N → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
      (∀ g ∈ H0 p, (((twistedOrdinaryCharacter C χ u w₀ (Fin.last _) g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) •
        ((V g).val.map (algebraMap (PadicHodge.Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
      (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)))) ∧
      ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)) + 1)

def ST.lemma6 : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (w₀ : ℕ) (V : PadicHodge.LRep p C.N)
    (hV : BaseRep C 𝒦 w₀ V) (h2 : SumAndPoleConditionAt C w₀ V),
    TwoCrystallineFamiliesAt C 𝒦 w₀ V

def ST.lemma7a : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (w₀ : ℕ) (V : PadicHodge.LRep p C.N)
    (hV : BaseRep C 𝒦 w₀ V) (I : Type) [Finite I] (E : PField p) (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ),
    ∃ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z),
      DilationQuotientFamily C 𝒦 ϖ Z w ρ z ∧ IsCrysFam w ρ z ∧ ThroughV C w ρ z w₀ V (basePointMarks C 𝒦) ∧ w = (w₀ : Z) ∧
      ((crystallineFamilyDimension C 𝒦 I + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Z

def FamilyThroughInfinitelyMany (C : Const p) (ws : ℕ → ℕ) (Vs : ℕ → PadicHodge.LRep p C.N) (Vinf : PadicHodge.LRep p C.N) (S : Set ℕ) : Prop :=
  ∀ (𝒦 : PField p), FiniteDimensional ℚ_[p] 𝒦 → Big C 𝒦 → ∀ (I : Type) [Finite I] (E : PField p) (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
    ∀ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z), DilationQuotientFamily C 𝒦 ϖ Z w ρ z →
      {n | n ∈ S ∧ ThroughV C w ρ z (ws n) (Vs n) (basePointMarks C 𝒦)}.Infinite →
      (∀ n ∈ S, ThroughV C w ρ z (ws n) (Vs n) (basePointMarks C 𝒦)) ∧ ThroughV C w ρ z 0 Vinf (basePointMarks C 𝒦)

def ST.crystallineFamilyExistence : Prop := ∀ (C : Const p) (ws : ℕ → ℕ) (Vs : ℕ → PadicHodge.LRep p C.N) (Vinf : PadicHodge.LRep p C.N) (S : Set ℕ) (hS : S.Infinite)
    (h71 : FamilyThroughInfinitelyMany C ws Vs Vinf S) (hne : ∀ n ∈ S, ∀ m ∈ S, n ≠ m → ws n ≠ ws m)
    (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (hb : ∀ n ∈ S, BaseRep C 𝒦 (ws n) (Vs n))
    (n₁ : ℕ) (hn₁ : n₁ ∈ S) (I : Type) [Finite I] (E : PField p) (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ),
    ∃ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z),
      DilationQuotientFamily C 𝒦 ϖ Z w ρ z ∧ IsCrysFam w ρ z ∧ ThroughV C w ρ z (ws n₁) (Vs n₁) (basePointMarks C 𝒦) ∧ ThroughV C w ρ z 0 Vinf (basePointMarks C 𝒦) ∧
      ((crystallineFamilyDimension C 𝒦 I + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Z

def MarksOf (C : Const p) {𝒦 : PField p} {I : Type} (V₀ : MatrixFunctionTuple C 𝒦 I) (z₀ : I → Fin C.N → PadicAlgCl p) : Prop :=
  ∀ u i (s : 𝒦.fixingSubgroup), HasDeg s.1 (resDeg 𝒦) → V₀ u s i i = toQ (epsL s.1) ^ C.h i * z₀ u i

def ST.lemma8 : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (Vinf : PadicHodge.LRep p C.N)
    (hV : BaseRep C 𝒦 0 Vinf) (htri : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, j < i → (Vinf s).val i j = 0)
    (hdiag : ∀ (s : 𝒦.fixingSubgroup) (i : Fin C.N), (HasDeg s.1 0 → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i) ∧
      (HasDeg s.1 (resDeg 𝒦) → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i * basePointMarks C 𝒦 i))
    (I : Type) [Finite I] (V₀ : MatrixFunctionTuple C 𝒦 I) (hV₀ : ∀ u, IsOrd C (V₀ u)) (z₀ : I → Fin C.N → PadicAlgCl p)
    (hz₀ : MarksOf C V₀ z₀),
    ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁, ∀ (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
      ∃ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z),
        DilationQuotientFamily C 𝒦 ϖ Z w ρ z ∧ IsCrysFam w ρ z ∧ ThroughV C w ρ z 0 Vinf (basePointMarks C 𝒦) ∧
        Through w ρ z 0 V₀ z₀

def ST.three_b : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (I : Type) [Finite I]
    (V₀ : MatrixFunctionTuple C 𝒦 I) (hV₀ : ∀ u, IsOrd C (V₀ u)) (z₀ : I → Fin C.N → PadicAlgCl p) (hz₀ : MarksOf C V₀ z₀)
    (E : PField p) (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z)
    (z : I → Fin C.N → Z) (hZ : DilationQuotientFamily C 𝒦 ϖ Z w ρ z) (hc : IsCrysFam w ρ z) (ht : Through w ρ z 0 V₀ z₀),
    IsFam C w ρ (fun u i b => b.f (z u i)) ∧ ∃ b₀ : Z.Pt, b₀.f w = 0 ∧ (∀ u s, (ρ u s).map b₀.f = V₀ u s) ∧
      ∀ u, TrueAt C b₀ w (ρ u) (fun i b => b.f (z u i))

def PartD (C : Const p) {𝒦 : PField p} {E E' : PField p} {I : Type} {X : Dom E'} (ρX : 𝒦.fixingSubgroup → Mat (2 * C.b) X)
    (w₁ : ℕ) {N : Dom E} (w : N) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) N) (z : I → Fin C.N → N.Pt → PadicAlgCl p) : Prop :=
  w = (w₁ : N) ∧ ∀ (x : I → X.Pt) (α : I → PadicAlgCl p),
    (∀ u, ∃ β, Roots 𝒦 (pt ρX (x u)) β ∧ ∃ i, β i = α u) →
    ∃ n : N.Pt, (∀ u, pt (ρ u) n = pt ρX (x u)) ∧ ∀ u, ∃ β, Roots 𝒦 (pt ρX (x u)) β ∧ β 0 = α u ∧
      z u (Fin.last _) n = β 0 * (p : PadicAlgCl p) ^ ((resDeg 𝒦 : ℤ) * (C.h (Fin.last _) + ((w₁ / 2 : ℕ) : ℤ))) ∧
      ∀ i : Fin C.N, ∀ h : i.val + 1 < C.N, z u i n = β ⟨i.val + 1, h⟩ * (p : PadicAlgCl p) ^ ((resDeg 𝒦 : ℤ) * C.h i)

def ST.lemma7 : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (w₁ : ℕ) (V' : PadicHodge.LRep p C.N)
    (hV : BaseRep C 𝒦 w₁ V') (hw₁ : 0 < w₁) (I : Type) [Finite I],
    ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁, ∀ (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
    ∀ (X : Dom E) (ρX : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w₁) X ρX → ContainsCompanionCrystallineReps C 𝒦 w₁ ρX →
      (∃ x : X.Pt, pt ρX x = fun s => (V' s.1).val) →
      ∃ (Zc : Dom E) (wc : Zc) (ρc : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Zc) (zc : I → Fin C.N → Zc)
        (B : Dom E) (wB : B) (ρB : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (zB : I → Fin C.N → B.Pt → PadicAlgCl p)
        (N : Dom E) (wN : N) (ρN : I → 𝒦.fixingSubgroup → Mat (2 * C.b) N) (zN : I → Fin C.N → N.Pt → PadicAlgCl p)
        (g : Zc →+* B) (h : N →+* B),
        DilationQuotientFamily C 𝒦 ϖ Zc wc ρc zc ∧ IsCrysFam wc ρc zc ∧ ThroughV C wc ρc zc w₁ V' (basePointMarks C 𝒦) ∧
        IsFam C wB ρB zB ∧ IsFam C wN ρN zN ∧
        IsFamMap C g wc ρc (fun u i b => b.f (zc u i)) wB ρB zB ∧ IsFamMap C h wN ρN zN wB ρB zB ∧
        Function.Injective h ∧ PartD C ρX w₁ wN ρN zN

def OrdinaryTupleProperty (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w₁ : ℕ) (V' : PadicHodge.LRep p C.N) : Prop :=
  ∀ (I : Type) [Finite I] (V₀ : MatrixFunctionTuple C 𝒦 I), (∀ u, IsOrd C (V₀ u)) →
    ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁,
    ∀ (X : Dom E) (ρX : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w₁) X ρX → ContainsCompanionCrystallineReps C 𝒦 w₁ ρX →
      (∃ x : X.Pt, pt ρX x = fun s => (V' s.1).val) →
      ∃ (Z : Dom E) (wZ : Z) (ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (zZ : I → Fin C.N → Z.Pt → PadicAlgCl p)
        (B : Dom E) (wB : B) (ρB : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (zB : I → Fin C.N → B.Pt → PadicAlgCl p)
        (N : Dom E) (wN : N) (ρN : I → 𝒦.fixingSubgroup → Mat (2 * C.b) N) (zN : I → Fin C.N → N.Pt → PadicAlgCl p)
        (f : Z →+* B) (h : N →+* B),
        IsFam C wZ ρZ zZ ∧ IsFam C wB ρB zB ∧ IsFam C wN ρN zN ∧
        (∃ b₀ : Z.Pt, b₀.f wZ = 0 ∧ (∀ u s, (ρZ u s).map b₀.f = V₀ u s) ∧ ∀ u, TrueAt C b₀ wZ (ρZ u) (zZ u)) ∧
        IsFamMap C f wZ ρZ zZ wB ρB zB ∧ IsFamMap C h wN ρN zN wB ρB zB ∧ Function.Injective h ∧
        PartD C ρX w₁ wN ρN zN

def ST.three : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦)
    (w₁ : ℕ) (V' Vinf : PadicHodge.LRep p C.N) (hV' : BaseRep C 𝒦 w₁ V') (hw₁ : 0 < w₁) (hVinf : BaseRep C 𝒦 0 Vinf)
    (htri : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, j < i → (Vinf s).val i j = 0)
    (hdiag : ∀ (s : 𝒦.fixingSubgroup) (i : Fin C.N), (HasDeg s.1 0 → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i) ∧
      (HasDeg s.1 (resDeg 𝒦) → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i * basePointMarks C 𝒦 i))
    (h6' : TwoCrystallineFamiliesAt C 𝒦 w₁ V') (h6inf : TwoCrystallineFamiliesAt C 𝒦 0 Vinf)
    (hZ : ∀ (I : Type) [Finite I] (E : PField p) (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
      ∃ (Z : Dom E) (w : Z) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (z : I → Fin C.N → Z),
        DilationQuotientFamily C 𝒦 ϖ Z w ρ z ∧ IsCrysFam w ρ z ∧ ThroughV C w ρ z w₁ V' (basePointMarks C 𝒦) ∧ ThroughV C w ρ z 0 Vinf (basePointMarks C 𝒦) ∧
        ((crystallineFamilyDimension C 𝒦 I + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Z),
    OrdinaryTupleProperty C 𝒦 w₁ V'

end ArtinAllFieldsProofs.CrystallinePath
