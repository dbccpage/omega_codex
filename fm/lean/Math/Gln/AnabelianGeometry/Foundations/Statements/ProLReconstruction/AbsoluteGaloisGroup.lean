import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable (K : Type) [Field K]

abbrev Cl : Type := AlgebraicClosure K

abbrev GK : Type := Cl K ≃ₐ[K] Cl K

variable {K}

def kSet (p : ℕ) : Set (Cl K) := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

def barPart (p : ℕ) (H : Subgroup (GK K)) : Set (GK K) :=
  {g | g ∈ H ∧ ∀ x ∈ kSet (K := K) p, g x = x}

def below (u : ValuationSubring (Cl K)) : ValuationSubring K :=
  u.comap (algebraMap K (Cl K))

def act (g : GK K) (u : ValuationSubring (Cl K)) : ValuationSubring (Cl K) :=
  u.comap (g.symm : Cl K →+* Cl K)

def Fr (p : ℕ) (g : GK K) (u : ValuationSubring (Cl K)) (n : ℕ) : Prop :=
  1 ≤ n ∧ (∀ a : Cl K, g a ∈ u ↔ a ∈ u) ∧
    ∀ a : Cl K, a ∈ u → u.valuation (g a - a ^ (p ^ n)) < 1

def DegIs (p : ℕ) (u : ValuationSubring (Cl K)) (n : ℕ) : Prop :=
  Nat.card (IsLocalRing.ResidueField (below u)) = p ^ n

def OpenNormalIn (H N : Subgroup (GK K)) : Prop :=
  N ≤ H ∧ IsOpen (N : Set (GK K)) ∧ ∀ g ∈ H, ∀ x ∈ N, g * x * g⁻¹ ∈ N

def IsProLElement (l : ℕ) (g : GK K) : Prop :=
  ∀ N : Subgroup (GK K), IsOpen (N : Set (GK K)) → ∃ a : ℕ, g ^ (l ^ a) ∈ N

def rootsField (F : Type) [Field F] (l b : ℕ) : Subfield F :=
  Subfield.closure {x | x ^ (l ^ b) = 1}

noncomputable def adjRoots (l b : ℕ) : IntermediateField K (Cl K) :=
  IntermediateField.adjoin K {x | x ^ (l ^ b) = 1}

structure Datum (K : Type) [Field K] where
  Om : Type
  [fld : Field Om]
  [act : MulSemiringAction (GK K) Om]
  PL : Set (ValuationSubring (Cl K))
  Omm : ℕ → Subfield Om
  Km : ℕ → IntermediateField K (Cl K)
  R : ℕ → Subring Om
  ev : ℕ → ValuationSubring (Cl K) → Om → Cl K

attribute [instance] Datum.fld Datum.act

variable (p l : ℕ) (D : Datum K)

def AA (P : ValuationSubring (Cl K) → Prop) : Prop :=
  ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u ∈ D.PL, below u ∉ S → P u

def Den : Prop :=
  (⊤ : ValuationSubring (Cl K)) ∉ D.PL ∧ (∀ g u, u ∈ D.PL → act g u ∈ D.PL) ∧
  ∀ (N : Subgroup (GK K)), IsOpen (N : Set (GK K)) → N.Normal → ∀ (g : GK K)
    (S : Set (ValuationSubring K)), S.Finite →
    ∃ u ∈ D.PL, below u ∉ S ∧ ∃ (ph : GK K) (n : ℕ), DegIs p u n ∧ Fr p ph u n ∧ g⁻¹ * ph ∈ N

def OmAx : Prop :=
  (∀ a : ℕ, ∃ z : D.Om, IsPrimitiveRoot z (l ^ a)) ∧
  Monotone D.Omm ∧ (∀ x : D.Om, ∃ m, x ∈ D.Omm m) ∧
  (∀ m (g : GK K), ∀ x ∈ D.Omm m, g • x ∈ D.Omm m) ∧
  (∀ m, ∃ s : Finset D.Om, Subfield.closure (s : Set D.Om) = D.Omm m) ∧
  (∀ m, ∀ x ∈ D.Omm m, ∃ P : Polynomial D.Om, P ≠ 0 ∧ (∀ i, P.coeff i ∈ D.Omm 0) ∧ P.eval x = 0) ∧
  Monotone D.Km ∧ (∀ m, FiniteDimensional K (D.Km m) ∧ IsGalois K (D.Km m)) ∧
  (∀ m, ∀ g ∈ (D.Km m).fixingSubgroup, ∀ x ∈ D.Omm m, (g : GK K) • x = x) ∧
  (∃ z ∈ D.Km 0, IsPrimitiveRoot z (if l = 2 then 4 else l))

def EvAx : Prop :=
  Monotone D.R ∧ (∀ x : D.Om, ∃ i, x ∈ D.R i) ∧
  (∀ i (g : GK K), ∀ x ∈ D.R i, g • x ∈ D.R i) ∧
  (∀ i, ∃ s : Finset D.Om, Subring.closure (s : Set D.Om) = D.R i) ∧
  ∀ i, AA D fun u =>
    D.ev i u 1 = 1 ∧
    (∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) ∧
    (∀ x ∈ D.R i, D.ev i u x ∈ kSet (K := K) p) ∧
    (∀ j, i ≤ j → ∀ x ∈ D.R i, D.ev j u x = D.ev i u x) ∧
    (∀ (g : GK K), ∀ x ∈ D.R i, D.ev i (act g u) (g • x) = g (D.ev i u x))

def LevelCompositumField (m b : ℕ) : Subfield D.Om := D.Omm m ⊔ rootsField D.Om l b

def GLa (m b : ℕ) : Subgroup (GK K) := (D.Km m ⊔ adjRoots (K := K) l b).fixingSubgroup

def Qb (b : ℕ) : ℕ := Nat.card (rootsField D.Om l b)

def evPoly (i : ℕ) (u : ValuationSubring (Cl K)) (P : Polynomial D.Om) : Polynomial (Cl K) :=
  ∑ n ∈ P.support, Polynomial.monomial n (D.ev i u (P.coeff n))

def EvaluatedRootsInFiniteField (i : ℕ) (u : ValuationSubring (Cl K)) (P : Polynomial D.Om) (n : ℕ) : Set (Cl K) :=
  {x | x ^ (p ^ n) = x ∧ (evPoly D i u P).eval x = 0}

def DiffChar (H N : Subgroup (GK K)) (Th : GK K → ℂ) : Prop :=
  ∃ (n₁ n₂ : ℕ) (r₁ : H →* Matrix.GeneralLinearGroup (Fin n₁) ℂ)
    (r₂ : H →* Matrix.GeneralLinearGroup (Fin n₂) ℂ),
    (∀ x : H, (x : GK K) ∈ N → r₁ x = 1 ∧ r₂ x = 1) ∧
    ∀ x : H, Th x = Matrix.trace (r₁ x : Matrix (Fin n₁) (Fin n₁) ℂ) -
      Matrix.trace (r₂ x : Matrix (Fin n₂) (Fin n₂) ℂ)

def GoodPoly (L : Subfield D.Om) (P : Polynomial D.Om) : Prop :=
  ∃ P' : Polynomial L, P'.Monic ∧ Irreducible P' ∧ P'.Separable ∧ P = P'.map L.subtype

def FirstRootCondition : Prop :=
  ∀ (m b : ℕ) (P : Polynomial D.Om), GoodPoly D (LevelCompositumField l D m b) P →
  ∀ i, (∀ n, P.coeff n ∈ D.R i) →
  ∃ N, OpenNormalIn (GLa l D m b) N ∧ ∃ nu : GK K → ℕ,
    (∀ g ∈ GLa l D m b, ∀ h ∈ GLa l D m b, g⁻¹ * h ∈ N → nu g = nu h) ∧
    AA D fun u => ∀ g ∈ GLa l D m b, ∀ n, Fr p g u n → nu g = (EvaluatedRootsInFiniteField p D i u P n).ncard

def IsFactorialSplittingExponent (d Q e : ℕ) : Prop :=
  1 ≤ e ∧ p ^ padicValNat p d.factorial ∣ e ∧
    e % (d.factorial * (Q - 1) / p ^ padicValNat p d.factorial) =
      1 % (d.factorial * (Q - 1) / p ^ padicValNat p d.factorial)

def Rii : Prop :=
  ∀ (m b : ℕ), 1 ≤ b → ∀ (P B : Polynomial D.Om), GoodPoly D (LevelCompositumField l D m b) P →
  (∃ B' : Polynomial (LevelCompositumField l D m b), B = B'.map (LevelCompositumField l D m b).subtype ∧
    ∀ P' : Polynomial (LevelCompositumField l D m b), P = P'.map (LevelCompositumField l D m b).subtype → IsCoprime P' B') →
  ∀ i, (∀ n, P.coeff n ∈ D.R i ∧ B.coeff n ∈ D.R i) → (∀ x ∈ rootsField D.Om l b, x ∈ D.R i) →
  ∀ om : (rootsField D.Om l b)ˣ →* ℂˣ,
  ∃ N, OpenNormalIn (GLa l D m b) N ∧ ∃ Th : GK K → ℂ, DiffChar (GLa l D m b) N Th ∧
    AA D fun u => ∀ g ∈ GLa l D m b, ∀ n, Fr p g u n →
      ∀ e, IsFactorialSplittingExponent p P.natDegree (Qb l D b) e →
      ∀ z : Cl K → (rootsField D.Om l b)ˣ,
        (∀ x ∈ EvaluatedRootsInFiniteField p D i u P (n * e), D.ev i u ((z x : rootsField D.Om l b) : D.Om) =
          ((evPoly D i u B).eval x) ^ ((p ^ (n * e) - 1) / (Qb l D b - 1))) →
        Th g = ∑ᶠ x ∈ EvaluatedRootsInFiniteField p D i u P (n * e), ((om (z x) : ℂˣ) : ℂ)

def DensityEvaluationRootConditions : Prop := Den p D ∧ OmAx l D ∧ EvAx p D ∧ FirstRootCondition p l D ∧ Rii p l D

def InKummerKernel (m : ℕ) (x : D.Om) (g : GK K) : Prop :=
  ∀ b, 1 ≤ b → ∀ i, x ∈ D.R i → ∃ N, OpenNormalIn (GLa l D m b) N ∧ AA D fun u =>
    ∀ ph ∈ GLa l D m b, g⁻¹ * ph ∈ N → ∀ n, Fr p ph u n →
      (D.ev i u x) ^ ((p ^ n - 1) / (Qb l D b - 1) *
        ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1))) = 1

def HasStableValuationRing : Prop :=
  ∃ RR : ValuationSubring D.Om, (∀ (g : GK K) (x : D.Om), g • x ∈ RR ↔ x ∈ RR) ∧
    ∃ pi : RR →+* Cl K, IsLocalHom pi ∧
      ∀ (g : GK K) (x : RR) (h : g • (x : D.Om) ∈ RR), pi ⟨_, h⟩ = g (pi x)

def DegreeCondition : Prop :=
  ∃ (m : ℕ) (xs : Finset D.Om), (∀ x ∈ xs, x ∈ D.Omm m ∧ x ≠ 0) ∧
    (∀ x ∈ xs, ∃ Xi : ℕ → GK K → Cl K,
      (∀ c, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, Xi c g ^ (l ^ c) = 1) ∧
      (∀ c, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
        ∀ h ∈ barPart (K := K) p (D.Km m).fixingSubgroup, Xi c (g * h) = Xi c g * Xi c h) ∧
      (∀ c, ∃ N : Subgroup (GK K), IsOpen (N : Set (GK K)) ∧
        ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, g ∈ N → Xi c g = 1) ∧
      (∀ c, ∀ s ∈ (D.Km m).fixingSubgroup, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
        Xi c (s * g * s⁻¹) = s (Xi c g)) ∧
      ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, (InKummerKernel p l D m x g ↔ ∀ c, 1 ≤ c → Xi c g = 1)) ∧
    ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, IsProLElement l g →
      (∀ x ∈ xs, InKummerKernel p l D m x g) → ∀ y : D.Om, g • y = y

end HE

def WeakChebotarevFunctionField : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    {v : ValuationSubring E | v ≠ ⊤ ∧ ∃ w : ValuationSubring E₁, w.comap (algebraMap E E₁) = v ∧
      (∀ a, σ a ∈ w ↔ a ∈ w) ∧
      ∀ a ∈ w, w.valuation (σ a - a ^ Nat.card (IsLocalRing.ResidueField v)) < 1}.Infinite

namespace HE

def IsAlgebraicIntegralAt {E : Type} [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (x : E) : Prop :=
  ∃ y ∈ PP, ι y = algebraMap E (AlgebraicClosure E) x

def FrobAt {C : Type} [Field C] (g : GK C) (w : ValuationSubring (Cl C)) : Prop :=
  (∀ a, g a ∈ w ↔ a ∈ w) ∧
    ∀ a ∈ w, w.valuation (g a - a ^ Nat.card (IsLocalRing.ResidueField (below w))) < 1

def InertAt {C : Type} [Field C] (g : GK C) (w : ValuationSubring (Cl C)) : Prop :=
  (∀ a, g a ∈ w ↔ a ∈ w) ∧ ∀ a ∈ w, w.valuation (g a - a) < 1

def Unram {C E : Type} [Field C] [Field E] [TopologicalSpace E]
    (W : GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ i j, Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i j) ∧
    ∀ w : ValuationSubring (Cl C), w ≠ ⊤ → ∀ g, InertAt g w → W g = 1

def tau {C E : Type} [Field C] [Field E] (W : GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (g : GK C) : E :=
  (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) ^ 2 / Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)

def InPrimeSqIntegralClosure (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] (x : E) : Prop :=
  ∃ f : Polynomial ℤ_[l], f.Monic ∧
    (f.map ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom)).eval (x / (l : E) ^ 2) = 0

end HE

def LocalFieldExtensionStatement : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd] [Algebra ka Dd],
    B.IsFunField ka Dd → ∀ W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E, HE.Unram W →
    {s : ValuationSubring Dd | s ≠ ⊤ ∧ ∀ w : ValuationSubring (HE.Cl Dd), HE.below w = s →
        ∀ g, HE.FrobAt g w → HE.IsAlgebraicIntegralAt ι PP (HE.tau W g)}.Infinite →
    ∀ w : ValuationSubring (HE.Cl Dd), w ≠ ⊤ → ∀ g, HE.FrobAt g w → HE.IsAlgebraicIntegralAt ι PP (HE.tau W g)

def UnramifiedRankTwoRepExists : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (C : Type) (_ : Field C)
    (_ : Algebra (RatFunc F) C), FiniteDimensional (RatFunc F) C ∧ IsGalois (RatFunc F) C ∧
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (V : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E), HE.Unram V ∧
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) ∧
    ∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ → ∀ g, HE.FrobAt g w →
      (w.valuation (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) < 1 → HE.IsAlgebraicIntegralAt ι PP (HE.tau V g)) ∧
      (1 < w.valuation (algebraMap (RatFunc F) (HE.Cl C) RatFunc.X) → ¬ HE.IsAlgebraicIntegralAt ι PP (HE.tau V g))

namespace HE

variable {F : Type} [Field F]

def ratFuncVariableInClosure : Cl (RatFunc F) := algebraMap (RatFunc F) (Cl (RatFunc F)) RatFunc.X

def OffFour (c : F) (w : ValuationSubring (Cl (RatFunc F))) : Prop :=
  ¬ w.valuation ratFuncVariableInClosure < 1 ∧ ¬ w.valuation (ratFuncVariableInClosure - 1) < 1 ∧
    ¬ w.valuation (ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c) < 1 ∧ ¬ 1 < w.valuation ratFuncVariableInClosure

def kz (p : ℕ) : IntermediateField (RatFunc F) (Cl (RatFunc F)) :=
  IntermediateField.adjoin (RatFunc F) (kSet (K := RatFunc F) p)

def MaximalSolvablePrimeToPExtension₂ (p : ℕ) (c : F) : IntermediateField (RatFunc F) (Cl (RatFunc F)) :=
  ⨆ E : {E : IntermediateField (kz (F := F) p) (Cl (RatFunc F)) //
      FiniteDimensional (kz (F := F) p) E ∧ IsGalois (kz (F := F) p) E ∧
      Group.IsSolvable (E ≃ₐ[kz (F := F) p] E) ∧ Nat.Coprime (Module.finrank (kz (F := F) p) E) p ∧
      ∀ w : ValuationSubring (Cl (RatFunc F)), w ≠ ⊤ → OffFour c w →
        ∀ g : GK (RatFunc F), (∀ x ∈ kz (F := F) p, g x = x) → InertAt g w → ∀ x ∈ E.1, g x = x},
    E.1.restrictScalars (RatFunc F)

def ConstIso {C D : Type} [Field C] [Field D] (p : ℕ) (j : Cl C → Cl D) : Prop :=
  Set.BijOn j (kSet (K := C) p) (kSet (K := D) p) ∧ j 1 = 1 ∧
    ∀ x ∈ kSet (K := C) p, ∀ y ∈ kSet (K := C) p, j (x + y) = j x + j y ∧ j (x * y) = j x * j y

end HE

def FiniteFieldElementStatement : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' →
  ∀ th : HE.GK K' →* (HE.MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] HE.MaximalSolvablePrimeToPExtension₂ p c), Continuous th →
    (∃ j : HE.Cl (RatFunc F) → HE.Cl K', HE.ConstIso p j ∧
      (∀ a : F, j (algebraMap F _ a) = algebraMap K' _ (algebraMap F K' a)) ∧
      ∀ g (x : HE.MaximalSolvablePrimeToPExtension₂ p c), (x : HE.Cl (RatFunc F)) ∈ HE.kSet (K := RatFunc F) p →
        j (th g x) = g (j x)) →
    (∃ U : Set (HE.MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] HE.MaximalSolvablePrimeToPExtension₂ p c), IsOpen U ∧ 1 ∈ U ∧
      ∀ s ∈ U, (∀ x : HE.MaximalSolvablePrimeToPExtension₂ p c, (x : HE.Cl (RatFunc F)) ∈ HE.kSet (K := RatFunc F) p → s x = x) →
        ∃ g ∈ HE.barPart (K := K') p ⊤, th g = s) →
    (∃ S : Set (ValuationSubring K'), S.Finite ∧ ∀ w : ValuationSubring (HE.Cl K'), w ≠ ⊤ →
      HE.below w ∉ S → ∀ g, HE.InertAt g w → th g = 1) →
  ∃ (j' : HE.Cl (RatFunc F) → HE.Cl K') (N : ℕ) (f : HE.Cl K'), HE.ConstIso p j' ∧ 1 ≤ N ∧
    f ≠ 0 ∧ f ∈ IntermediateField.adjoin K' (HE.kSet (K := K') p) ∧
    ∀ n : ℕ, ¬ p ∣ n → ∀ y : HE.MaximalSolvablePrimeToPExtension₂ p c, (y : HE.Cl (RatFunc F)) ^ n = HE.ratFuncVariableInClosure →
      ∀ w : HE.Cl K', w ^ n = f → ∀ g ∈ HE.barPart (K := K') p ⊤,
        j' ((th g y : HE.Cl (RatFunc F)) / y) ^ N = g w / w

def E0 : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → HE.HasStableValuationRing D ∨ HE.DegreeCondition p l D

end G
end PadicSections
