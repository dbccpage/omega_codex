import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def SOf {ka K : Type} [Field ka] [Field K] [Algebra ka K] (S : Finset (B.HPlace ka K)) :
    Set (ValuationSubring K) :=
  {s | ∃ x ∈ S, x.1 = s}

def InertiaNontrivialOn {ka K E : Type} [Field ka] [Field K] [Algebra ka K] [Field E] (S : Finset (B.HPlace ka K))
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ x ∈ S, ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w = x.1 ∧
    ∃ i, HE.InertAt i w ∧ W i ≠ 1

def levelHeckeCoefficient {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R] (sq : R)
    (yx laS : B.HPlace ka K → R) (S : Finset (B.HPlace ka K)) (E : B.HDiv ka K) : R :=
  if 0 ≤ E then
    ∏ x ∈ E.support, (if x ∈ S then laS x ^ (E x).toNat else
      hR (sq ^ x.deg * yx x) ((Nat.card ka ^ x.deg : ℕ) : R) (E x).toNat)
  else 0

def NondegenerateLevelContext (l : ℕ) [Fact l.Prime] (p : ℕ) {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) {E : Type} [Field E] [Algebra ℚ_[l] E] [TopologicalSpace E]
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  IsLevelRepresentation l 3 (SOf S) W ∧ (∀ g, Matrix.det (W g : Matrix (Fin 2) (Fin 2) E) = 1) ∧ InertiaNontrivialOn S W ∧
    ¬ TauEqFourOnGeometricPart p W

def IsUnipotentTypeAt {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {E : Type} [Field E] [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (x : B.HPlace ka K) (mu : EllAdicAlgClosure l) : Prop :=
  mu ^ 2 * (Nat.card ka : EllAdicAlgClosure l) ^ x.deg = 1 ∧
    ∀ (w : ValuationSubring (HE.Cl K)) (i gg : HE.GK K) (m : ℕ), HE.below w = x.1 →
      HE.InertAt i w → HE.FrobAt gg w → y0 j W 1 (i * gg ^ m) = mu ^ m + mu⁻¹ ^ m

def LevelHeckeCoefficientRelation : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (R : Type) [CommRing R]
    (S : Finset (B.HPlace ka K)) (sq : R) (yx laS : B.HPlace ka K → R),
    (∀ x ∈ S, laS x ^ 2 = 1) → LaL S (levelHeckeCoefficient sq yx laS S)

def GaloisLevelConclusion : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Finset (B.HPlace ka K))
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), NondegenerateLevelContext l p S W →
  ∀ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0 om →
  ∀ ψ : AddChar ka (EllAdicAlgClosure l), ψ ≠ 1 →
  ∀ pi : B.HPlace ka K → Kˣ, (∀ V, B.IsUnif V (pi V : K)) →
  ∀ x0 : B.HPlace ka K, x0 ∉ S → x0.deg = 1 →
    ∃ la : B.HDiv ka K → EllAdicAlgClosure l, LaL S la ∧ FunctionalEquationWithLevel g K0 om ψ pi x0 S la ∧
      ∀ x : B.HPlace ka K, x ∉ S → ∀ (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 →
        ∀ gg : HE.GK K, HE.FrobAt gg w →
          la (Finsupp.single x 1) ^ 2 = j (HE.tau W gg) * ((Nat.card ka ^ x.deg : ℕ) : EllAdicAlgClosure l)

def UnipotentInertiaLevel : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Finset (B.HPlace ka K))
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E),
    NondegenerateLevelContext l p S W → ∃ mu : B.HPlace ka K → EllAdicAlgClosure l, ∀ x ∈ S, IsUnipotentTypeAt j W x (mu x)

def FrobeniusSquareEqTauWithLevel : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Finset (B.HPlace ka K))
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), NondegenerateLevelContext l p S W →
  ∀ (x : B.HPlace ka K), x ∉ S → ∀ (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 →
    ∀ gg : HE.GK K, HE.FrobAt gg w → y0 j W 1 (frX x) ^ 2 = j (HE.tau W gg)

def BFinStepL : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (S : Finset (B.HPlace ka K))
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), NondegenerateLevelContext l p S W →
  ∀ (sq : EllAdicAlgClosure l), sq ^ 2 = (Nat.card ka : EllAdicAlgClosure l) → ∀ mu : B.HPlace ka K → EllAdicAlgClosure l,
    (∀ x ∈ S, IsUnipotentTypeAt j W x (mu x)) → ∀ x0 : B.HPlace ka K, x0 ∉ S → x0.deg = 1 →
    FunctionalEquationWithLevel g K0 om ψ pi x0 S
      (levelHeckeCoefficient sq (fun x => y0 j W 1 (frX x)) (fun x => sq ^ x.deg * mu x) S)

theorem levelHeckeCoefficient_single_off {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (sq : R) (yx laS : B.HPlace ka K → R) (S : Finset (B.HPlace ka K)) (x : B.HPlace ka K)
    (hx : x ∉ S) : levelHeckeCoefficient sq yx laS S (Finsupp.single x 1) = sq ^ x.deg * yx x := by
  have h0 : (0 : B.HDiv ka K) ≤ Finsupp.single x 1 := fun v => by
    by_cases h : v = x
    · subst h; simp
    · simp [Ne.symm h]
  rw [levelHeckeCoefficient, if_pos h0, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.prod_singleton]
  simp [hx, hR]

theorem galoisLevelConclusion_of_level_statements (hLa : LevelHeckeCoefficientRelation) (hUn : UnipotentInertiaLevel) (hTau : FrobeniusSquareEqTauWithLevel) (hFin : BFinStepL) : GaloisLevelConclusion := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF S E _ _ _ _ _ j W hctx g K0 om hWD ψ hψ pi hpi
    x0 hx0S hx0
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : EllAdicAlgClosure l) (by norm_num : 0 < 2)
  obtain ⟨mu, hmu⟩ := hUn l p hp hlp ka K hF S E j W hctx
  refine ⟨levelHeckeCoefficient sq (fun x => y0 j W 1 (frX x)) (fun x => sq ^ x.deg * mu x) S,
    hLa ka K (EllAdicAlgClosure l) S sq _ _ ?_,
    hFin l p hp hlp ka K g K0 om ψ pi ⟨hF, hWD, hψ, hpi⟩ S E j W hctx sq hsq mu hmu x0 hx0S hx0,
    fun x hxS w hw gg hg => ?_⟩
  · intro x hx
    have h1 := (hmu x hx).1
    rw [mul_pow, ← pow_mul, mul_comm x.deg 2, pow_mul, hsq]
    linear_combination h1
  · rw [levelHeckeCoefficient_single_off _ _ _ _ _ hxS, mul_pow, ← pow_mul, mul_comm x.deg 2, pow_mul, hsq,
      hTau l p hp hlp ka K hF S E j W hctx x hxS w hw gg hg]
    push_cast
    ring

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
