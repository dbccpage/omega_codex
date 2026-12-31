module
public import Gln.AbcConjecture.NumberFields.Syzygy.AlgebraicFunctionRings
public import Gln.AbcConjecture.NumberFields.ThetaHeights.GradedThetaFamily.Family
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Presentation
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.EffectiveSection

@[expose] public section

noncomputable section
namespace AbcNumberFields.ThetaHeights.ThetaConeExplicit
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Syzygy AbcNumberFields.Projective Fintype
open scoped Nat

variable {g M : ℕ}

def Related (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def FormRelated (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  Related s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | Siegel d.2} fun (o : Option (Option (SiegelIndex g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * thetaConstant M d.2 (f i)

def RelationsAt (g M s : ℕ) : Prop := (∀ a : Characteristic g M, FormRelated s M 1 fun τ => thetaConstant M τ a) ∧
  (∀ f : Frame g M, FormRelated s M (frameDegree g) fun τ => frameJacobian M τ f) ∧
  (∀ E : Fin g → Characteristic g M, FormRelated s M (g + 2) fun τ => gradientDeterminant M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → Characteristic g M),
    Related s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel d.2.1}
      (Sum.elim (fun i d => d.1.1 * thetaConstant M d.2.1 (f i)) fun j d => d.1.2 * thetaFunction M d.2.1 d.2.2 (c j))

def RelationsWith (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → RelationsAt g M (G (g + M))

def IsPair (P : ThetaPresentation g M) (σ₀ : Characteristic g 2 → Characteristic g M)
    (n₂ : (Characteristic g 2 → Characteristic g M) → ℤ) : Prop :=
  IsParityTransversal σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityTransversal σ) ∧ (transversalElement M σ₀).1 ≠ 0 ∧
    chiCombinationForm M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ₀).1 →
      (x₂ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def GoodLevel (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ ModularFinite g M ∧ ModularTranscendence g M ∧
  ModularGraded g M ∧ ModularRational g M ∧ TransversalRadical g M ∧
    ∀ P : ThetaPresentation g M, ∃ σ₀ n₂, IsPair P σ₀ n₂

def LevelsWith (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → GoodLevel g M

def SizedIn {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (Based.mk K τ y h).Fam s w

def letters (T : ThetaCone g M) : (T.cone.θ ⊕ T.cone.η) ⊕ Characteristic g M → TotalField g :=
  Sum.elim (fun l => baseFieldMap g (T.ρ (X l))) (familyCoordinate M)

def functions (g M : ℕ) :
    Option (Characteristic g M ⊕ Frame g M ⊕ (Fin g → Characteristic g M)) ⊕ Characteristic g M → TotalField g :=
  Sum.elim (fun o => baseElement g (o.elim (algebraMap ℂ _ (levelRoot M))
    (Sum.elim (thetaNull M) (Sum.elim (frameForm M) (gradientForm M))))) (familyCoordinate M)

structure PresentationSized (P : ThetaPresentation g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : SizedIn s (Sum.elim (fun l => baseFieldMap g (P.allGen l)) (functions g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧ BoundedPoly s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.Index ℤ) ∈ P.ideal
  forms : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (BaseRing g) (BaseField g) (frameForm M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (BaseRing g) (BaseField g) (gradientForm M E)

structure ConeSized (T : ThetaCone g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : SizedIn s (letters T)
  weight : ∀ y, T.cone.wt y ≤ s
  numbers : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  forms : (∀ f, Bounded s (T.cone.W f)) ∧ (∀ E, Bounded s (T.D E)) ∧ (∀ k, Bounded s (T.ch k)) ∧ Bounded s T.root
  charts : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ Bounded s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.weight d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ BoundedPoly s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ Bounded s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def SizeLinearRingBounds : Prop := Sizes G ∧ Linear G ∧ Rings G

def Functions : Prop := ∀ g M s, GoodLevel g M → g + M ≤ s → RelationsAt g M s → SizedIn (G s) (functions g M)

def FieldGenerated : Prop := ∀ g M, GoodLevel g M → ∀ x ∈ modularField g M,
  baseFieldMap g x ∈ Subfield.closure (Set.range fun o => functions g M (.inl o))

def Presentation : Prop := ∀ g M s, GoodLevel g M → g + M ≤ s → SizedIn s (functions g M) →
  ∃ P : ThetaPresentation g M, PresentationSized P (G s)

def Pair : Prop := ∀ g M s (P : ThetaPresentation g M), GoodLevel g M → PresentationSized P s →
  ∃ σ₀ n₂, IsPair P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def ConeExists : Prop := ∀ g M s (P : ThetaPresentation g M), GoodLevel g M → PresentationSized P s →
  ∃ T : ThetaCone g M, ConeSized T (G s)

def VanishFrom : Prop := ∀ (E : Based) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.Fam s w → E.Fam s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := ringAway N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (ringAway N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (ringAway N w) B'] (q m : ℕ), G s ≤ m →
    Cech.Vanish (Cech.quotientVariable 𝔞 (ν →₀ B')) (Cech.quotientDegree 𝔞 (ν →₀ B')) q m

def Family : Prop := ∀ g M s (T : ThetaCone g M), GoodLevel g M → ConeSized T s →
  ∃ (N : ℕ) (F : GradedFamily T.cone.coordRing (TotalField g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.bad ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.formDegree ≤ G s ∧ card F.Coordinate ≤ s ∧ (∀ a, ∃ c, F.coord a = familyCoordinate M c) ∧
    Nonempty (T.IsFamily N F)

def Sections : Prop := ∀ g M s (T : ThetaCone g M), GoodLevel g M → ConeSized T s →
  ∃ b ≤ G s, T.cone.SectionsWith g (g * frameDegree g - 2) b fun _ => G s

def Shrink : Prop := ∀ g M s (T : ThetaCone g M) (e b p₀ : ℕ), ConeSized T s → s ≤ p₀ →
  T.cone.SectionsWith g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.IsTheta g M ∧ 𝒞.SizeAtMost (2 ^ (s + frameDegree g)) ∧ 𝒞.SectionsWith g e b fun _ => p₀

def SectionBelow (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.IsTheta g M ∧ 𝒞.SizeAtMost (G (g + M)) ∧
    𝒞.SectionsWith g (g * frameDegree g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def FunctionsOf : Prop := ∀ G G', Lift G G' → Functions G'
def PresentationOf : Prop := FieldGenerated → ∀ G G', Lift G G' → SizeLinearRingBounds G → Presentation G'
def PairOf : Prop := ∀ G G', Lift G G' → SizeLinearRingBounds G → Pair G'
def ConeExistsOf : Prop := ∀ G G', Lift G G' → SizeLinearRingBounds G → Pair G → ConeExists G'
def VanishFromOf : Prop := ∀ G G', Jump 1 G G' → SizeLinearRingBounds G → VanishFrom G'
def FamilyOf : Prop := ∀ G G', Lift G G' → SizeLinearRingBounds G → VanishFrom G → Family G'
def SectionsOf : Prop := ∀ G G', Lift G G' → SizeLinearRingBounds G → Family G → Sections G'
def SectionBelowOf : Prop := Shrink → ∀ M₁ M₂ G G', Lift G G' → LevelsWith M₁ → RelationsWith M₂ G → Functions G →
  Presentation G → ConeExists G → Sections G → SectionBelow G' fun g => M₁ g * M₂ g

def sectionConst (R : ℕ → ℕ) : ℕ → ℕ := jump^[3] fun b => iteratedJumpBound b + ∑ j ∈ Finset.range (b + 1), R j

def ThetaSectionExplicit : Prop := ∀ M₁ M₂ R, LevelsWith M₁ → RelationsWith M₂ R →
  ThetaSectionWith (fun g => M₁ g * M₂ g) (fun g M => sectionConst R (g + M)) (fun g M => sectionConst R (g + M))
    (fun g M _ => 2 * sectionConst R (g + M)) ∧ (Computable R → Computable (sectionConst R))

end AbcNumberFields.ThetaHeights.ThetaConeExplicit
