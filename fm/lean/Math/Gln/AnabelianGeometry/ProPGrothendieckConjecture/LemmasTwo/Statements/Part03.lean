import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
abbrev PadicCoordinateGroup (p h : ℕ) [Fact p.Prime] := Multiplicative (Fin h → ℤ_[p])
def ExponentFilterCondition {h : ℕ} (𝓖 : Filter (ℕ × (Fin h → ℕ))) : Prop := 𝓖.NeBot ∧ ∀ (R : _ → Prop) i N, (∀ t (A : Finset ℕ), N < A.card → ∀ᶠ m in atTop, ∃ s ∈ A, R (m, update t i s)) → ∀ᶠ z in 𝓖, R z
section
variable {p : ℕ} [Fact p.Prime] {g n h : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* Qb p)
def FiniteOrderCharactersOffWalls (𝓖 : Filter (PadicCoordinateGroup p h →* ℂ_[p])) : Prop := 𝓖.NeBot ∧ (∀ᶠ ω in 𝓖, ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _) ∧ ∀ y ≠ 1, ∀ᶠ ω in 𝓖, ω y ≠ 1
def CharacterFamilyCondition (e : Fin h → ℕ) (c : ℕ) (R : (PadicCoordinateGroup p h →* ℂ_[p]) → Prop) : Prop := ∀ (θ : ℕ → ℂ_[p]) 𝓖, (∀ m, IsPrimitiveRoot (θ m) (p ^ (m + 1))) → ExponentFilterCondition 𝓖 → ∀ᶠ z in 𝓖, ∀ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _, (∀ i, ω (ofAdd (Pi.single i 1)) = θ z.1 ^ (e i + p ^ c * z.2 i)) → R ω
def IsUniversalCharacter₃ (χ : PadicCoordinateGroup p h →* MvPowerSeries (Fin h) ℤ_[p]) : Prop := Continuous χ ∧ ∀ i, χ (ofAdd (Pi.single i 1)) = 1 + MvPowerSeries.X i
def ActionSendsTo (e : E) (x y : P) : Prop := X.j y = e * X.j x * e⁻¹
def ActionSetCondition (e : E) (A : Set P) : Prop := ∀ x y, ActionSendsTo X e x y → (x ∈ A ↔ y ∈ A)
variable {O : Subgroup P} (ψ : O →* ℂ_[p])
def VanishingCrossedHoms (A : Set P) : Set (O → ℂ_[p]) := {f | f ∈ ContinuousTwistedCocycles ψ ∧ ∀ y : O, y.1 ∈ A ∪ ⋃₀ CuspGroups₄ X.S → ψ y = 1 → f y = 0}
def IsEigenclass₂ (f : O → ℂ_[p]) (e : E) (μ : ℂ_[p]) : Prop := ∀ x y : O, ActionSendsTo X e x y → ψ x = 1 → f y = μ * f x
structure LocalTripod where
  D : Type
  [d1 : Group D] [d2 : TopologicalSpace D] [d3 : Pf D]
  T : CuspidalExtension.ProPSurfaceGroup p 0 3 D
  i : D →ₜ* P
  inj : Injective i
  lc : IsLocalCurveAction X ι (CuspGroups₄ T) i
  nm : ∀ q, (∀ d, q * i d * q⁻¹ ∈ Set.range i) → q ∈ Set.range i
attribute [instance] LocalTripod.d1 LocalTripod.d2 LocalTripod.d3
variable {X ι} (Y : LocalTripod X ι) (l : O →* PadicCoordinateGroup p h)
def LocalTripod.c (k : Fin 3) : Y.D := Y.T.c k (ofAdd 1)
def TripodElementCondition (e : E) : Prop := ActionSetCondition X e O ∧ ∀ x y : O, ActionSendsTo X e x y → l y = l x
structure Fr (R : Fin 2 → Subgroup P) (a : Fin 2 → Fin h → ℤ) : Prop where
  op : IsOpen (O : Set P) ∧ Continuous l ∧ Set.range Y.i ⊆ O ∧ ∀ (k : Fin 2) (y : O), y = Y.i (Y.c k.castSucc) → l y = ofAdd fun i => (a k i : ℤ_[p])
  pc : ∀ k, R k ≤ O ∧ (∃ S : Finset P, (R k : Set P) = closure (Subgroup.closure (S : Set P))) ∧ (∃ i, |a 0 i| + |a 1 i| = 1 ∧ ∀ y : O, y.1 ∈ R k → (l y).toAdd i = 0) ∧
    ∀ᶠ σ in 𝓝 1, ∃ e, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X e O ∧ ActionSetCondition X e (Set.range Y.i) ∧ ActionSetCondition X e (R k)
  li : LinearIndependent ℤ a
  sp : VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 fun ω => VanishingCrossedHoms X (ω.comp l) (Set.range Y.i ∪ ⋃ k, R k) ⊆ VanishingCrossedHoms X (ω.comp l) O ∧ ¬ VanishingCrossedHoms X (ω.comp l) (⋃ k, R k) ⊆ VanishingCrossedHoms X (ω.comp l) (Set.range Y.i)
  ku : ∃ᶠ σ in 𝓝 1, (∃ e, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X e (Set.range Y.i) ∧ TripodElementCondition (X := X) l e) ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ (∀ m w, w ^ p ^ m = 1 → σ w = w) ∧ ∃ (m : ℕ) (w : Qb p) (c : ℚ), w ^ p ^ m = c ∧ σ w ≠ w
variable (A : Set P) {F : Type} [Field F] [Algebra (Qb p) F] {M : IntermediateField (Qb p) F} (r : Ge M →* Y.D)
def ActsAsFieldMapsNearOne : Prop := ∀ f ∈ VanishingCrossedHoms X ψ A, ∃ S : Finset F, ∀ᶠ e in 𝓝 1, ∀ γ : RingAut F, (∀ z ∈ S, γ z = z) → CurveTowers.ExtendsImageOnConstants ι X.π.toMonoidHom γ e → ∃ μ, IsEigenclass₂ X ψ f e μ ∧ CurveTowers.ActsByRelation r γ fun d d' => ∀ x y : O, x = Y.i d → y = Y.i d' → ψ x = 1 → f y = μ * f x
variable (X ι) in
def LineGermUnique : Prop := ∀ f ∈ VanishingCrossedHoms X ψ A \ VanishingCrossedHoms X ψ O, ∀ f' ∈ VanishingCrossedHoms X ψ ∅, (∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace X.π.toMonoidHom ι → ∀ μ, IsEigenclass₂ X ψ f z.1 μ → IsEigenclass₂ X ψ f' z.1 μ) → f' ∈ VanishingCrossedHoms X ψ A
variable (p) in
def IntegerPairExponentCondition (a : Fin 2 → Fin h → ℤ) (v : ℕ) (e : Fin h → ℕ) : Prop := (∀ k, ¬ (p : ℤ) ∣ ∑ i, a k i * e i) ∧ emultiplicity (p : ℤ) (∑ k, ∑ i, a k i * e i) = v
def IsFreeLoopCase : Prop := ∃ a : P, AbsoluteGenusZero.IsFreeProPOn p ⊤ ![a, Y.i (Y.c 1)] ∧ Y.i (Y.c 0) = a * (Y.i (Y.c 1))⁻¹ * a⁻¹ ∧ ∀ y, y ∈ ⋃₀ CuspGroups₄ X.S ↔ ∃ t, IsConj (Y.i (Y.T.c 2 t)) y
def IsFreeTailCase : Prop := ∃ (a b : P) (u : ℤ_[p]ˣ), AbsoluteGenusZero.IsFreeProPOn p ⊤ ![a, b, Y.i (Y.c 1)] ∧ Y.i (Y.T.c 0 (ofAdd u.1)) = a * b * a⁻¹ * b⁻¹ ∧ (∀ y, y ∈ ⋃₀ CuspGroups₄ X.S ↔ ∃ k ≠ 0, ∃ t, IsConj (Y.i (Y.T.c k t)) y) ∧
  ∀ᶠ σ in 𝓝 1, ∃ e, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X e (Set.range Y.i) ∧ ActionSetCondition X e (closure (Subgroup.closure {a, b} : Set P))
variable (X ι) [Pf P]
def TripodAuxCondition : Prop := ∃ κ : E → P → P, (∀ e q, ActionSendsTo X e q (κ e q)) ∧ SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·.1) Prod.snd (PairsOverPlace X.π.toMonoidHom ι)
def ClassDetectedByUnramifiedCharacter : Prop := ∃ y, ClassPreservedAt X ι y ∧ ∃ t : P →* Multiplicative (ZMod p), IsLocallyConstant t ∧ t y ≠ 1 ∧ ∀ x ∈ ⋃₀ CuspGroups₄ X.S, t x = 1
def NodeSurvivesFilling (m : ℕ) : Prop := ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (T : CuspidalExtension.ProPSurfaceGroup p 1 m D) (r : (⊤ : Subgroup P) →* D) (z : (⊤ : Subgroup P)), Continuous r ∧ Surjective r ∧ FillsCusps₂ r (⋃₀ CuspGroups₄ X.S) (⋃₀ CuspGroups₄ T) ∧
  (∀ᶠ e in 𝓝 1, ∃ σ, T.HasCuspExponent σ (cy p K Ω (X.π e)) ∧ ∀ u : (⊤ : Subgroup P), ∃ v : (⊤ : Subgroup P), ActionSendsTo X e u v ∧ r v = σ (r u)) ∧ ClassPreservedAt X ι z.1 ∧ r z ∉ ⋃₀ CuspGroups₄ T
end
def ForallLocalTripods (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* Qb p), LocalTripod X ι → Prop) : Prop :=
  ForallMarkedExtensions fun p _ g n K Ω P E _ _ _ _ _ _ _ _ X => ∀ ι Y, T p g n K Ω P E X ι Y
def ForallTripodFrames (T : ∀ (p : ℕ) [Fact p.Prime] (g n h : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* Qb p) (O : Subgroup P), LocalTripod X ι →
    (O →* PadicCoordinateGroup p h) → Set P → (Fin 2 → Fin h → ℤ) → Prop) : Prop := ForallLocalTripods fun p _ g n K Ω P E _ _ _ _ _ _ _ X ι Y => ∀ h O l R a, Fr Y l R a → T p g n h K Ω P E X ι O Y l (⋃ k, R k) a
def FirstTripodClaim : Prop := (∀ h, ∃ 𝓖, ExponentFilterCondition (h := h + 1) 𝓖) ∧ ∀ (p : ℕ) [Fact p.Prime] h e c, ∃ 𝓖 : Filter (PadicCoordinateGroup p (h + 1) →* ℂ_[p]), FiniteOrderCharactersOffWalls 𝓖 ∧ ∀ R, CharacterFamilyCondition e c R → ∀ᶠ ω in 𝓖, R ω
def RatioOftenRootOfUnity : Prop := ∀ (p : ℕ) [Fact p.Prime] h χ (u v : MvPowerSeries (Fin h) ℤ_[p]), IsUniversalCharacter₃ χ → (∀ n ≠ 0, ∀ y, u ^ n ≠ χ y * v ^ n) → VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 fun ω => ∀ e : _ →+* ℂ_[p], Continuous e → e.toMonoidHom.comp χ = ω → ∀ n ≠ 0, e u ^ n ≠ e v ^ n
def TwoKummerClasses : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : OpenSubgroup (padicAbsGaloisGroup p)) (I : Subgroup (padicAbsGaloisGroup p)) (t : I →* Multiplicative ℤ_[p]), p ≠ 2 → (∀ σ, σ ∈ I ↔ σ ∈ U ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ ∀ m w, w ^ p ^ m = 1 → σ w = w) → Continuous t →
  ∃ σ ∈ t.ker, ∃ (m : ℕ) (w : Qb p) (c : ℚ), w ^ p ^ m = c ∧ σ.1 w ≠ w
def TwistInjectiveOnLines : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : ℚ_[p] → ℤ_[p]) (α β : ℤ_[p]) (n : ℤ → ℤ → ℤ_[p]), p ≠ 2 → ContinuousAt κ 1 → (∀ x ≠ 0, ∀ y ≠ 0, κ (x * y) = κ x + κ y) → (∃ x ≠ 0, κ x ≠ 0) →
  (∀ a b, n a b = a * κ (a / (a + b)) + b * κ (b / (a + b)) + a * α + b * β) → ∀ᶠ v : ℕ in atTop, ∀ (a b : ℤ) c, ¬ (p : ℤ) ∣ a → emultiplicity (p : ℤ) (a + b) = v → v < c → ∀ᶠ t : ℤ in cofinite, ∀ᶠ c' in atTop, ∀ a' s s' : ℤ,
    n (a + p ^ c' * a') (b + p ^ c * t + p ^ c' * s) = n (a + p ^ c' * a') (b + p ^ c * t + p ^ c' * s') → s = s'
def MotivesForAllParts : Prop := ForallMarkedExtensions fun p _ _ _ _ Ω P E _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ (ι : Ω →+* Qb p) (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ →
  (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, ActionSendsTo X e x y ∧ ψ y = ψ x) → (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
  (∀ (e : Γ) (l : H) (x y : ψ.ker), ActionSendsTo X e x.1 y.1 → (η e l).1 y = l.1 x) → H ≠ ⊥ → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra (Qb p) Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') (ε : _) (B : Set (H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C)),
    (∀ T ∈ Submodule.span ℂ_[p] B, T ≠ 0 → Injective T) ∧ ∀ (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] (f : Γ' →* Γ) (π' : Γ' →* RingAut (Qb p)), Continuous f → (∀ z, IsOpen {γ | π' γ z = z}) →
      (∀ γ y, ι (X.π (f γ) y) = π' γ (ι y)) → AbsoluteGenusZero.IsCurveMotiveRealization C (fun γ => π' γ) (η.comp f) (Subfield.closure (Set.range ψ)) ε B
def IsTripodField {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι} (Y : LocalTripod X ι)
    {F : Type} [Field F] [Algebra (Qb p) F] (u : F) (r : Ge (IntermediateField.adjoin (Qb p) {u}) →* Y.D) : Prop := (∃ C, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} (CuspGroups₄ Y.T) _ C r) ∧
  (∃ ζ : ℕ → Qb p, ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ∀ (k : Fin 2) y (t : Y.D →* Multiplicative (ZMod (p ^ m))), y ^ p ^ m = u - (k : ℕ) → IsLocallyConstant t → (∀ j : Fin 2, t (Y.c j.castSucc) = ofAdd (if j = k then 1 else 0)) →
    ∀ s, s.1 y = ζ m ^ (t (r s)).toAdd.val • y) ∧ (∃ (k : IntermediateField ℚ_[p] (Qb p)) (f : AbsoluteGenusZero.N.GaloisGroupOverLine k u →* E), FiniteDimensional ℚ_[p] k ∧ Continuous f ∧ ∀ γ, CurveTowers.ExtendsImageOnConstants ι X.π.toMonoidHom γ.toRingEquiv (f γ) ∧
      CurveTowers.ActsByRelation r γ.toRingEquiv fun d d' => ActionSendsTo X (f γ) (Y.i d) (Y.i d')) ∧ ∀ (γ : RingAut F) (σ : RingAut (Qb p)), γ u = u → AbsoluteGenusZero.Og γ σ → ∃ κ : AbsoluteGenusZero.CuspidalAut Y.T, AbsoluteGenusZero.ActsByCuspidalAut r γ κ ∧ AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses κ ⊤ ∧ κ.1.2.1 = cyclotomicCharacter _ p σ
def K0 : Prop := ForallLocalTripods fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y => ∃ (F : Type) (_ : Field F) (_ : Algebra (Qb p) F) (_ : IsAlgClosed F) (u : F) (r : _), IsTripodField Y u r
def LocalGroupNonscalarOnTripod : Prop := ForallLocalTripods fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ X ι Y => ∀ χ (l : Y.D →* PadicCoordinateGroup p 2), IsUniversalCharacter₃ χ → Continuous l → (∀ k : Fin 2, l (Y.c k.castSucc) = ofAdd (Pi.single k 1)) → ∀ f ∈ ContinuousTwistedCocycles (χ.comp l), f (Y.c 0) = 0 → f (Y.c 1) = 1 →
  ∃ᶠ z in 𝓝 1, z ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSendsTo X z.1 (Y.i (Y.c 0)) (Y.i (Y.c 0)) ∧ ∃ d, IsConj (Y.c 1) d ∧ ActionSendsTo X z.1 (Y.i (Y.c 1)) (Y.i d) ∧ ∀ n ≠ 0, ∀ y, f d ^ n ≠ χ y
def LinePreservedNearOne : Prop := ForallTripodFrames fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ _ Y l A a => LocalExtensionCondition X → ∀ (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] (u : F) r, IsTripodField Y u r → ∀ᶠ v in atTop, ∀ e c, IntegerPairExponentCondition p a v e → v < c →
  ∃ t : _ → ℕ, ∀ᶠ c' in atTop, ∀ t' : _ → ℕ, CharacterFamilyCondition (fun i => e i + p ^ c * t i + p ^ c' * t' i) c' fun ω => ActsAsFieldMapsNearOne (ω.comp l) Y A r
def SecondTripodClaim : Prop := ForallTripodFrames fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X ι _ _ l A _ => ∀ e c, CharacterFamilyCondition e c fun ω => LineGermUnique X ι (ω.comp l) A
def SeveralTripodsClaim : Prop := ForallMarkedExtensions fun p _ _ _ _ _ P _ _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ ι h (O : Subgroup P) (l : O →* PadicCoordinateGroup p (h + 1)) (I : Type) [Finite I] (Y : I → LocalTripod X ι) (R : I → _) (a : I → _), (∀ i, Fr (Y i) l (R i) (a i)) → (∃ᶠ v in atTop, ∃ e, ∀ i, IntegerPairExponentCondition p (a i) v e) →
  ∃ 𝓖, FiniteOrderCharactersOffWalls 𝓖 ∧ ∀ᶠ ω in 𝓖, ∀ i, ∀ f ∈ VanishingCrossedHoms X (ω.comp l) (⋃ k, R i k), ∀ᶠ e in 𝓝 1, ∃ μ, IsEigenclass₂ X (ω.comp l) f e μ
def SingleTripodScalar : Prop := ForallTripodFrames fun p _ _ _ _ K Ω _ _ _ _ _ _ _ _ _ X _ O Y l A a => LocalExtensionCondition X → (∃ᶠ v in atTop, ∃ e, IntegerPairExponentCondition p a v e) → ∃ 𝓖, FiniteOrderCharactersOffWalls 𝓖 ∧ ∀ e, cy p K Ω (X.π e) = 1 → TripodElementCondition (X := X) l e → ∃ κ : Y.D →ₜ* Y.D, κ (Y.c 0) = Y.c 0 ∧ IsConj (Y.c 1) (κ (Y.c 1)) ∧
  ∀ᶠ ω in 𝓖, ∀ f ∈ VanishingCrossedHoms X (ω.comp l) A, ∃ μ ξ, IsOfFinOrder ξ ∧ IsEigenclass₂ X (ω.comp l) f e (ξ * μ) ∧ ∀ d (x y : O), x = Y.i d → y = Y.i (κ d) → ω (l x) = 1 → f y = μ * f x
def PI : Prop := ForallMarkedExtensions fun p _ _ _ K Ω P _ _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ O : OpenSubgroup P, (∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}, (∀ᶠ e in 𝓝 1, ∀ x y : O, ActionSendsTo X e x y → l y = l x) → l = 0) ∧
  ∀ x : O, (∀ᶠ e in 𝓝 1, ∀ y : O, ActionSendsTo X e x y → ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}, l y = algebraMap ℚ_[p] ℂ_[p] (cy p K Ω (X.π e) : ℤ_[p]) * l x) → ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}, l x = 0
def ThirdTripodClaim : Prop := ForallLocalTripods fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ Y => IsFreeLoopCase Y → ¬ LocalExtensionCondition X
def FourthTripodClaim : Prop := ForallLocalTripods fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ Y => IsFreeTailCase Y → ¬ LocalExtensionCondition X
def C0 : Prop := ForallMarkedExtensions fun _ _ g _ _ _ _ _ _ _ _ _ _ _ _ _ X => g = 1 → ∀ ι, (ClassDetectedByUnramifiedCharacter X ι → NodeSurvivesFilling X ι 1) ∧ (TripodAuxCondition X ι → IsLocalCurveAction X ι (CuspGroups₄ X.S) id ∨ ClassDetectedByUnramifiedCharacter X ι ∨ NodeSurvivesFilling X ι 2)
def C1 : Prop := ForallMarkedExtensions fun _ _ g n _ _ _ _ _ _ _ _ _ _ _ _ X => g = 1 → ∀ ι z, TripodAuxCondition X ι → z ∉ ⋃₀ CuspGroups₄ X.S → ClassPreservedAt X ι z → (n = 1 → ∃ Y : LocalTripod X ι, IsFreeLoopCase Y) ∧ (n = 2 → ClassDetectedByUnramifiedCharacter X ι ∨ ∃ Y : LocalTripod X ι, IsFreeTailCase Y)
def FifthTripodClaim : Prop := ForallSubquotientData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X X' _ => ∀ ι, TripodAuxCondition X ι → TripodAuxCondition X' ι
def SixthTripodClaim : Prop := ForallMarkedExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => ∀ ι, IsLocalCurveAction X ι (CuspGroups₄ X.S) id → IsCurveAtPlace p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom
def OfG : Prop := (K0 → LocalGroupNonscalarOnTripod) ∧ (S.LC → S.TT → S.FewTwistsHaveMap → S.TwoPieceStatement → TwistInjectiveOnLines → MotivesForAllParts → LinePreservedNearOne) ∧ (RatioOftenRootOfUnity → LocalGroupNonscalarOnTripod → SecondTripodClaim) ∧ (FirstTripodClaim → K0 → LinePreservedNearOne → SeveralTripodsClaim ∧ (SecondTripodClaim → SingleTripodScalar)) ∧ (RatioOftenRootOfUnity → TwoKummerClasses → PI → (LocalGroupNonscalarOnTripod → SeveralTripodsClaim → ThirdTripodClaim) ∧ (SingleTripodScalar → FourthTripodClaim)) ∧
  (SubquotientClaim → SecondCurveClaim → LocalDataTransfer → FirstCurveClaim → C0 → C1 → FifthTripodClaim → SixthTripodClaim → ThirdTripodClaim → FourthTripodClaim → CurveTowers.T.GenusOneTheorem → MotivesAndWeightsGiveCurveOfGenus 1)
end ProPGrothendieck.MotivicMarkedExtensions.G
