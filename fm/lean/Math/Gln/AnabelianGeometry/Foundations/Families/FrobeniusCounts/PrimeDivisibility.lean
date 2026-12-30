import Gln.AnabelianGeometry.Foundations.Families.FrobeniusCounts.FiniteData
import Gln.AnabelianGeometry.Foundations.Statements.CurveTowers.GaloisCovers
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurvesWithoutInertia
noncomputable section
open Classical
namespace PadicSections.G.FrobeniusCount
section
open PadicSections.B
section Cv
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def pc (y : HPlace k F) : Pic k F := QuotientAddGroup.mk (Finsupp.single y 1)
def Cor (u : Pic k F →+ Pic k F) : Prop :=
  ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)), (∀ i, IsFunField k (E i)) ∧
    ∃ (a b : ∀ i, F →ₐ[k] E i) (c : Fin r → ℤ), ∀ (D : HDiv k F) (D' : ∀ i, HDiv k (E i)) (D'' : Fin r → HDiv k F),
      (∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (a i) D (D' i) ∧ ZarhinThetaJacobians.IsDivisorPushforward (b i) (D' i) (D'' i)) →
        u (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ i, c i • D'' i)
def IsFrobeniusOfExponent (q : ℕ) (s : ConstantPreservingAut₃ k F) : Prop := (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) ∧
  ∀ x : F, ∃ m, 0 < m ∧ (⇑s.σ)^[m] x = x
structure PicardQuotientWithFrobenius (s : ConstantPreservingAut₃ k F) where
  B : Type
  [ag : AddCommGroup B]
  π : Pic k F →+ B
  S : AddMonoid.End B
  u : Pic k F →+ Pic k F
  y₀ : HPlace k F
  on : Function.Surjective π
  cor : Cor u
  fx : HPlace.push s y₀ = y₀
  ker : π.ker = (((DegreeZeroDivisors k F).map (QuotientAddGroup.mk' (Prin k F))).map u) ⊔ AddSubgroup.zmultiples (pc y₀)
  eqv : ∀ x, π (Pic.push s x) = S (π x)
attribute [instance] PicardQuotientWithFrobenius.ag
def PicardQuotientWithFrobenius.om {s : ConstantPreservingAut₃ k F} (T : PicardQuotientWithFrobenius s) : FrobeniusPointsOverGroup := ⟨HPlace k F, HPlace.push s, T.B, T.S, fun y => T.π (pc y)⟩
def PicardQuotientWithFrobenius.IsScaledIdempotentOnDegreeZero {s : ConstantPreservingAut₃ k F} (T : PicardQuotientWithFrobenius s) (M : ℕ) : Prop := 0 < M ∧ ∀ x ∈ (DegreeZeroDivisors k F).map (QuotientAddGroup.mk' (Prin k F)),
  T.u (T.u x) = M • T.u x ∧ T.u (Pic.push s x) = Pic.push s (T.u x)
end Cv
def PicardQuotientTheorem : Prop := ∀ (p d : ℕ) [Fact p.Prime] (k F : Type) [Field k] [CharP k p] [IsAlgClosed k] [Field F] [Algebra k F]
  (s : ConstantPreservingAut₃ k F) (T : PicardQuotientWithFrobenius s) (g D : ℕ) (K : HDiv k F) (W : Type) (col : ∀ m, W → AddChar (T.om.FrobeniusFixedSubgroup m) ℂ),
  0 < d → (∀ c : k, ∃ m, 0 < m ∧ c ^ p ^ m = c) → IsFunField k F → IsGenus k F g → 2 ≤ g → IsFrobeniusOfExponent (p ^ d) s →
  K.deg = 2 * g - 2 → Module.finrank k (LSp K) = g → (∃ M, T.IsScaledIdempotentOnDegreeZero M) → T.om.H → T.om.Col col →
  ∃ θ, SchwingerDysonEquations (T.om.lv (p ^ d) (T.π (QuotientAddGroup.mk K)) col) (2 * g - 2) D θ
end
section
open PadicSections.G.MvA3 PadicSections.G.Mv
section
variable (p : ℕ) (k : Type) {F F' : Type} (X X' : Type) [Field k] [Field F] [Field F'] [Field X] [Field X']
  [Algebra F X] [Algebra F' X'] [Algebra k X] [Algebra k X'] (F₀ : Subfield F) (F₀' : Subfield F')
def Eqv (φ : PiX X F₀ →* PiX X' F₀') (ψ : X' →+* X) : Prop :=
  ∀ (g : PiX X F₀) (y : X'), (g : RingAut X) (ψ y) = ψ ((φ g : RingAut X') y)
def OpenHomFromRingHom : Prop := ∀ φ : PiX X F₀ →* PiX X' F₀',
    (∀ (g : PiX X F₀) (c c' : k), (g : RingAut X) (algebraMap k X c) = algebraMap k X c' →
      (φ g : RingAut X') (algebraMap k X' c) = algebraMap k X' c') →
    (∀ y : X', ∃ J : Finset X, ∀ g : PiX X F₀, (∀ x ∈ J, (g : RingAut X) x = x) → (φ g : RingAut X') y = y) →
    (∃ J : Finset X', ∀ σ : PiX X' F₀', (∀ x : F', (σ : RingAut X') (algebraMap F' X' x) = algebraMap F' X' x) →
      (∀ y ∈ J, (σ : RingAut X') y = y) →
      ∃ g : PiX X F₀, (∀ x : F, (g : RingAut X) (algebraMap F X x) = algebraMap F X x) ∧ φ g = σ) →
  ∃ ψ : X' →+* X, Eqv X X' F₀ F₀' φ ψ ∧ ∀ ψ', Eqv X X' F₀ F₀' φ ψ' → ∃ e : ℕ, ∀ y, ψ' y = ψ y ^ p ^ e
end
def HomStatementForAmplePrimes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' X X' : Type) [Field F] [Field F'] [Field X] [Field X']
    [Algebra k F] [Algebra k F'] [Algebra F X] [Algebra F' X'] [Algebra k X] [Algebra k X']
    [IsScalarTower k F X] [IsScalarTower k F' X'] (F₀ : Subfield F) (F₀' : Subfield F') (Sg : Set ℕ),
    B.IsFunField k F → B.IsFunField k F' → ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
    (∀ l ∈ Sg, l.Prime ∧ l ≠ p) → IsAmplePrimeSet p Sg → IsGalois F X → LfX K k X F₀ → (∀ l ∈ Sg, Tow k F' X' l ∅) →
    (∃ E : IntermediateField F' X', FiniteDimensional F' E ∧ ∃ g : ℕ, B.IsGenus k E g ∧ 2 ≤ g) →
    OpenHomFromRingHom p k X X' F₀ F₀'
def HyperbolicCurveGroupsAnabelian : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' A A' : Type) [Field F] [Field F'] [Field A] [Field A']
    [Algebra k F] [Algebra k F'] [Algebra F A] [Algebra F' A'] (F₀ : Subfield F) (F₀' : Subfield F')
    (Sg Sg' : Set ℕ) (τ τ' : ℕ) (S : Set (B.HPlace k F)) (S' : Set (B.HPlace k F')),
    PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l → ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' → KpS K F₀ S →
    τ' ≠ 0 → IsAmplePrimeSet p {r ∈ Sg' | r.Prime} → (∃ S'' ⊆ S', PadicSections.G.twHypS S'') →
  ∀ [Algebra k (twG k F A Sg τ S)] [IsScalarTower k F (twG k F A Sg τ S)]
    [Algebra k (twG k F' A' Sg' τ' S')] [IsScalarTower k F' (twG k F' A' Sg' τ' S')],
    OpenHomFromRingHom p k (twG k F A Sg τ S) (twG k F' A' Sg' τ' S') F₀ F₀'
end
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open PadicSections.B PadicSections.G.Mv Filter
structure T3 (k : Type) [Field k] where
  T : Type
  T' : Type
  [fT : Field T]
  [fT' : Field T']
  [iT : Algebra k T]
  [iT' : Algebra k T']
  G : Type
  [gP : Group G]
  d : G →* Multiplicative ℤ
  ρ : G →* RingAut T
  ρ' : G →* RingAut T'
attribute [instance] T3.fT T3.fT' T3.iT T3.iT' T3.gP
section
variable {k X G : Type} [Field k] [Field X] [Algebra k X] [Group G] (d : G →* Multiplicative ℤ) (ρ : G →* RingAut X)
def IsGeometricLevel₂ (N : Subgroup G) : Prop := ∃ J : Finset X, N = d.ker ⊓ ⨅ x ∈ J, (MulAction.stabilizer (RingAut X) x).comap ρ
variable (k) in
def IsUnramifiedTowerWithDegrees (q : ℕ) (Sg : Set ℕ) : Prop :=
  (∀ g (n : ℕ) (c : k), d g = Multiplicative.ofAdd (n : ℤ) → ρ g (algebraMap k X c) = algebraMap k X c ^ q ^ n) ∧
  (∀ g x, ∃ m, 0 < m ∧ ρ (g ^ m) x = x) ∧ ∀ N, IsGeometricLevel₂ d ρ N → IsFunField k (fx k ρ N) ∧ N.relIndex d.ker ≠ 0 ∧
    (∀ r, r.Prime → r ∣ N.normalCore.relIndex d.ker → r ∈ Sg) ∧ IsGeometricLevel₂ d ρ N.normalCore ∧
    ∀ g ∈ d.ker ⊓ Subgroup.normalizer (N : Set G), ∀ s V, IsRestrictedAction ρ g (fx k ρ N) s → HPlace.push s V = V → g ∈ N
variable (k) in
def IsClosedUnderUnramifiedKummer (Sg : Set ℕ) : Prop := ∀ l ∈ Sg, ∀ N, IsGeometricLevel₂ d ρ N → ∀ (f : fx k ρ N) (D : HDiv k (fx k ρ N)), f ≠ 0 →
  IsDivOf k (fx k ρ N) f (l • D) → ∃ y : X, y ^ l = (f : X)
end
def TorsionPrimeTo (A : Type) [AddCommGroup A] (Sg : Set ℕ) : AddSubgroup A :=
  AddSubgroup.closure {x | ∃ a : ℕ, 0 < a ∧ (∀ r ∈ Sg, ¬ r ∣ a) ∧ a • x = 0}
def Kb (p : ℕ) (k : Type) [Field k] : Prop := p.Prime ∧ CharP k p ∧ IsAlgClosed k ∧ ∀ c : k, ∃ m, 0 < m ∧ c ^ p ^ m = c
namespace T3
variable {k : Type} [Field k] (A : T3 k)
abbrev X (N : Subgroup A.G) := fx k A.ρ N
abbrev Y (N : Subgroup A.G) := fx k A.ρ' N
def IsBasicTowerPair (p a : ℕ) (Sg : Set ℕ) (g g' : ℕ) : Prop := Kb p k ∧ 0 < a ∧ (∀ l ∈ Sg, l.Prime ∧ l ≠ p ∧ l ≠ 2) ∧ Sg.Nonempty ∧
  Function.Surjective A.d ∧ IsUnramifiedTowerWithDegrees k A.d A.ρ (p ^ a) Sg ∧ IsUnramifiedTowerWithDegrees k A.d A.ρ' (p ^ a) Sg ∧ IsClosedUnderUnramifiedKummer k A.d A.ρ' Sg ∧
  (∀ N, IsGeometricLevel₂ A.d A.ρ N ↔ IsGeometricLevel₂ A.d A.ρ' N) ∧ IsGenus k (A.X A.d.ker) g ∧ IsGenus k (A.Y A.d.ker) g' ∧ 2 ≤ g'
def IsAmpleTowerPair (p a : ℕ) (Sg : Set ℕ) (g g' : ℕ) : Prop := A.IsBasicTowerPair p a Sg g g' ∧ IsAmplePrimeSet p Sg
def Sol (P : Subgroup A.G) : Prop := ∃ ψ : A.T' →+* A.T, ∀ g ∈ P, ∀ y, A.ρ g (ψ y) = ψ (A.ρ' g y)
def IsOpenLevelSubgroup₂ (P : Subgroup A.G) : Prop := IsGeometricLevel₂ A.d A.ρ' (P ⊓ A.d.ker) ∧ ¬ P ≤ A.d.ker
abbrev PicardMapModTorsion (Sg : Set ℕ) := ∀ N, Pic k (A.X N) →+ Pic k (A.Y N) ⧸ TorsionPrimeTo (Pic k (A.Y N)) Sg
def nmP {F : Type} [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (i : ℕ) (V : HPlace k F) : Pic k F := ∑ b ∈ Finset.range i, pc ((HPlace.push s)^[b] V)
def Fr {X : Type} [Field X] [Algebra k X] (ρ : A.G →* RingAut X) (N N₁ : Subgroup A.G) (g : A.G) (i : ℕ) (ν : A.G) (V : HPlace k (fx k ρ N)) : Prop :=
  ∃ (h : fx k ρ N ≤ fx k ρ N₁) (W : HPlace k (fx k ρ N₁)) (s t : ConstantPreservingAut₃ k (fx k ρ N₁)), IsRestrictedAction ρ (g ^ i) _ s ∧ IsRestrictedAction ρ ν _ t ∧
    HPlace.push s W = HPlace.push t W ∧ W.1.comap (IntermediateField.inclusion h).toRingHom = V.1
def IsAbelianLevelPair (N N₁ : Subgroup A.G) (g : A.G) : Prop := IsGeometricLevel₂ A.d A.ρ' N ∧ IsGeometricLevel₂ A.d A.ρ' N₁ ∧ N₁ ≤ N ∧ 0 < (A.d g).toAdd ∧
  ∀ a ∈ N, g * a * g⁻¹ * a⁻¹ ∈ N₁ ∧ ∀ b ∈ N, a * b * a⁻¹ * b⁻¹ ∈ N₁
abbrev FixedPicardClasses {F : Type} [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) := AddMonoidHom.eqLocus (Pic.push s) (AddMonoidHom.id _)
def IsAssociatedClassCharacter {Sg : Set ℕ} (u : A.PicardMapModTorsion Sg) (N N₁ : Subgroup A.G) (g : A.G) (s : ConstantPreservingAut₃ k (A.X N)) (s' : ConstantPreservingAut₃ k (A.Y N)) (χ : N →* ℂ)
    (ψ : AddChar (FixedPicardClasses s') ℂ) : Prop := (∀ a : N, a.1 ∈ N₁ → χ a = 1) ∧ (∀ y, y.1 ∈ TorsionPrimeTo _ Sg → ψ y = 1) ∧ ∀ i (ν : N) (y : FixedPicardClasses s'), 0 < i →
  (∀ V, A.Fr A.ρ' N N₁ g i ν V → y.1 = nmP s' i V → ψ y = χ ν) ∧ ∀ V, A.Fr A.ρ N N₁ g i ν V → u N (nmP s i V) = y.1 → ψ y = χ ν
structure IsCompatiblePicardMap (Sg : Set ℕ) (u : A.PicardMapModTorsion Sg) : Prop where
  dg : ∀ N, IsGeometricLevel₂ A.d A.ρ' N → ∀ D D', u N (QuotientAddGroup.mk D) = QuotientAddGroup.mk (QuotientAddGroup.mk D') → D.deg = D'.deg
  eq : ∀ N, IsGeometricLevel₂ A.d A.ρ' N → ∀ g s s' x (y : Pic k (A.Y N)), IsRestrictedAction A.ρ g _ s → IsRestrictedAction A.ρ' g _ s' → u N x = y →
    u N (Pic.push s x) = (Pic.push s' y : Pic k (A.Y N))
  ph : ∀ N N₁, IsGeometricLevel₂ A.d A.ρ' N → IsGeometricLevel₂ A.d A.ρ' N₁ → ∀ (h : A.X N ≤ A.X N₁) (h' : A.Y N ≤ A.Y N₁) x (y : Pic k (A.Y N₁)), u N₁ x = y →
    u N (ph (IntermediateField.inclusion h) x) = (ph (IntermediateField.inclusion h') y : Pic k (A.Y N))
  tor : ∀ N, IsGeometricLevel₂ A.d A.ρ' N → ∀ l ∈ Sg, ∀ (c : ℕ) (y : Pic k (A.Y N)), l ^ c • y = 0 → ∃ x, l ^ c • x = 0 ∧ u N x = y
  ar : ∀ (N N₁ : Subgroup A.G) g s s' (χ : N →* ℂ), A.IsAbelianLevelPair N N₁ g → IsRestrictedAction A.ρ g _ s → IsRestrictedAction A.ρ' g _ s' → (∀ a : N, a.1 ∈ N₁ → χ a = 1) → ∃! ψ, A.IsAssociatedClassCharacter u N N₁ g s s' χ ψ
  ex : ∀ (N : Subgroup A.G) g s s' (ψ₀ : AddChar (FixedPicardClasses s') ℂ), A.IsAbelianLevelPair N N g → IsRestrictedAction A.ρ g _ s → IsRestrictedAction A.ρ' g _ s' → (∀ y, y.1 ∈ TorsionPrimeTo _ Sg → ψ₀ y = 1) →
    ∃ (N₁ : _) (χ : N →* ℂ) (ψ : _), A.IsAbelianLevelPair N N₁ g ∧ A.IsAssociatedClassCharacter u N N₁ g s s' χ ψ ∧ (∀ a : N, χ a = 1 → a.1 ∈ N₁) ∧ ∀ y, IsOfFinAddOrder y → ψ y = ψ₀ y
end T3
def D1 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g', A.IsBasicTowerPair p a Sg g g' → ∃ u, A.IsCompatiblePicardMap Sg u
def AdmissibleTripleSolvable : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g', A.IsAmpleTowerPair p a Sg g g' → A.Sol ⊤
def D7 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g' P, A.IsBasicTowerPair p a Sg g g' → A.IsOpenLevelSubgroup₂ P → A.Sol P → A.Sol ⊤
def D6 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g, A.IsAmpleTowerPair p a Sg g g → A.Sol ⊤
def D0 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg (g g' : ℕ), A.IsAmpleTowerPair p a Sg g g' → g = g' ∨
  ∃ (B : T3 k) (b h h' : ℕ) (j : B.G →* A.G) (ι : B.T →ₐ[k] A.T) (ι' : B.T' ≃ₐ[k] A.T'), B.IsAmpleTowerPair p b Sg h h' ∧ A.IsOpenLevelSubgroup₂ j.range ∧
    (∀ γ x, ι (B.ρ γ x) = A.ρ (j γ) (ι x)) ∧ (∀ γ x, ι' (B.ρ' γ x) = A.ρ' (j γ) (ι' x)) ∧ h' ≤ h ∧ 2 * (h - 1) * (g' - 1) ≤ (g - 1) * (h' - 1)
section C
variable (k F : Type) [Field k] [Field F] [Algebra k F]
def P0 : AddSubgroup (Pic k F) := (DegreeZeroDivisors k F).map (QuotientAddGroup.mk' (Prin k F))
variable {k F}
def DegreeMinusPullPush (C : IntermediateField k F) : Pic k F →+ Pic k F := Module.finrank C F • AddMonoidHom.id _ - (pu C.val).comp (ph C.val)
def IsSeparableSubfunctionField (C : IntermediateField k F) : Prop := IsFunField k C ∧ Algebra.IsSeparable C F
end C
def D3 : Prop := ∀ (p l c : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (τ : Multiplicative (ElementaryAbelianGroup l c) →* (F ≃ₐ[k] F)), Kb p k → IsFunField k F →
  l.Prime → 5 ≤ l → l ≠ p → 3 ≤ c → Function.Injective τ → ∀ D D' : Multiset (HPlace k F), (4 * D.card) ^ 4 < l ^ c →
    (D.map pc).sum = (D'.map pc).sum → D = D'
def E2 : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (I : Set (Pic k F →+ Pic k F)) (R : ℕ), Kb p k → IsFunField k F →
  ((fun C => (DegreeMinusPullPush C).comp (P0 k F).subtype) '' {C : IntermediateField k F | IsSeparableSubfunctionField C ∧ Module.finrank C F ≤ R}).Finite ∧
  ((∀ θ ∈ I, ∀ θ' ∈ I, θ + θ' ∈ I) → (∀ θ ∈ I, ∀ β, Cor β → θ.comp β ∈ I) → (∀ θ (M : ℕ), 0 < M → M • θ ∈ I → θ ∈ I) →
    (∀ θ, (∀ x ∈ P0 k F, θ x = 0) → θ ∈ I) → AddMonoidHom.id _ ∉ I → (∀ C, IsSeparableSubfunctionField C → DegreeMinusPullPush C ∈ I → Module.finrank C F ≤ R) →
    ∃ (C : IntermediateField k F) (K : AddSubgroup (Pic k F)), IsSeparableSubfunctionField C ∧ DegreeMinusPullPush C ∈ I ∧ (∀ C', IsSeparableSubfunctionField C' → DegreeMinusPullPush C' ∈ I → C ≤ C') ∧ (∀ θ, Cor θ → (θ ∈ I ↔ (P0 k F).map θ ≤ K)) ∧
      ∀ (E : Type) [Field E] [Algebra k E] (a b : F →ₐ[k] E) (M : ℕ), IsFunField k E → 0 < M →
        (∀ V, M • (ph a (pc V) - ph b (pc V)) ∈ K) → ∀ z ∈ C, a z = b z)
def PicardQuotientWithFrobenius.IsRigidPicardQuotient {k F : Type} [Field k] [Field F] [Algebra k F] {s : ConstantPreservingAut₃ k F} (T : PicardQuotientWithFrobenius s) : Prop := ∀ (c : T.B) (ε : ℤˣ),
  {z : HPlace k F × HPlace k F | z.1 ≠ z.2 ∧ T.π (pc z.1) + (ε : ℤ) • T.π (pc z.2) = c}.Finite
section H
variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
abbrev FormalPointSum (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] := (F →ₐ[k] E) →₀ ℤ
def cl (x : FormalPointSum k F E) : P0 k E →+ Pic k F := (x.sum fun a c => c • ph a).comp (P0 k E).subtype
def dg (a : F →ₐ[k] E) : ℤ := @Module.finrank F E _ _ a.toRingHom.toAlgebra.toModule
def Adj (u u' : Pic k F →+ Pic k F) : Prop := ∃ (r : ℕ) (G : Fin r → Type) (_ : ∀ i, Field (G i)) (_ : ∀ i, Algebra k (G i)) (a b : ∀ i, F →ₐ[k] G i) (c : Fin r → ℤ),
  (∀ i, IsFunField k (G i)) ∧ ∀ x ∈ P0 k F, u x = ∑ i, c i • ph (b i) (pu (a i) x) ∧ u' x = ∑ i, c i • ph (a i) (pu (b i) x)
def ct (a b : F →ₐ[k] E) (W : HPlace k E) : ℕ := sSup {n | ∀ t, IsUnif W t → ∀ f, a f ∈ W.1 → W.1.valuation (a f - b f) ≤ W.1.valuation t ^ n ∨ n = 0}
def be (g : ℕ) (x y : FormalPointSum k F E) : ℤ := x.sum fun a c => y.sum fun b d => c * d * if a = b then 2 * g * dg a else dg a + dg b - ∑ᶠ W, (ct a b W : ℤ)
end H
def ForallFunctionFieldPairs (H : (k F E : Type) → [Field k] → [Field F] → [Field E] → [Algebra k F] → [Algebra k E] → ℕ → Prop) : Prop :=
  ∀ (k F E : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E] (g : ℕ), IsFunField k F → IsFunField k E → IsGenus k F g → H k F E g
def H1 := ForallFunctionFieldPairs fun k F E _ _ _ _ _ g => (∀ a b : F →ₐ[k] E, a ≠ b → (Function.support (ct a b)).Finite ∧ ct a b = ct b a) ∧
  ∀ (E' : Type) [Field E'] [Algebra k E'] (j : E →ₐ[k] E') (x y : FormalPointSum k F E), IsFunField k E' → be g (x.mapDomain j.comp) (y.mapDomain j.comp) = dg j * be g x y
def H2 := ForallFunctionFieldPairs fun k F E _ _ _ _ _ g => ∀ x : FormalPointSum k F E, 0 ≤ be g x x ∧ (be g x x = 0 ↔ cl x = 0)
def H3 := ForallFunctionFieldPairs fun k F E _ _ _ _ _ g => ∀ u u', Adj u u' → ∀ x : FormalPointSum k F E, (∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (j : E →ₐ[k] E') (x₁ : FormalPointSum k F E'),
    IsFunField k E' ∧ cl x₁ = u.comp (cl (x.mapDomain j.comp))) ∧ ∀ x₁ y y₁ : FormalPointSum k F E, cl x₁ = u.comp (cl x) → cl y₁ = u'.comp (cl y) → be g x₁ y = be g x y₁
def H4 : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], Kb p k → IsFunField k F → (∀ u : Pic k F →+ Pic k F, (Cor u → ∃ u', Adj u u') ∧ ∀ u', Adj u u' →
    (∃ w, Cor w ∧ ∀ x ∈ P0 k F, w x = u x) ∧ (∀ x ∈ P0 k F, u x ∈ P0 k F) ∧ ∀ w w', Adj w w' → Adj (u.comp w) (w'.comp u')) ∧
  (Submodule.span ℤ {v : P0 k F →+ Pic k F | ∃ u, Cor u ∧ v = u.comp (P0 k F).subtype}).FG
def H5 : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (θ : Pic k F →+ Pic k F), Kb p k → IsFunField k F → Cor θ → (∃ x ∈ P0 k F, θ x ≠ 0) →
  ∃ (C : IntermediateField k F) (Z : Set (HPlace k F)), IsSeparableSubfunctionField C ∧ Z.Finite ∧ ∀ V W : HPlace k F, (V.1.comap (algebraMap C F) = W.1.comap (algebraMap C F) → θ (pc V - pc W) = 0) ∧
    (V ∉ Z → θ (pc V - pc W) = 0 → V.1.comap (algebraMap C F) = W.1.comap (algebraMap C F))
def H6 : Prop := ∀ (p r : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (θ : Pic k F →+ Pic k F) (ε : Fin r → ℤ), Kb p k → IsFunField k F → Cor θ → ∃ R : ℕ, ∀ (c : Pic k F) (Z : Set (Fin r → HPlace k F)),
  Z.Infinite → (∀ z ∈ Z, θ (∑ i, ε i • pc (z i)) = c) → (∀ (i : Fin r) (V : HPlace k F), {z ∈ Z | z i = V}.Finite) →
  (∀ i : Fin r, {V : HPlace k F | {z : Fin r → HPlace k F | z i = V ∧ θ (∑ i, ε i • pc (z i)) = c}.Infinite}.Finite) →
  ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (a : Fin r → (F →ₐ[k] E)), IsFunField k E ∧ (∀ i, dg (a i) ≤ R) ∧ (∀ W, θ (∑ i, ε i • ph (a i) (pc W)) = c) ∧
    {W : HPlace k E | ∃ z ∈ Z, ∀ i, W.1.comap (a i).toRingHom = (z i).1}.Infinite
def E4 : Prop := ∀ (p g M : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (T : PicardQuotientWithFrobenius s) (x : FormalPointSum k F F), Kb p k → IsFunField k F → IsGenus k F g →
  T.IsScaledIdempotentOnDegreeZero M → Adj T.u T.u → (∀ y : P0 k F, cl x y = M • y.1 - T.u y) → 8 * (M : ℤ) ^ 2 < be g x x → T.IsRigidPicardQuotient → T.om.H
def E3 : Prop := ∀ (p a r g₁ : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (T : PicardQuotientWithFrobenius s) (γ : F ≃ₐ[k] F), Kb p k → 0 < a →
  IsFunField k F → IsFrobeniusOfExponent (p ^ a) s → (∃ M, T.IsScaledIdempotentOnDegreeZero M) → T.om.Big (p ^ a) 2 → orderOf γ = r → Odd r → ¬ p ∣ r →
  (∀ i V, HPlace.push (kaA (γ ^ i)) V = V → r ∣ i) → IsGenus k (IntermediateField.fixedField (Subgroup.zpowers γ)) g₁ →
  (∀ x ∈ P0 k F, T.π x = 0 → T.π (Pic.push (kaA γ) x) = 0) →
  (∀ i, (∀ x ∈ P0 k F, T.π (Pic.push (kaA (γ ^ i)) x) = T.π x) → r ∣ i) → T.IsRigidPicardQuotient ∨
  ∃ C : IntermediateField k F, IsSeparableSubfunctionField C ∧ 2 ≤ Module.finrank C F ∧ Module.finrank C F ≤ 15 * g₁ ∧ (∀ z ∈ C, γ z ∈ C) ∧
    ∀ i, (∀ z ∈ C, (γ ^ i) z = z) → r ∣ i
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open PadicSections.B PadicSections.G.Mv Filter
namespace T3
variable {k : Type} [Field k] (A : T3 k) {Sg : Set ℕ} (u : A.PicardMapModTorsion Sg) (q : ℕ) (s : A.G) (𝒰 : Ultrafilter ℕ)
variable (Sg) in
def Adm : Prop := A.d s = Multiplicative.ofAdd 1 ∧ TendsToZeroProfinitely 𝒰 ∧ ∀ N, IsGeometricLevel₂ A.d A.ρ' N → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in (𝒰 : Filter ℕ),
  ∀ σ, IsRestrictedAction A.ρ' (s ^ m) (A.Y N) σ → (Nat.card ↥(TorsionPrimeTo (Pic k (A.Y N)) Sg ⊓ FixedPicardClasses σ) : ℝ) ≤ (q : ℝ) ^ (ε * m)
def IsAsymptoticallySmall (N : Subgroup A.G) (θ : Pic k (A.X N) →+ Pic k (A.X N)) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in (𝒰 : Filter ℕ),
  ∀ σ, IsRestrictedAction A.ρ (s ^ m) (A.X N) σ → (Nat.card ↥((P0 k (A.X N) ⊓ FixedPicardClasses σ).map ((u N).comp θ)) : ℝ) ≤ (q : ℝ) ^ (ε * m)
def One (N : Subgroup A.G) : Prop := ∀ C, IsSeparableSubfunctionField C → A.IsAsymptoticallySmall u q s 𝒰 N (DegreeMinusPullPush C) → C = ⊤
def Rep (N : Subgroup A.G) (e : ℕ) {V : Type} [AddCommGroup V] {n n' : ℕ} (C : C1 V n n') : Prop :=
  ∃ (σ : ConstantPreservingAut₃ k (A.X N)) (σ' : ConstantPreservingAut₃ k (A.Y N)) (i : HPlace k (A.X N) ≃ C.X) (i' : HPlace k (A.Y N) ≃ C.O.Y) (π : Pic k (A.Y N) →+ C.O.B) (y₀ : _),
    IsGeometricLevel₂ A.d A.ρ' N ∧ 0 < e ∧ IsRestrictedAction A.ρ (s ^ e) _ σ ∧ IsRestrictedAction A.ρ' (s ^ e) _ σ' ∧ (∀ x, C.F (i x) = i (HPlace.push σ x)) ∧
    (∀ y, C.O.F (i' y) = i' (HPlace.push σ' y)) ∧ HPlace.push σ' y₀ = y₀ ∧ Function.Surjective π ∧ π.ker = AddSubgroup.zmultiples (pc y₀) ∧
    (∀ y, π (Pic.push σ' y) = C.O.S (π y)) ∧ (∀ y, C.O.a (i' y) = π (pc y)) ∧ C.e * C.e = C.e ∧ (∀ z, C.e z = 0 ↔ z ∈ TorsionPrimeTo C.O.B Sg) ∧
    (∀ x (y : Pic k (A.Y N)), u N (pc x) = y → C.b (i x) = C.e (π y)) ∧
    ∀ h h' : ℕ, IsGenus k (A.X N) h → IsGenus k (A.Y N) h' → n' = 2 * h - 2 ∧ n = 2 * h' - 2 ∧
      ∀ K : HDiv k (A.Y N), K.deg = 2 * h' - 2 → Module.finrank k (LSp K) = h' → C.κ = π (QuotientAddGroup.mk K)
def Less (p : ℕ) (Sg : Set ℕ) (g g' : ℕ) : Prop :=
  ∃ (B : T3 k) (b h h' : ℕ) (j : B.G →* A.G) (ι : B.T →ₐ[k] A.T) (ι' : B.T' ≃ₐ[k] A.T'), B.IsAmpleTowerPair p b Sg h h' ∧ A.IsOpenLevelSubgroup₂ j.range ∧
    (∀ γ x, ι (B.ρ γ x) = A.ρ (j γ) (ι x)) ∧ (∀ γ x, ι' (B.ρ' γ x) = A.ρ' (j γ) (ι' x)) ∧ h' ≤ h ∧ 2 * (h - 1) * (g' - 1) ≤ (g - 1) * (h' - 1)
end T3
def D2a : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g', A.IsAmpleTowerPair p a Sg g g' → ∃ s 𝒰, A.Adm Sg (p ^ a) s 𝒰
def D2 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g' u s 𝒰, A.IsAmpleTowerPair p a Sg g g' → A.IsCompatiblePicardMap Sg u → A.Adm Sg (p ^ a) s 𝒰 →
  A.Less p Sg g g' ∨ ∀ M, ∃ N₀, IsGeometricLevel₂ A.d A.ρ' N₀ ∧ M ≤ N₀.relIndex A.d.ker ∧
    ∀ N, IsGeometricLevel₂ A.d A.ρ' N → N ≤ N₀ → N₀ ≤ Subgroup.normalizer (N : Set A.G) → A.One u (p ^ a) s 𝒰 N
def D4a : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g' u s N e (V : Type) [AddCommGroup V] n n' (C : C1 V n n') m, A.IsAmpleTowerPair p a Sg g g' → A.IsCompatiblePicardMap Sg u →
  A.d s = Multiplicative.ofAdd 1 → A.Rep u s N e C → 0 < m → ∀ ψ ∈ C.O.CharactersTrivialOnKernel C.e m, ψ ≠ 1 →
  ∃ θ : Fin n' → ℂ, (∀ b, ‖θ b‖ = 1) ∧ (∀ i : ℕ, 0 < i → ∑ b, θ b ^ i = -((((((p ^ a) ^ e : ℕ) : ℝ) ^ m) ^ (-(i : ℝ) / 2) : ℝ) : ℂ) *
    ∑ᶠ x : C.SecondPointSystem.Pt (m * i), ψ (C.O.N m i (C.b x.1))) ∧ ∃ ι : Fin n ↪ Fin n', ∏ b, θ (ι b) = ψ (C.O.N m 1 C.κ) ∧
    ∀ i : ℕ, 0 < i → ∑ b, θ (ι b) ^ i = -((((((p ^ a) ^ e : ℕ) : ℝ) ^ m) ^ (-(i : ℝ) / 2) : ℝ) : ℂ) * ∑ᶠ y : C.O.Pt (m * i), ψ (C.O.N m i (C.O.a y.1))
def D4 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g' u s 𝒰, A.IsAmpleTowerPair p a Sg g g' → A.IsCompatiblePicardMap Sg u → A.Adm Sg (p ^ a) s 𝒰 →
  ∃ M, ∀ N₀, IsGeometricLevel₂ A.d A.ρ' N₀ → M ≤ N₀.relIndex A.d.ker → ∃ (N : Subgroup A.G) (e : ℕ) (V : Type) (_ : AddCommGroup V) (n n' D : ℕ) (C : C1 V n n'),
    N ≤ N₀ ∧ N₀ ≤ Subgroup.normalizer (N : Set A.G) ∧ A.Rep u s N e C ∧ 0 < D ∧ C.IsAdmissibleCountData ((p ^ a) ^ e) D (𝒰.map (· / e)) ∧ C.Sim (𝒰.map (· / e))
def D5a : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g' u s 𝒰 N e (V : Type) [AddCommGroup V] n n' D (C : C1 V n n'), A.IsAmpleTowerPair p a Sg g g' → A.IsCompatiblePicardMap Sg u →
  A.Adm Sg (p ^ a) s 𝒰 → A.Rep u s N e C → 0 < D → C.IsAdmissibleCountData ((p ^ a) ^ e) D (𝒰.map (· / e)) → C.Sim (𝒰.map (· / e)) → A.One u (p ^ a) s 𝒰 N →
  ∃ (N₁ : Subgroup A.G) (e₁ : ℕ) (σ : ConstantPreservingAut₃ k (A.X N₁)) (T : PicardQuotientWithFrobenius σ), IsGeometricLevel₂ A.d A.ρ' N₁ ∧ 0 < e₁ ∧ IsRestrictedAction A.ρ (s ^ e₁) _ σ ∧ (∃ M, T.IsScaledIdempotentOnDegreeZero M) ∧ T.om.H ∧
    T.om.Big ((p ^ a) ^ e₁) 5 ∧ (∀ x, u N₁ x = 0 → T.π x ∈ TorsionPrimeTo T.B Sg) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in (𝒰.map (· / e₁) : Filter ℕ), (Nat.card {x : T.om.FrobeniusFixedSubgroup m // (x.1 : T.B) ∈ TorsionPrimeTo T.B Sg} : ℝ) ≤ (p : ℝ) ^ (ε * m)
def D5b : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg (g g' : ℕ) u s 𝒰 N e σ (T : PicardQuotientWithFrobenius σ), A.IsAmpleTowerPair p a Sg g g' → A.IsCompatiblePicardMap Sg u → A.Adm Sg (p ^ a) s 𝒰 →
  IsGeometricLevel₂ A.d A.ρ' N → 0 < e → IsRestrictedAction A.ρ (s ^ e) (A.X N) σ → (∃ M, T.IsScaledIdempotentOnDegreeZero M) → T.om.H → T.om.Big ((p ^ a) ^ e) 5 → (∀ x, u N x = 0 → T.π x ∈ TorsionPrimeTo T.B Sg) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in (𝒰.map (· / e) : Filter ℕ), (Nat.card {x : T.om.FrobeniusFixedSubgroup m // (x.1 : T.B) ∈ TorsionPrimeTo T.B Sg} : ℝ) ≤ (p : ℝ) ^ (ε * m)) → g = g'
def D8 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g' (ψ ψ' : A.T' →+* A.T), A.IsAmpleTowerPair p a Sg g g' →
  (∀ γ ∈ A.d.ker, ∀ y, A.ρ γ (ψ y) = ψ (A.ρ' γ y) ∧ A.ρ γ (ψ' y) = ψ' (A.ρ' γ y)) →
  ∃ e : ℕ, (∀ y, ψ' y = ψ y ^ p ^ e) ∨ ∀ y, ψ y = ψ' y ^ p ^ e
def D9 : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g g' N (ψ ψ' : A.T' →+* A.T), A.IsBasicTowerPair p a Sg g g' → IsGeometricLevel₂ A.d A.ρ' N →
  (∀ γ ∈ N, ∀ y, A.ρ γ (ψ y) = ψ (A.ρ' γ y) ∧ A.ρ γ (ψ' y) = ψ' (A.ρ' γ y)) → (∀ c : k, ψ (algebraMap k _ c) = ψ' (algebraMap k _ c)) → ψ = ψ'
def TowerLevelFacts : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg (g g' : ℕ) N, A.IsBasicTowerPair p a Sg g g' → IsGeometricLevel₂ A.d A.ρ' N → (∀ N', N ≤ N' → N' ≤ A.d.ker → IsGeometricLevel₂ A.d A.ρ' N') ∧
  IsGenus k (A.X N) (N.relIndex A.d.ker * (g - 1 : ℤ) + 1) ∧ IsGenus k (A.Y N) (N.relIndex A.d.ker * (g' - 1 : ℤ) + 1) ∧ g' ≤ g ∧
  ((A.X N : Set A.T) = Fxd A.ρ N ∧ (A.Y N : Set A.T') = Fxd A.ρ' N) ∧ ∀ l ∈ Sg, ∀ c : ℕ, ∃ N₁, IsGeometricLevel₂ A.d A.ρ' N₁ ∧ Subgroup.normalizer (N : Set A.G) ≤ Subgroup.normalizer (N₁ : Set A.G) ∧
    ∃ f : N →* Multiplicative (Fin (2 * (N.relIndex A.d.ker * (g' - 1) + 1)) → ZMod (l ^ c)), Function.Surjective f ∧ N₁ = f.ker.map N.subtype
def D1a : Prop := ∀ (k X : Type) [Field k] [Field X] [Algebra k X] (A : T3 k) (ρ : A.G →* RingAut X) p a Sg (N N₁ : Subgroup A.G) g s (χ : N →* ℂ), Kb p k → 0 < a → p ∉ Sg →
  IsUnramifiedTowerWithDegrees k A.d ρ (p ^ a) Sg → IsGeometricLevel₂ A.d ρ N → IsGeometricLevel₂ A.d ρ N₁ → A.IsAbelianLevelPair N N₁ g → IsRestrictedAction ρ g _ s → (∀ x : N, x.1 ∈ N₁ → χ x = 1) →
  (∃! ψ : AddChar (T3.FixedPicardClasses s) ℂ, ∀ i (ν : N) (y : T3.FixedPicardClasses s) V, 0 < i → A.Fr ρ N N₁ g i ν V → y.1 = T3.nmP s i V → ψ y = χ ν) ∧ ∀ ν : N, ∃ i₀, ∀ i, i₀ ≤ i → ∃ V, A.Fr ρ N N₁ g i ν V
def D1b : Prop := ∀ (k : Type) [Field k] (A : T3 k) p a Sg g₁ g₂ (N : Subgroup A.G) g s', A.IsBasicTowerPair p a Sg g₁ g₂ → A.IsAbelianLevelPair N N g → IsRestrictedAction A.ρ' g (A.Y N) s' →
  ∃ N₁, A.IsAbelianLevelPair N N₁ g ∧ (∀ N₂, A.IsAbelianLevelPair N N₂ g → N₁ ≤ N₂) ∧ N₁.relIndex N * Nat.card ↥(TorsionPrimeTo (Pic k (A.Y N)) Sg ⊓ T3.FixedPicardClasses s') = Nat.card ↥(P0 k (A.Y N) ⊓ T3.FixedPicardClasses s')
def SinglePrimeValuationBound : Prop := ∀ (r : ℕ) (P : Polynomial ℤ), r.Prime → P.Monic → (∀ z ∈ P.aroots ℂ, 1 < ‖z‖) → ∃ C : ℕ, ∀ (m i : ℕ) (N : ℤ), 0 < m →
  (N : ℂ) = ((P.aroots ℂ).map fun z => z ^ m - 1).prod → (r : ℤ) ^ i ∣ N → r ^ i ≤ C * m ^ P.natDegree
def PrimeDivisibilityReductionOne : Prop := D1a → D1b → TowerLevelFacts → D1
def AmOf : Prop := SinglePrimeValuationBound → AmC
def PrimeDivisibilityReductionThree : Prop := H1 → H2 → H3 → H4 → H5 → E2
def PrimeDivisibilityReductionFour : Prop := H4 → H5 → H6 → E3
def PrimeDivisibilityReductionFive : Prop := H1 → H2 → H3 → H4 → H6 → E4
def PrimeDivisibilityReductionSix : Prop := TowerLevelFacts → H2 → H3 → H4 → E2 → D2
def PrimeDivisibilityReductionSeven : Prop := PicardQuotientTheorem → S2 → AmC → D3 → D4a → TowerLevelFacts → D4
def PrimeDivisibilityReductionEight : Prop := SinglePrimeValuationBound → TowerLevelFacts → D4a → H1 → H2 → H3 → H4 → E2 → E3 → E4 → D5a
def PrimeDivisibilityReductionNine : Prop := PicardQuotientTheorem → B2 → D4a → TowerLevelFacts → D5b
def ReductionFromProLAnabelianHyperbolic : Prop := PadicSections.ProLAnabelianHyperbolic → D9 → TowerLevelFacts → D6
def PrimeDivisibilityReductionEleven : Prop := D9 → TowerLevelFacts → D7
def PrimeDivisibilityReductionTwelve : Prop := D8a → D9 → TowerLevelFacts → D8
def PrimeDivisibilityReductionThirteen : Prop := D0 → D6 → D7 → TowerLevelFacts → AdmissibleTripleSolvable
def HomStatementForAmplePrimesReduction : Prop := AdmissibleTripleSolvable → D8 → AmC → HomStatementForAmplePrimes
def HyperbolicCurveGroupsAnabelianReduction : Prop := HomStatementForAmplePrimes → AmC → HyperbolicCurveGroupsAnabelian
theorem d0_of (h1 : D1) (h2 : D2a) (h3 : D2) (h4 : D4) (h5 : D5a) (h6 : D5b) : D0 := by
  intro k _ A p a Sg g g' h
  obtain ⟨u, hu⟩ := h1 k A p a Sg g g' h.1
  obtain ⟨s, 𝒰, hs⟩ := h2 k A p a Sg g g' h
  rcases h3 k A p a Sg g g' u s 𝒰 h hu hs with l | l
  · exact Or.inr l
  obtain ⟨M, hM⟩ := h4 k A p a Sg g g' u s 𝒰 h hu hs
  obtain ⟨N₀, a1, a2, a3⟩ := l M
  obtain ⟨N, e, V, _, n, n', D, C, b1, b2, b3, b4, b5, b6⟩ := hM N₀ a1 a2
  have hN : IsGeometricLevel₂ A.d A.ρ' N := by
    obtain ⟨_, _, _, _, _, _, x, _⟩ := b3
    exact x
  obtain ⟨N₁, e₁, σ, T, c1, c2, c3, c4, c5, c6, c7, c8⟩ := h5 k A p a Sg g g' u s 𝒰 N e V n n' D C h hu hs b3 b4 b5 b6 (a3 N hN b1 b2)
  exact Or.inl (h6 k A p a Sg g g' u s 𝒰 N₁ e₁ σ T h hu hs c1 c2 c3 c4 c5 c6 c7 c8)
end PadicSections.G.FrobeniusCount
