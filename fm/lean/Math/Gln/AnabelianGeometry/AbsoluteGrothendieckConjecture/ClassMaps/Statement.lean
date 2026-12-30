import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.ClassFunctions.Statement

namespace AbsoluteGrothendieck.ProfiniteClassMaps
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.BirationalSectionLocalPoints AbsoluteGrothendieck.LocalPointsOfSections MeasureTheory Pointwise
open scoped ComplexConjugate
noncomputable section

def cj {Γ : Type} [Group Γ] {D : Subgroup Γ} [hD : D.Normal] (e : Γ) (d : D) : D :=
  ⟨e⁻¹ * d * e, hD.conj_mem' d d.2 e⟩

structure ClassMap (l : ℕ) {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H]
    (D : Subgroup Γ) [D.Normal] (c : H → Set D) (L : AddSubgroup (D → ZMod l)) : Prop where
  op : IsOpen (D : Set Γ)
  cls : ∀ h, ∃ d0, c h = {d | ∃ e : Γ, d = cj e d0}
  lc : ∀ N : Subgroup Γ, N.Normal → IsOpen (N : Set Γ) → ∀ h, ∀ᶠ h' in nhds h,
    ∀ d' ∈ c h', ∃ d ∈ c h, (d : Γ)⁻¹ * d' ∈ N
  v1 : ∀ χ : Γ → ℂ, IsOpenKernelCharacter χ → ∃ θ : H → ℂ, VCh θ ∧ ∀ h, ∀ d ∈ c h, χ d = θ h
  v2 : ∀ h, ∀ d ∈ c h, ∀ j : ℕ, 0 < j → d ^ j ∈ c (h ^ j)
  conjugation₂ : ∀ g h, c (g * h * g⁻¹) = c h
  one : c 1 = {1}
  hom : ∀ φ ∈ L, IsLocallyConstantHomToAdd φ
  stab : ∀ φ ∈ L, ∀ e : Γ, (fun d => φ (cj e d)) ∈ L

def IsAdditiveClassSelection {l : ℕ} {Γ P : Type} [Group Γ] [Group P] [TopologicalSpace P] {D : Subgroup Γ}
    (c : P → Set D) (L : AddSubgroup (D → ZMod l)) (δ : P → D) : Prop :=
  (∀ p, δ p ∈ c p) ∧ ∀ φ ∈ L, IsLocallyConstantHomToAdd fun p => φ (δ p)
def HasFiniteDifferenceSet {l : ℕ} {Γ P : Type} [Group Γ] {D : Subgroup Γ} [D.Normal]
    (L : AddSubgroup (D → ZMod l)) (δ : P → D) (s : Γ) : Prop :=
  Set.Finite {u : P → ZMod l | ∃ φ ∈ L, u = fun p => φ (cj s (δ p)) - φ (δ p)}
def Gen {l : ℕ} {Γ P : Type} [Group Γ] {D : Subgroup Γ} [D.Normal]
    (L : AddSubgroup (D → ZMod l)) (δ : P → D) : Set P :=
  {p | ∀ s : Γ, (∀ φ ∈ L, φ (cj s (δ p)) = φ (δ p)) → HasFiniteDifferenceSet L δ s}
open Classical in
def Phi {l : ℕ} {Γ P : Type} [Group Γ] {D : Subgroup Γ} [D.Normal]
    (L : AddSubgroup (D → ZMod l)) (δ : P → D) (χ : D → ℂ) (p : P) : ℂ :=
  ∑ᶠ q : Γ ⧸ D, if HasFiniteDifferenceSet L δ q.out then χ (cj q.out (δ p)) else 0
def IrC {P : Type} [Group P] [TopologicalSpace P] (ξ : P → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : P →* Matrix (Fin d) (Fin d) ℂ), IsLocallyConstant ρ ∧ Irred ρ ∧ ∀ g, ξ g = (ρ g).trace
def Chr : Prop := CharacterInvEqConj ∧ BoundStatement ∧ CharacterSumOfIrreducibles ∧ IrreducibleCharactersOrthonormal ∧ VirtualCharacterConstituents ∧ LocallyConstantFiniteQuotient ∧ VirtualCharacterFiniteQuotient ∧ IrreducibleCharactersComplete

open Classical in
def CharacterOrthogonalityBessel : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [T2Space P] [TotallyDisconnectedSpace P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
  (∀ (N : Subgroup P) [N.Normal] [Fintype (P ⧸ N)], IsOpen (N : Set P) → ∀ f : P ⧸ N → ℂ,
    ∫ g, f (g : P ⧸ N) ∂μ = (Fintype.card (P ⧸ N) : ℂ)⁻¹ * ∑ q, f q) ∧
  (∀ ξ η : P → ℂ, IrC ξ → IrC η → ∫ g, ξ g * conj (η g) ∂μ = if ξ = η then 1 else 0) ∧
  (∀ θ η : P → ℂ, VCh θ → VCh η → ∃ m : ℤ, ∫ g, θ g * conj (η g) ∂μ = m) ∧
  (∀ (Ψ : P → ℂ) (B ε : ℝ), AEStronglyMeasurable Ψ μ → (∀ g, ‖Ψ g‖ ≤ B) → 0 < ε →
    Set.Finite {ξ : P → ℂ | IrC ξ ∧ ε ≤ ‖∫ g, Ψ g * conj (ξ g) ∂μ‖}) ∧
  ∀ K : Subgroup P, IsClosed (K : Set P) → K.index = 0 → μ K = 0
def FreeOnDifferentials : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [T2Space P] [TotallyDisconnectedSpace P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (O : Set P) (Φ : P → ℂ) (B : ℝ),
  IsOpen O → (∀ g, ∀ x ∈ O, g * x * g⁻¹ ∈ O ∧ Φ (g * x * g⁻¹) = Φ x) →
  (∀ x ∈ O, ∀ᶠ y in nhds x, Φ y = Φ x) → AEStronglyMeasurable Φ μ → (∀ g, ‖Φ g‖ ≤ B) →
  (∀ ξ, IrC ξ → ∃ m : ℤ, ∫ g, Φ g * conj (ξ g) ∂μ = m) → ∃ θ, VCh θ ∧ ∀ x ∈ O, θ x = Φ x
def LinearTwistsHeisenbergCharacter : Prop := ∀ (l : ℕ) [Fact l.Prime] (P : Type) [Group P] [TopologicalSpace P],
  (∀ u : P → ZMod l, IsLocallyConstantHomToAdd u → IrC (fun g => ex l (u g)) ∧ IsOpenKernelCharacter (fun g => ex l (u g)) ∧
    (∀ θ, IsOpenKernelCharacter θ → IsOpenKernelCharacter fun g => θ g * ex l (u g)) ∧ ∀ θ, VCh θ → VCh fun g => θ g * ex l (u g)) ∧
  ∀ a b T : P → ZMod l, IsLocallyConstantHomToAdd a → IsLocallyConstantHomToAdd b → IsLocallyConstant T → (∀ g h, T (g * h) = T g + T h + a g * b h) →
    IsOpenKernelCharacter fun g => if a g = 0 ∧ b g = 0 then (l : ℂ) * ex l (T g) else 0

def RepresentingHomExistsUnique : Prop := ∀ (l : ℕ) [Fact l.Prime] (Γ P : Type) [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Group P]
  [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  (D : Subgroup Γ) [D.Normal] (c : P → Set D) (L : AddSubgroup (D → ZMod l)), ClassMap l D c L → l ≠ 2 →
  Pro l P → D.index ^ 4 < l → D.index.factorial ^ 2 < l → 2 * D.index ^ 2 < l →
  (∃ δ, IsAdditiveClassSelection c L δ) ∧ ∀ δ δ', IsAdditiveClassSelection c L δ → IsAdditiveClassSelection c L δ' → ∃ e : Γ, ∀ φ ∈ L, ∀ p, φ (δ' p) = φ (cj e (δ p))
def SylowExtension : Prop := ∀ (l : ℕ) [Fact l.Prime] (Γ H : Type) [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  (D : Subgroup Γ) [D.Normal] (c : H → Set D) (L : AddSubgroup (D → ZMod l)) (P J : Subgroup H)
  (δ : P → D) (V : Set (D → ZMod l)), ClassMap l D c L → 2 * D.index < l → IsClosed (P : Set H) → Pro l P →
  (∀ N : Subgroup H, N.Normal → IsOpen (N : Set H) → ¬ l ∣ (P ⊔ N).index) →
  IsAdditiveClassSelection (fun p : P => c p) L δ → V.Finite → V ⊆ L →
  (∀ e : Γ, (∀ φ ∈ V, ∀ p, φ (cj e (δ p)) = φ (δ p)) → ∀ φ ∈ L, ∀ p, φ (cj e (δ p)) = φ (δ p)) →
  J.Normal → IsOpen (J : Set H) → P ⊔ J = ⊤ →
  (∀ φ ∈ V, ∀ (e : Γ) (p : P), (p : H) ∈ J → φ (cj e (δ p)) = 0) →
  ∀ φ ∈ L, ∃ u : H → ZMod l, IsLocallyConstantHomToAdd u ∧ ∀ p : P, u p = φ (δ p)
def ClassMapClaim : Prop := ∀ (l : ℕ) [Fact l.Prime] (Γ P : Type) [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Group P]
  [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  (D : Subgroup Γ) [D.Normal] (c : P → Set D) (L : AddSubgroup (D → ZMod l)) (δ : P → D),
  ClassMap l D c L → IsAdditiveClassSelection c L δ → Dense (Gen L δ) ∧
    ∀ χ : D → ℂ, IsOpenKernelCharacter χ → ∃ θ, VCh θ ∧ ∀ p ∈ Gen L δ, θ p = Phi L δ χ p
def ClassMapRepresentability : Prop := ∀ (l : ℕ) [Fact l.Prime] (Γ P : Type) [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Group P]
  [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  (D : Subgroup Γ) [D.Normal] (c : P → Set D) (L : AddSubgroup (D → ZMod l)) (δ : P → D)
  (a b T : D → ZMod l), ClassMap l D c L → IsAdditiveClassSelection c L δ → l ≠ 2 → Pro l P → D.index ^ 2 < l →
  (∀ u : P → ZMod l, IsLocallyConstantHomToAdd u → ∃ U : P → ZMod (l ^ 2), IsLocallyConstantHomToAdd U ∧ ∀ g, ZMod.cast (U g) = u g) →
  a ∈ L → b ∈ L → IsLocallyConstant T → (∀ g h, T (g * h) = T g + T h + a g * b h) →
  (∀ s, HasFiniteDifferenceSet L δ s → ∀ p, a (cj s (δ p)) = a (δ p) ∧ b (cj s (δ p)) = b (δ p)) →
  ∃ S : P → ZMod l, IsLocallyConstant S ∧ ∀ g h, S (g * h) = S g + S h + a (δ g) * b (δ h)

section
variable {k : Type} [Field k] [NumberField k] (res : PP k →* GG k)
  (C : Subgroup (GG k) → GG k → Set (PP k)) (l : ℕ) [Fact l.Prime]
abbrev CompositumGaloisSubgroup (U : Subgroup (PP k)) (H : Subgroup (GG k)) : Subgroup (H.comap res) := U.subgroupOf (H.comap res)
def cH (U : Subgroup (PP k)) (H : Subgroup (GG k)) (h : H) : Set (CompositumGaloisSubgroup res U H) :=
  {d | ((d : H.comap res) : PP k) ∈ C H h}
def Kch (ζ : ConstantFieldClosure k) (U : Subgroup (PP k)) (H : Subgroup (GG k)) (f : RatFuncAlgebraicClosure k) (φ : CompositumGaloisSubgroup res U H → ZMod l) : Prop :=
  ∀ d : CompositumGaloisSubgroup res U H, km l ζ ((d : H.comap res) : PP k) f (φ d)
end
def VirtualSectionClassMapKummerCharacters : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k)
  (C : Subgroup (GG k) → GG k → Set (PP k)) (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (U : Subgroup (PP k))
  [U.Normal] (N0 H : Subgroup (GG k)), IsRes res → IsVirtualSection₂ res C → Lev res C U N0 → IsPrimitiveRoot ζ l →
  IsClosed (H : Set (GG k)) → H ≤ N0 → (∀ h ∈ H, h ζ = ζ) →
  CompactSpace (H.comap res) ∧ (CompositumGaloisSubgroup res U H).index ≤ U.index ∧
  (∀ e : H.comap res, ∃ γ : H.comap res, res γ = 1 ∧ γ⁻¹ * e ∈ CompositumGaloisSubgroup res U H) ∧
  (∀ d ∈ U, res d ∈ H → ∀ f ∈ FixedFieldOverSubgroup res U H, f ≠ 0 → ∀ a a', km l ζ d f a → km l ζ d f a' → a = a') ∧
  (∀ f ∈ FixedFieldOverSubgroup res U H, f ≠ 0 → ∃ φ, Kch res l ζ U H f φ) ∧
  (∀ f ∈ FixedFieldOverSubgroup res U H, ∀ e : H.comap res, (e : PP k) f ∈ FixedFieldOverSubgroup res U H ∧
    ∀ φ, Kch res l ζ U H f φ → Kch res l ζ U H ((e : PP k) f) fun d => φ (cj e d)) ∧
  ∃ L : AddSubgroup (CompositumGaloisSubgroup res U H → ZMod l),
    (∀ φ, φ ∈ L ↔ ∃ f ∈ FixedFieldOverSubgroup res U H, f ≠ 0 ∧ Kch res l ζ U H f φ) ∧ ClassMap l (CompositumGaloisSubgroup res U H) (cH res C U H) L
def ClosedSubgroupSylow : Prop := ∀ (k : Type) [Field k] [NumberField k] (l : ℕ) [Fact l.Prime]
  (ι : ConstantFieldClosure k →+* PadicAlgCl l) (N0 H0 : Subgroup (GG k)), IsOpen (N0 : Set (GG k)) →
  (H0 = ⊤ ∨ H0 = Dec l ι ⊥) → IsClosed (GLv l H0 N0 : Set (GG k)) ∧
  (∀ g ∈ GLv l H0 N0, ∀ x : ConstantFieldClosure k, x ^ (l ^ 2) = 1 → g x = x) ∧
  ∀ P W : Subgroup (GG k), Syl l P (GLv l H0 N0) → IsOpen (W : Set (GG k)) → P ≤ W →
    ∀ N : Subgroup (GLv l H0 N0 ⊓ W : Subgroup (GG k)), N.Normal →
      IsOpen (N : Set (GLv l H0 N0 ⊓ W : Subgroup (GG k))) → ¬ l ∣ (P.subgroupOf (GLv l H0 N0 ⊓ W) ⊔ N).index
def BocksteinProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (l : ℕ) [Fact l.Prime] (P : Subgroup (GG k)),
  IsClosed (P : Set (GG k)) → (∀ g ∈ P, ∀ x : ConstantFieldClosure k, x ^ (l ^ 2) = 1 → g x = x) →
  ∀ u : P → ZMod l, IsLocallyConstantHomToAdd u → ∃ U : P → ZMod (l ^ 2), IsLocallyConstantHomToAdd U ∧ ∀ g, ZMod.cast (U g) = u g
end
end AbsoluteGrothendieck.ProfiniteClassMaps
