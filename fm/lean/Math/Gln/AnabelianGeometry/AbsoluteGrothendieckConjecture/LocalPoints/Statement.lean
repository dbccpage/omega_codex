import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalPoints.Defs
namespace AbsoluteGrothendieck.LocalPointsOfSections
open AbsoluteGrothendieck.VirtualCharacterLemmas AbsoluteGrothendieck.BirationalSectionLocalPoints Pointwise
noncomputable section
abbrev tw {k : Type} [Field k] [NumberField k] {l : ℕ} [Fact l.Prime] (ι : ConstantFieldClosure k →+* PadicAlgCl l) (g : GG k) :
    ConstantFieldClosure k →+* PadicAlgCl l := ι.comp (g : ConstantFieldClosure k →+* ConstantFieldClosure k)

def VirtualSectionLimit : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C →
  (∀ (U : Subgroup (PP k)) [U.Normal], IsOpen (U : Set (PP k)) → ∃ s : GG k →* PP k ⧸ U,
    ∀ g, ∃ d ∈ C ⊤ g, (res d)⁻¹ * g ∈ U.map res ∧ (d : PP k ⧸ U) = s g) →
  ∃ s : GG k →* PP k, Continuous s ∧ ∀ g, res (s g) = g ∧ s g ∈ C ⊤ g
def LevelProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C →
  ∀ U : Subgroup (PP k), U.Normal → IsOpen (U : Set (PP k)) → (∃ N0, Lev res C U N0) ∧
    ∀ N0, Lev res C U N0 → (∀ N1 : Subgroup (GG k), N1.Normal → IsOpen (N1 : Set (GG k)) → N1 ≤ N0 →
      Lev res C U N1) ∧ ∀ H : Subgroup (GG k), IsClosed (H : Set (GG k)) → ∀ n ∈ H, n ∈ N0 → C H n ⊆ U
def SylowSubgroupCriterion : Prop := ∀ (k : Type) [Field k] [NumberField k] (l : ℕ) [Fact l.Prime] (H : Subgroup (GG k)),
  IsClosed (H : Set (GG k)) → (∀ Q : Subgroup (GG k), IsClosed (Q : Set (GG k)) → Q ≤ H → Pro l Q →
    ∃ P, Syl l P H ∧ Q ≤ P) ∧ (∀ P Q : Subgroup (GG k), Syl l P H → IsClosed (Q : Set (GG k)) → P ≤ Q → Q ≤ H → Pro l Q → Q = P) ∧
    ∀ P (H0 : Subgroup (GG k)), Syl l P H → H0 ≤ Subgroup.normalizer (H : Set (GG k)) → ∀ g ∈ H0, H ≤ H0 →
      ∃ n ∈ H0, n ∈ Subgroup.normalizer (P : Set (GG k)) ∧ n⁻¹ * g ∈ H
def ProfinitePartitionStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [TotallyDisconnectedSpace Γ] (e : Γ),
  ∃ e' ∈ (Subgroup.zpowers e).topologicalClosure, ∀ (N : Subgroup Γ) [N.Normal], IsOpen (N : Set Γ) →
    ¬ l ∣ orderOf (QuotientGroup.mk e' : Γ ⧸ N) ∧
      ∀ m : ℕ, ¬ l ∣ m → ∃ j : ℕ, 0 < j ∧ j ≡ 1 [MOD m] ∧ (e ^ j)⁻¹ * e' ∈ N
def VirtualSectionFirstProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C →
  ∀ U N0, Lev res C U N0 → ∃ B : ℕ, ∀ (l : ℕ) [Fact l.Prime], B < l → ∀ (ι : ConstantFieldClosure k →+* PadicAlgCl l) H0,
    (H0 = ⊤ ∨ H0 = Dec l ι ⊥) → ∃ ζ P, LocalSectionSetting res C l ζ ι U N0 H0 P
def LocalPointConjugation : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k)
  (C : Subgroup (GG k) → GG k → Set (PP k)) (l : ℕ) [Fact l.Prime] ζ (ι : ConstantFieldClosure k →+* PadicAlgCl l) U N0 H0 P,
  LocalSectionSetting res C l ζ ι U N0 H0 P → ∀ g ∈ H0, g ∈ Subgroup.normalizer (P : Set (GG k)) → LocalSectionSetting res C l ζ (tw ι g) U N0 H0 P
def TransferProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (l : ℕ) [Fact l.Prime] (P H : Subgroup (GG k))
  (a b : GG k → ZMod l), IsClosed (H : Set (GG k)) → Syl l P H → IsLocallyConstantHomToAdd (fun h : H => a h) → IsLocallyConstantHomToAdd (fun h : H => b h) →
  (∃ T : P → ZMod l, IsLocallyConstant T ∧ ∀ g h : P, T (g * h) = T g + T h + a g * b h) →
  ∃ T : H → ZMod l, IsLocallyConstant T ∧ ∀ g h : H, T (g * h) = T g + T h + a g * b h
open Classical in
def TopologicalExistenceClaim : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [TotallyDisconnectedSpace Γ] (V : Subgroup Γ) [V.Normal] (χ : Γ → ℂ), IsOpen (V : Set Γ) →
  IsOpenKernelCharacter (fun v : V => χ v) → IsOpenKernelCharacter fun d : Γ => if d ∈ V then ∑ᶠ q : Γ ⧸ V, χ (q.out⁻¹ * d * q.out) else 0
def RamificationPolynomialExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (U : Subgroup (PP k)), U.Normal →
  IsOpen (U : Set (PP k)) → ∃ Δ : Polynomial k, Δ ≠ 0 ∧ ∀ (A : Type) [Field A] (φ : k →+* A)
    (O : ValuationSubring (RatFuncAlgebraicClosure k)) (y : O →+* A) (z : A), (∀ c : k, HasFiniteValue O y (algebraMap k _ c) (φ c)) →
    HasFiniteValue O y (tt k) z → Polynomial.eval₂ φ z Δ ≠ 0 → ∀ γ, Keep {x | ∀ d ∈ U, d x = x} O y γ → γ ∈ U
def VirtualSectionSecondProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C →
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ ι : ConstantFieldClosure k →+* PadicAlgCl l, (∃ x, IsLocalPoint C l ι x) ∧
    (∀ x x', IsLocalPoint C l ι x → IsLocalPoint C l ι x' → x = x') ∧ ∀ x g, IsLocalPoint C l ι x → IsLocalPoint C l (tw ι g) x
def LocalPointAuxiliaryLemma : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C →
  ∀ f : RatFunc k, (f = RatFunc.X⁻¹ ∨ ∃ b : k, f = RatFunc.X - RatFunc.C b) →
  ∃ (α : ℕ+ → RatFuncAlgebraicClosure k) (u : GG k → ℕ+ → ConstantFieldClosure k),
    (∀ M : ℕ+, α M ^ (M : ℕ) = algebraMap (RatFunc k) _ f) ∧ (∀ M N : ℕ+, α (M * N) ^ (N : ℕ) = α M) ∧
    (∀ M, IsLocallyConstant fun g => u g M) ∧ (∀ g h M, u (g * h) M = u g M * g (u h M)) ∧
    ∀ g, ∃ d ∈ C (Subgroup.zpowers g).topologicalClosure g, res d = g ∧ ∀ M, d (α M) = (u g M : RatFuncAlgebraicClosure k) * α M

def KappaProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] ζ (ι : ConstantFieldClosure k →+* PadicAlgCl l) U N0 H0 P, LocalSectionSetting res C l ζ ι U N0 H0 P →
  (∃ κ, Kap res C l ζ U P κ) ∧ ∀ κ κ', Kap res C l ζ U P κ → Kap res C l ζ U P κ' →
    ∃ γ, res γ = 1 ∧ ∀ p ∈ P, ∀ f ∈ FixedFieldOverSubgroup res U P, f ≠ 0 → κ' p f = κ p (γ f)
def AuxiliaryIntermediateStatement : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  Finite (DifferenceClosureSubgroup res l U P κ) ∧ ∃ W1 : Subgroup (GG k), IsOpen (W1 : Set (GG k)) ∧ P ≤ W1 ∧
    ∀ W : Subgroup (GG k), IsOpen (W : Set (GG k)) → P ≤ W → W ≤ W1 →
      ∀ f ∈ FixedFieldOverSubgroup res U (GLv l H0 N0 ⊓ W), f ≠ 0 → ∃ κ' : GG k → ZMod l,
        IsLocallyConstantHomToAdd (fun h : (GLv l H0 N0 ⊓ W : Subgroup (GG k)) => κ' h) ∧ ∀ p ∈ P, κ' p = κ p f
def ST_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  ∀ f ∈ FixedFieldOverSubgroup res U P, f ≠ 0 → f ≠ 1 →
    (∀ γ, Sig res l U P κ γ → ∀ p ∈ P, κ p (γ f) = κ p f ∧ κ p (γ (1 - f)) = κ p (1 - f)) →
    ∃ T : P → ZMod l, IsLocallyConstant T ∧ ∀ g h : P, T (g * h) = T g + T h + κ g f * κ h (1 - f)

def VirtualSectionPlaceProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  ∃ O y, IsAssociatedPlace res l ζ ι U P κ O y ∧ ∀ γ, Sig res l U P κ γ → Keep (FixedFieldOverSubgroup res U P) O y γ
def VirtualSectionSecondPlaceProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  ∀ O y O' y', IsAssociatedPlace res l ζ ι U P κ O y → IsAssociatedPlace res l ζ ι U P κ O' y' →
    ∀ f ∈ FixedFieldOverSubgroup res U P, ∀ z, HasFiniteValue O y f z ↔ HasFiniteValue O' y' f z
def LocalPointEquality : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  ∀ e, InD res l ζ U H0 P κ e → ∀ O y O' y', IsAssociatedPlace res l ζ ι U P κ O y →
    IsAssociatedPlace res l ζ (tw ι (res e)⁻¹) U P κ O' y' → ∀ f ∈ FixedFieldOverSubgroup res U P, ∀ z, HasFiniteValue O y f z ↔ HasFiniteValue O' y' (e f) z
def XY_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  ∀ O y x, IsAssociatedPlace res l ζ ι U P κ O y → IsLocalPoint C l ι x → (∀ z, x = some z → HasFiniteValue O y (tt k) z) ∧ (x = none → tt k ∉ O)

def ExistsNonzeroFixedFunction {k : Type} [Field k] [NumberField k] (res : PP k →* GG k) (l : ℕ) [Fact l.Prime] (U : Subgroup (PP k))
    (P : Subgroup (GG k)) (κ : GG k → RatFuncAlgebraicClosure k → ZMod l) (g : GG k) (γ : PP k) : Prop :=
  ∃ f ∈ FixedFieldOverSubgroup res U P, f ≠ 0 ∧ ∀ N : ℕ, ¬ l ∣ N →
    (∀ p ∈ P, κ (g ^ N * p * (g ^ N)⁻¹) (γ f) - κ (g ^ N * p * (g ^ N)⁻¹) f = κ p (γ f) - κ p f) →
    ∃ p ∈ P, ∑ i ∈ Finset.range N, (κ (g ^ i * p * (g ^ i)⁻¹) (γ f) - κ (g ^ i * p * (g ^ i)⁻¹) f) ≠ 0
def VirtualSectionFirstPrimeProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  (∃ D : Subgroup (PP k), IsClosed (D : Set (PP k)) ∧ ∀ e, e ∈ D ↔ InD res l ζ U H0 P κ e) ∧
    ∀ g ∈ H0, g ∈ Subgroup.normalizer (P : Set (GG k)) → ∃ e, res e = g ∧ InD res l ζ U H0 P κ e
def VirtualSectionSecondPrimeProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  ∀ e, InD res l ζ U H0 P κ e → HasOrderPrimeTo l (res e) → ∀ Good : Set (PP k),
    (∀ γ, res γ = 1 → γ ∉ Good → ExistsNonzeroFixedFunction res l U P κ (res e) γ) →
    ∃ d ∈ C H0 (res e), ∃ γ ∈ Good, res γ = 1 ∧ d⁻¹ * (γ * e) ∈ U
def VirtualSectionThirdPrimeProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  H0 = Dec l ι ⊥ → ∀ O y, IsAssociatedPlace res l ζ ι U P κ O y → ∀ g ∈ H0, g ∈ Subgroup.normalizer (P : Set (GG k)) → HasOrderPrimeTo l g →
    ∀ γ, res γ = 1 → ¬ Keep (FixedFieldOverSubgroup res U P) O y γ → ExistsNonzeroFixedFunction res l U P κ g γ
def VirtualSectionFourthPrimeProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k))
  (l : ℕ) [Fact l.Prime] (ζ : ConstantFieldClosure k) (ι : ConstantFieldClosure k →+* PadicAlgCl l) (U : Subgroup (PP k)) (N0 H0 P : Subgroup (GG k))
  (κ : GG k → RatFuncAlgebraicClosure k → ZMod l), LocalSectionSetting res C l ζ ι U N0 H0 P → Kap res C l ζ U P κ →
  H0 = ⊤ → ∀ g ∈ Subgroup.normalizer (P : Set (GG k)), HasOrderPrimeTo l g →
    (∀ j : ℤ, ∃ O y, IsAssociatedPlace res l ζ (tw ι (g ^ j)) U P κ O y ∧ ∀ γ, res γ = 1 → Keep (FixedFieldOverSubgroup res U P) O y γ → γ ∈ U) →
    (∀ γ, Sig res l U P κ γ → γ ∈ U) → ∀ γ, res γ = 1 → γ ∉ U → ExistsNonzeroFixedFunction res l U P κ g γ
def VirtualSectionThirdProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C → HasLocalPointsOffFiniteSets C →
  ∃ s : GG k →* PP k, Continuous s ∧ ∀ g, res (s g) = g ∧ s g ∈ C ⊤ g

def Geo {k : Type} [Field k] [NumberField k] (O : ValuationSubring (RatFuncAlgebraicClosure k)) (y : O →+* ConstantFieldClosure k) : Prop :=
  (∀ x : O, ¬ IsUnit x → y x = 0) ∧ ∀ x : ConstantFieldClosure k, HasFiniteValue O y x x
def InDec {k : Type} [Field k] [NumberField k] (res : PP k →* GG k) (O : ValuationSubring (RatFuncAlgebraicClosure k))
    (y : O →+* ConstantFieldClosure k) (e : PP k) : Prop := ∀ f z, HasFiniteValue O y f z ↔ HasFiniteValue O y (e f) (res e z)
def GeometricPlaceTransitivity : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : IntermediateField (RatFunc k) (RatFuncAlgebraicClosure k))
  O y O' y', Geo O y → Geo O' y' → (∀ x : ConstantFieldClosure k, (x : RatFuncAlgebraicClosure k) ∈ E) → (∀ f ∈ E, ∀ z, HasFiniteValue O y f z ↔ HasFiniteValue O' y' f z) →
  ∃ γ ∈ E.fixingSubgroup, ∀ f z, HasFiniteValue O y f z ↔ HasFiniteValue O' y' (γ f) z
def CyclicDecompositionGroupExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (N0 : Subgroup (GG k)), N0.Normal →
  IsOpen (N0 : Set (GG k)) → ∀ (g0 : GG k) (B : ℕ), ∃ (l : ℕ) (_ : Fact l.Prime) (ι : ConstantFieldClosure k →+* PadicAlgCl l),
    B < l ∧ Dec l ι ⊥ ⊔ N0 = Subgroup.zpowers g0 ⊔ N0
def LocalPropositionK : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C →
  ∀ U N0, Lev res C U N0 → ∀ (g0 : GG k) (B : ℕ), ∃ (l : ℕ) (_ : Fact l.Prime) (ι : ConstantFieldClosure k →+* PadicAlgCl l)
    (g : GG k), B < l ∧ g⁻¹ * g0 ∈ N0 ∧
    ∀ x, IsLocalPoint C l ι x → (∀ z, x = some z → z ∈ ι.range) → ∃ O y, Geo O y ∧
      (∀ b : ConstantFieldClosure k, x = some (ι b) → HasFiniteValue O y (tt k) b) ∧ (x = none → tt k ∉ O) ∧
      ∃ d ∈ C (Subgroup.zpowers g).topologicalClosure g, res d = g ∧ ∃ e, InDec res O y e ∧ res e = g ∧ d⁻¹ * e ∈ U
def ClassMeetsRationalDecomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C → ¬ HasLocalPointsOffFiniteSets C →
  ∃ O y, Geo O y ∧ (tt k ∉ O ∨ ∃ b : k, HasFiniteValue O y (tt k) (algebraMap k _ b)) ∧
    ∀ g, ∃ d ∈ C ⊤ g, InDec res O y d
def TameDecompositionGroup : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k), IsRes res →
  ∀ O y (f : RatFunc k) (α : ℕ+ → RatFuncAlgebraicClosure k), Geo O y → (f = RatFunc.X⁻¹ ∨ ∃ b : k, f = RatFunc.X - RatFunc.C b) →
    HasFiniteValue O y (algebraMap (RatFunc k) _ f) 0 → (∀ M : ℕ+, α M ^ (M : ℕ) = algebraMap (RatFunc k) _ f) →
    (∀ e, InDec res O y e → res e = 1 → (∀ M, e (α M) = α M) → e = 1) ∧
      ∀ d : PP k, ∃ e, InDec res O y e ∧ res e = res d ∧ ∀ M, e (α M) = d (α M)
def VirtualSectionFourthProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] (res : PP k →* GG k) (C : Subgroup (GG k) → GG k → Set (PP k)), IsRes res → IsVirtualSection₂ res C → ¬ HasLocalPointsOffFiniteSets C →
  ∃ s : GG k →* PP k, Continuous s ∧ ∀ g, res (s g) = g ∧ s g ∈ C ⊤ g
end
end AbsoluteGrothendieck.LocalPointsOfSections
