import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FieldTowers

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup
section
variable (l : ℕ) {Ω : Type} [Field Ω]
def IterateFixesPowerRoots (g : Ω → Ω) (a : Ω) : Prop := ∃ m > 0, ∀ n b, b ^ l ^ n = a → g^[m] b = b
def FixesPowerRootsOfUnity (g : Ω → Ω) : Prop := ∀ n z, z ^ l ^ n = 1 → g z = z
def PreservesValuationSubring₂ (V : ValuationSubring Ω) (g : Ω → Ω) : Prop := ∀ x, g x ∈ V ↔ x ∈ V
def IsInertiaElement₃ (V : ValuationSubring Ω) (g : Ω → Ω) : Prop := ∀ x ∈ V, V.valuation (g x - x) < 1
def HoldsOnValuationUnits (W : ValuationSubring Ω) (H : Ω → Prop) : Prop := ∀ a, W.valuation a = 1 → H a
def IsGreatestUnitValuation (W : ValuationSubring Ω) (H : Ω → Prop) : Prop := IsGreatest {V | HoldsOnValuationUnits V H} W
def HasFiniteOrbits (g : Ω → Ω) : Prop := ∀ a, ∃ m > 0, g^[m] a = a
def IsMulIndependentModulo {j : ℕ} (t : Fin j → Ω) (H : Ω → Prop) : Prop := (∀ i, t i ≠ 0) ∧ ∀ c : Fin j → ℤ, H (∏ i, t i ^ c i) → c = 0
end
def IsProLElement₂ (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (g : G) : Prop := ∀ V : OpenNormalSubgroup G, ∃ n, g ^ l ^ n ∈ V
def ForAllPrimesAndFieldExtensions (T : ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω], T l F Ω
structure Kf (l : ℕ) [Fact l.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (f : (Ω ≃ₐ[F] Ω) → Ω → ℚ_[l]) : Prop where
  mul : ∀ (g : Ω ≃ₐ[F] Ω) a b, FixesPowerRootsOfUnity l g → a ≠ 0 → b ≠ 0 → f g (a * b) = f g a + f g b
  pow : ∀ (g : Ω ≃ₐ[F] Ω) a (m : ℕ), FixesPowerRootsOfUnity l g → f (g ^ m) a = m * f g a
  fix : ∀ (g : Ω ≃ₐ[F] Ω) b (n : ℕ), FixesPowerRootsOfUnity l g → g (b ^ l ^ n) = b ^ l ^ n → (g b = b ↔ ‖f g b‖ ≤ 1)
  ker : ∀ (g : Ω ≃ₐ[F] Ω) a, FixesPowerRootsOfUnity l g → (f g a = 0 ↔ IterateFixesPowerRoots l g a)
  cj : ∀ (g h : Ω ≃ₐ[F] Ω) (c : Ω ≃+* Ω) a, FixesPowerRootsOfUnity l g → (∀ x, c (g x) = h (c x)) → f h (c a) = (cyclotomicCharacter Ω l c : ℤ_[l]) * f g a
  co : ∀ a, ∃ κ : (Ω ≃ₐ[F] Ω) → ℚ_[l], ContinuousOn κ {g | g a = a} ∧ ∀ g : Ω ≃ₐ[F] Ω, g a = a → (FixesPowerRootsOfUnity l g → κ g = f g a) ∧
    ∀ h : Ω ≃ₐ[F] Ω, h a = a → κ (g * h) = κ g + (cyclotomicCharacter Ω l g.toRingEquiv : ℤ_[l]) * κ h
def KummerCharacterExists₂ : Prop := ForAllPrimesAndFieldExtensions fun l _ F Ω _ _ _ => ∃ f, Kf l (F := F) (Ω := Ω) f
def ForAllKummerCharacters (T : ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], ((Ω ≃ₐ[F] Ω) → Ω → ℚ_[l]) → Prop) : Prop := ForAllPrimesAndFieldExtensions fun l _ F Ω _ _ _ => ∀ f, Kf l f → T l F Ω f
def CharactersAreKummer : Prop := ForAllPrimesAndFieldExtensions fun _ _ F Ω _ _ _ => ∀ (S : Subgroup (Ω ≃ₐ[F] Ω)) (ψ : S →* Ωˣ), IsClosed (S : Set (Ω ≃ₐ[F] Ω)) → IsOpen (ψ.ker : Set S) → (∀ g h : S, g.1 (ψ h) = ψ h) → ∃ a ≠ 0, ∀ g : S, g.1 a = ψ g * a
def ProLRootFixingOverClosedSubfield : Prop := ForAllPrimesAndFieldExtensions fun l _ F Ω _ _ _ => ∀ (k : Subfield Ω) [IsAlgClosed k] (y : Ω ≃ₐ[F] Ω), IsProLElement₂ l y → FixesPowerRootsOfUnity l y → (∀ a ∈ k, y a ∈ k ∧ IterateFixesPowerRoots l y a) → ∀ a ∈ k, y a = a
def CommutingPairRelation : Prop := ForAllKummerCharacters fun l _ F Ω _ _ _ f => ∀ (x g : Ω ≃ₐ[F] Ω) a, FixesPowerRootsOfUnity l x → FixesPowerRootsOfUnity l g → Commute x g → a ≠ 0 → a ≠ 1 → f x a * f g (1 - a) = f x (1 - a) * f g a
def ClosedProLSubgroupStatement : Prop := ForAllKummerCharacters fun l _ F Ω _ _ _ f => ∀ S : Subgroup (Ω ≃ₐ[F] Ω), IsClosed (S : Set (Ω ≃ₐ[F] Ω)) → (∀ g ∈ S, IsProLElement₂ l g ∧ FixesPowerRootsOfUnity l g) → (∃ g ∈ S, ∃ h ∈ S, ¬ Commute g h) →
  ∃ g ∈ S, ∃ h ∈ S, ∃ s, s ≠ 0 ∧ s ≠ 1 ∧ f g s * f h (1 - s) ≠ f g (1 - s) * f h s
def MultiplicativeFamilyIdentity : Prop := ∀ (Ω E ι : Type) [Field Ω] [Field E] (f : ι → Ω → E) (x g h : ι) (s a : Ω), (∀ i a b, a ≠ 0 → b ≠ 0 → f i (a * b) = f i a + f i b) → (∀ i, f i (-1) = 0) →
  (∀ i a, a ≠ 0 → a ≠ 1 → f x a * f i (1 - a) = f x (1 - a) * f i a) → s ≠ 0 → s ≠ 1 → f g s * f h (1 - s) ≠ f g (1 - s) * f h s → a ≠ 0 → f x a ≠ 0 → (∀ i, f i (1 - a) = 0) ∨ ∀ i, f i (1 - a) = f i a
def RigidUnitSubgroupStatement : Prop := ∀ (Ω : Type) [Field Ω] (H : Subgroup Ωˣ), -1 ∈ H → (∀ a, a ^ 2 ∈ H → a ∈ H) → (∀ a b : Ωˣ, a ∉ H → a.1 + b.1 = 1 → b ∈ H ∨ b / a ∈ H) → ∃ W, IsGreatestUnitValuation W fun a => ∃ u ∈ H, u.1 = a
def ForAllAutomorphismsWithValuation (T : ∀ (_ : ℕ) (Ω : Type) [Field Ω], (Ω ≃+* Ω) → ValuationSubring Ω → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (g : Ω ≃+* Ω) V, HasFiniteOrbits g → FixesPowerRootsOfUnity l g → T l Ω g V
def IsUnitAwayFromPrime (l : ℕ) {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (a : Ω) : Prop := ∃ N : ℕ, (l : Ω) ^ N * a ∈ V ∧ (l : Ω) ^ N * a⁻¹ ∈ V ∧ a ≠ 0
def RootFixingSubgroupProperties : Prop := ForAllAutomorphismsWithValuation fun l _ _ g _ => ∀ a, (∀ b, IterateFixesPowerRoots l g a → IterateFixesPowerRoots l g b → IterateFixesPowerRoots l g (a / b)) ∧ (∀ m > 0, (IterateFixesPowerRoots l g (a ^ m) ↔ IterateFixesPowerRoots l g a) ∧ (IterateFixesPowerRoots l g^[m] a ↔ IterateFixesPowerRoots l g a)) ∧ (g a = a → IterateFixesPowerRoots l g a → ∀ n b, b ^ l ^ n = a → g b = b) ∧
  (¬ IterateFixesPowerRoots l g a → ∀ N, ∀ m > 0, ∃ n ≥ N, ∃ r > 0, ∃ b, b ^ l ^ n = a ∧ g^[m * r] (b ^ l) = b ^ l ∧ g^[m * r] b ≠ b)
def RootFixingUnitsAwayFromPrime : Prop := ForAllAutomorphismsWithValuation fun l _ _ g W => HoldsOnValuationUnits W (IterateFixesPowerRoots l g) → ∀ a, IsUnitAwayFromPrime l W a → IterateFixesPowerRoots l g a
def RootFixingNearOne : Prop := ForAllAutomorphismsWithValuation fun l _ _ g V => PreservesValuationSubring₂ V g → (∀ y, g (y ^ l) = y ^ l → V.valuation (y ^ l - 1) < V.valuation (l ^ 2) → g y = y) ∧ (V.valuation l = 1 → ∀ u, V.valuation (u - 1) < 1 → IterateFixesPowerRoots l g u)
def T1 : Prop := ForAllAutomorphismsWithValuation fun l _ _ g V => PreservesValuationSubring₂ V g → V.valuation l < 1 → ∀ W, HoldsOnValuationUnits W (IterateFixesPowerRoots l g) → W.valuation l = 1 → ∀ a, IsUnitAwayFromPrime l V a → IterateFixesPowerRoots l g a
def T2 : Prop := ForAllAutomorphismsWithValuation fun l _ _ g V => PreservesValuationSubring₂ V g → V.valuation l < 1 → (∀ a ≠ 0, IsUnitAwayFromPrime l V a) → ∀ W, PreservesValuationSubring₂ W g → W ≠ ⊤ → W.valuation l = 1 → ∀ a, IterateFixesPowerRoots l g a
def ValuationIndependenceStatement : Prop := ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω) (j : ℕ) (t : Fin j → Ω), IsMulIndependentModulo t (fun a => ∃ c, W.valuation a = W.valuation (algebraMap k Ω c)) →
  AlgebraicIndependent k t ∧ ∀ s ∈ W, (∀ c, ¬ W.valuation (s - algebraMap k Ω c) < 1) → AlgebraicIndependent k (Fin.cons s t : Fin (j + 1) → Ω)
structure Fr (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {j : ℕ} (D S : Subgroup G) (y : Fin j → G) : Prop where
  mem : ∀ i, y i ∈ D ∧ IsProLElement₂ l (y i) ∧ (∀ k, Commute (y i) (y k)) ∧ ∀ d ∈ D, d * y i * d⁻¹ ∈ (zpowers (y i)).topologicalClosure
  ind : ∀ i, ∀ m > 0, y i ^ m ∉ (Subgroup.closure (y '' {i}ᶜ)).topologicalClosure
  sub : S ≤ D ∧ S ≤ ⁅D, D⁆.topologicalClosure ∧ IsClosed (S : Set G) ∧ ∀ g ∈ S, IsProLElement₂ l g ∧ ∀ i, Commute g (y i)
  nab : ∃ g ∈ S, ∃ h ∈ S, ¬ Commute g h
def FrameValuationStatement : Prop := ForAllPrimesAndFieldExtensions fun l _ F Ω _ _ _ => ∀ (j : ℕ) (D S : Subgroup (Ω ≃ₐ[F] Ω)) (y : Fin j → Ω ≃ₐ[F] Ω), Fr l D S y → (∀ i, FixesPowerRootsOfUnity l ⇑(y i ^ 2)) ∧ (∀ g ∈ S, FixesPowerRootsOfUnity l g) ∧ (∃ t : Fin j → Ω, IsMulIndependentModulo t fun a => ∀ i, IterateFixesPowerRoots l (y i) a) ∧
  ∃ W, IsGreatestUnitValuation W (fun a => ∀ i, IterateFixesPowerRoots l (y i) a) ∧ (∀ d ∈ D, PreservesValuationSubring₂ W d) ∧ W.valuation l = 1 ∧ ∀ (k : Subfield Ω) [IsAlgClosed k], (∀ g ∈ S, ∀ c ∈ k, g c = c) → ∃ s ∈ W, ∀ c ∈ k, ¬ W.valuation (s - c) < 1
def ValuationTrivialOnAlgebraicNumbers : Prop := ForAllPrimesAndFieldExtensions fun _ _ F Ω _ _ _ => ∀ (j : ℕ) (D : Subgroup (Ω ≃ₐ[F] Ω)) (S : ℕ → _) (y : ℕ → Fin j → Ω ≃ₐ[F] Ω), (∀ q : ℕ, q.Prime → Fr q D (S q) (y q)) →
  ∃ q : ℕ, q.Prime ∧ ∀ W, IsGreatestUnitValuation W (fun a => ∀ i, IterateFixesPowerRoots q (y q i) a) → ∀ c, IsAlgebraic ℤ c → c ∈ W
def PadicValuationGroupStatement : Prop := ForAllPrimesAndFieldExtensions fun p _ F Ω _ _ _ => ∀ [Algebra ℚ_[p] F] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] F Ω] (j : ℕ) (D S : Subgroup (Ω ≃ₐ[F] Ω)) (y : Fin j → Ω ≃ₐ[F] Ω), Fr p D S y →
  (∀ c, IsAlgebraic ℚ_[p] c → ∀ i, IterateFixesPowerRoots p (y i) c) ∧ ((∀ g ∈ S, ∀ c, IsAlgebraic ℚ_[p] c → g c = c) ∨ ∀ W, IsGreatestUnitValuation W (fun a => ∀ i, IterateFixesPowerRoots p (y i) a) → ∀ c, IsAlgebraic ℚ_[p] c → c ∈ W)
def OfA : Prop := (CharactersAreKummer → (RootFixingSubgroupProperties → ProLRootFixingOverClosedSubfield) ∧ ClosedProLSubgroupStatement) ∧ (RootFixingSubgroupProperties → RootFixingUnitsAwayFromPrime ∧ RootFixingNearOne ∧ (RootFixingNearOne → T1 ∧ T2)) ∧ (RootFixingSubgroupProperties → KummerCharacterExists₂ → CharactersAreKummer → CommutingPairRelation → ClosedProLSubgroupStatement → MultiplicativeFamilyIdentity → RigidUnitSubgroupStatement → RootFixingUnitsAwayFromPrime → RootFixingNearOne → FrameValuationStatement) ∧ (RootFixingSubgroupProperties → FrameValuationStatement → T1 → ValuationTrivialOnAlgebraicNumbers) ∧ (RootFixingSubgroupProperties → FrameValuationStatement → ProLRootFixingOverClosedSubfield → T1 → T2 → PadicValuationGroupStatement)
end ProPGrothendieck.Birational₂
