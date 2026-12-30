import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section ext
variable {F : Type} [Group F] {A : Type} [AddCommGroup A]

def twistedMul₂ (β : F → F → A) (x y : F × A) : F × A := (x.1 * y.1, x.2 + y.2 + β x.1 y.1)

def twistedInv (β : F → F → A) (x : F × A) : F × A := (x.1⁻¹, -x.2 - β x.1 x.1⁻¹)

def liftCommutator (β : F → F → A) (x y : F) : F × A :=
  twistedMul₂ β (twistedMul₂ β (twistedMul₂ β (x, 0) (y, 0)) (twistedInv β (x, 0))) (twistedInv β (y, 0))

def relatorCentralPart (β : F → F → A) {g : ℕ} (a b : Fin g → F) : A :=
  ((List.ofFn fun i => liftCommutator β (a i) (b i)).foldr (twistedMul₂ β) (1, 0)).2

def IsNormalisedLocConstTwoCocycle [TopologicalSpace F] (β : F → F → A) : Prop :=
  IsLocallyConstant (fun q : F × F => β q.1 q.2) ∧ (∀ x, β 1 x = 0) ∧ (∀ x, β x 1 = 0) ∧
    ∀ x y z, β x y + β (x * y) z = β y z + β x (y * z)

def IsLocConstHomZMod (n : ℕ) [TopologicalSpace F] (G : Subgroup F) (h : F → ZMod n) : Prop :=
  IsLocallyConstant (fun x : G => h x) ∧ ∀ x ∈ G, ∀ y ∈ G, h (x * y) = h x + h y
end ext

section tree
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
def TreeExactZMod (n : ℕ) (V : Type) [TopologicalSpace V] (o t : procyclicCosetSpace c → V) : Prop :=
  (∀ f : LocallyConstant V (ZMod n), (∀ e, f (t e) = f (o e)) → ∃ s, ∀ v, f v = s) ∧
  ∀ h : LocallyConstant (procyclicCosetSpace c) (ZMod n), ∃ f : LocallyConstant V (ZMod n), ∀ e, f (t e) - f (o e) = h e
end tree

def TreeExactModPPow : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V] [MulAction F V] (o t : procyclicCosetSpace c → V),
    isProfiniteTreeModP p c V o t → ∀ m : ℕ, TreeExactZMod c (p ^ m) V o t

def CoboundaryOfRelatorCentralPartZero : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ProP p F →
    SurfSys p ⊤ g a b → ∀ (n m : ℕ), n = p ^ m → ∀ β : F → F → ZMod n, IsNormalisedLocConstTwoCocycle β →
    relatorCentralPart β (fun i => (a i : F)) (fun i => (b i : F)) = 0 →
    ∃ κ : F → ZMod n, IsLocallyConstant κ ∧ ∀ x y, β x y = κ x + κ y - κ (x * y)

def ProcyclicCharacterExtension : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ProP p F →
    SurfSys p ⊤ g a b → ∀ c : F, c ≠ 1 → ∀ m : ℕ, ∃ (T χ : F → ZMod (p ^ m)) (U : Subgroup F),
      IsOpen (U : Set F) ∧ (∀ x, ∀ u ∈ U, T (u * x) = T x) ∧ χ c = 1 ∧ ∀ x, ∀ y ∈ Cyc c, T (x * y) = T x + χ y

def StabilizerHomsGlue : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (R : ℕ) (r : Fin R → V),
    (∀ w, ∃ ω, ∃ x : F, x • r ω = w) → (∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') →
    ∀ (n : ℕ) (h : Fin R → F → ZMod n), (∀ ω, IsLocConstHomZMod n (stabilizer F (r ω)) (h ω)) →
    ∃ Ψ : F → LocallyConstant V (ZMod n), (∀ g g' v, Ψ (g * g') v = Ψ g v + Ψ g' (g⁻¹ • v)) ∧
      (∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∀ g, ∀ u ∈ U, Ψ (g * u) = Ψ g) ∧
      ∀ ω, ∀ y ∈ stabilizer F (r ω), Ψ y (r ω) = h ω y
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
