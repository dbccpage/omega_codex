import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.NoncommutativePowerSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField NoncommPowerSeries
def ForallProPGroups (p : ℕ) (T : ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Prop) : Prop :=
  ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T Q
def PW : Prop := ∀ (p : ℕ) [Fact p.Prime], ForallProPGroups p fun Q _ _ _ => ∃ pw : Q → ℤ_[p] → Q, Continuous (Function.uncurry pw) ∧ (∀ y u w, IsPadicPower₅ p y u w ↔ w = pw y u) ∧
  ∀ y, Set.range (pw y) = (Subgroup.zpowers y).topologicalClosure ∧ (∀ m : ℤ, pw y m = y ^ m) ∧ ∀ a b, pw y (a + b) = pw y a * pw y b ∧ pw y (a * b) = pw (pw y a) b
def MarksGenerate : Prop := ForallMarkedGroups fun p _ Q _ _ _ n x => (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
  ForallProPGroups p fun G _ _ _ => ∀ ξ : Fin n → G, (List.ofFn ξ).prod = 1 → ∃! t : Q →* G, Continuous t ∧ t ∘ x = ξ
def NoncommPowerSeriesSubstitution : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), (∀ g : Fin n → NoncommPowerSeries p n, (∀ i, g i ∈ J p n 1) → ∃ S : NoncommPowerSeries p n →ₐ[ℤ_[p]] NoncommPowerSeries p n, Continuous S ∧ (∀ i, S (X i) = g i) ∧
    (∀ j, ∀ f ∈ J p n j, S f ∈ J p n j) ∧ ∀ la : ℤ_[p], (∀ i, g i - la • X i ∈ J p n 2) → ∀ j, ∀ f ∈ J p n j, S f - la ^ j • f ∈ J p n (j + 1)) ∧
  (∀ (B : Type) [Ring B] [Algebra ℤ_[p] B] (b : Fin n → B) (N : ℕ), (∀ w : List (Fin n), w.length = N → (w.map b).prod = 0) →
    ∃ ev : NoncommPowerSeries p n →ₐ[ℤ_[p]] B, (∀ i, ev (X i) = b i) ∧ ∀ f ∈ J p n N, ev f = 0) ∧ ∀ f : NoncommPowerSeries p n, f [] = 1 → IsUnit f
def CommutatorWithGenerator : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (i : Fin n) (j : ℕ), (∀ f ∈ J p n j, f * X i - X i * f ∈ J p n (j + 2) → ∃ c : ℤ_[p], f - c • X i ^ j ∈ J p n (j + 1)) ∧
  ∀ c : ℤ_[p], c ≠ 0 → ∀ w ∈ J p n (j + 1), ∀ f ∈ J p n j, c • w - (f * X i - X i * f) ∈ J p n (j + 2) → ∃ g ∈ J p n j, w - (g * X i - X i * g) ∈ J p n (j + 2)
def IsMagnusEmbeddingFamily (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} (x : Fin n → Q) (μ : Fin n → Q →* NoncommPowerSeries p n) : Prop := ∀ o, Continuous (μ o) ∧ Function.Injective (μ o) ∧
  (∀ q, μ o q [] = 1) ∧ (∀ i ≠ o, μ o (x i) = 1 + X i) ∧ (∀ q w, o ∈ w → μ o q w = 0) ∧ (∀ i, ∃ l, IsMarkDifferenceCharacter p x i o l ∧ ∀ q, μ o q [i] = (l q).toAdd) ∧
  (∀ o' (c : Q →* Q), Continuous c → ∃ S : NoncommPowerSeries p n →ₐ[ℤ_[p]] NoncommPowerSeries p n, Continuous S ∧ (∀ q, S (μ o q) = μ o' (c q)) ∧ ∀ j, ∀ f ∈ J p n j, S f ∈ J p n j) ∧
  (∀ c la, PreservesMarks p x c la → ∃ S : NoncommPowerSeries p n →ₐ[ℤ_[p]] NoncommPowerSeries p n, Continuous S ∧ (∀ q, S (μ o q) = μ o (c q)) ∧ ∀ j, ∀ f ∈ J p n j, S f - la ^ j • f ∈ J p n (j + 1)) ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t : Q →* P, IsLocallyConstant t →
    ∃ (ev : NoncommPowerSeries p n →+* MonoidAlgebra (ZMod p) P) (N : ℕ), (∀ q, ev (μ o q) = MonoidAlgebra.single (t q) 1) ∧ ∀ f ∈ J p n N, ev f = 0
def MagnusEmbeddingsExist : Prop := ForallMarkedGroups fun p _ _ _ _ _ _ x => ∃ μ, IsMagnusEmbeddingFamily p x μ
def MarkCentralizersAndCentre : Prop := ForallMarkedGroups fun p _ Q _ _ _ _ x => (∀ i la w z, la ≠ 0 → IsPadicPower₅ p (x i) la w → z * w = w * z → ∃ t, IsPadicPower₅ p (x i) t z) ∧ ∀ z : Q, (∀ y, z * y = y * z) → z = 1
def M1 : Prop := ForallMarkedGroups fun p _ Q _ _ _ _ x => ∀ c : MulAut Q, PreservesMarks p x c 1 → (∀ i i' j k, MarkIndicesDistinct i i' j k → ka p x i i' j k c = 0) →
  ∃ (q : Q) (u : _), ConjugatesMarksToPowers p x (MulAut.conj q * c :) 1 u ∧ ∀ i j k l, IsMarkDifferenceCharacter p x j k l → l (u i) = 1
def MovesRootsByKummerValue (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] (ζ : ℕ → Ω) (t : ℤ_[p]) (s : Ω → Ω) (f : Ω) : Prop := ∀ m r, r ^ p ^ m = f → s r = ζ m ^ (PadicInt.toZModPow m t).val * r
def CompatibleRootsOfUnityExist₃ : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ], (∃ ζ : ℕ → κ, IsCompatiblePrimitiveRootSystem₄ p ζ) ∧ ∀ ζ : ℕ → κ, IsCompatiblePrimitiveRootSystem₄ p ζ →
  (∀ m, ζ m ^ (PadicInt.toZModPow m (1 : ℤ_[p])).val = ζ m) ∧
  (∀ m (a b : ℤ_[p]), ζ m ^ (PadicInt.toZModPow m (a + b)).val = ζ m ^ (PadicInt.toZModPow m a).val * ζ m ^ (PadicInt.toZModPow m b).val ∧
    ζ m ^ (PadicInt.toZModPow m (a * b)).val = (ζ m ^ (PadicInt.toZModPow m a).val) ^ (PadicInt.toZModPow m b).val) ∧
  (∀ ξ : ℕ → κ, ξ 0 = 1 → (∀ m, ξ (m + 1) ^ p = ξ m) → ∃! t : ℤ_[p], ∀ m, ξ m = ζ m ^ (PadicInt.toZModPow m t).val) ∧
  (∀ t : ℤ_[p], IsCompatiblePrimitiveRootSystem₄ p (fun m => ζ m ^ (PadicInt.toZModPow m t).val) ↔ IsUnit t) ∧
  ∀ (k : Type) [Field k] [Algebra k κ] (σ : κ ≃ₐ[k] κ) m, σ (ζ m) = ζ m ^ (PadicInt.toZModPow m (ck p σ)).val
def KummerCharactersInertiaOnLine : Prop := ∀ (p : ℕ) [Fact p.Prime] (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (M : IntermediateField k Ω) [Algebra.IsAlgebraic M Ω] (z : M) (ζ : ℕ → Ω),
  k⟮z.1⟯ = M → Transcendental k z → IsCompatiblePrimitiveRootSystem₄ p ζ → (∀ f : Ω, f ≠ 0 → (∀ s : Ge M, s.1 f = f) → ∃ l : Ge M →* Multiplicative ℤ_[p], Continuous l ∧ (∀ s t, MovesRootsByKummerValue p ζ t s.1 f ↔ t = (l s).toAdd) ∧
    ∀ V, IsPlaceTrivialOnConstants k V → V.valuation f = 1 → ∀ s : Ge M, FinitelyGeneratedFields.In V s.1 → l s = 1) ∧
  (∀ V, IsPlaceTrivialOnConstants k V → (∀ y ∈ V, ∃ c, IsAlgebraic k c ∧ V.valuation (y - c) < 1) ∧ ∀ s : Ge M, (∀ y, s.1 y ∈ V ↔ y ∈ V) ↔ FinitelyGeneratedFields.In V s.1) ∧
  ∀ a : Ω, IsAlgebraic k a → (∃ V, IsPlaceTrivialOnConstants k V ∧ V.valuation (z - a) < 1) ∧ ∀ V, IsPlaceTrivialOnConstants k V → V.valuation (z - a) < 1 →
    (∀ V', IsPlaceTrivialOnConstants k V' → V'.valuation (z - a) < 1 → ∃ g : Ge M, ∀ y, g.1 y ∈ V' ↔ y ∈ V) ∧ (∀ t, ∃ s : Ge M, FinitelyGeneratedFields.In V s.1 ∧ MovesRootsByKummerValue p ζ t s.1 (z - a)) ∧
    ForallProPGroups p fun Q _ _ _ => ∀ h : Ge M →* Q, Continuous h → ∀ (s s' : Ge M) t, FinitelyGeneratedFields.In V s.1 → FinitelyGeneratedFields.In V s'.1 → MovesRootsByKummerValue p ζ 1 s.1 (z - a) → MovesRootsByKummerValue p ζ t s'.1 (z - a) → IsPadicPower₅ p (h s) t (h s')
end ProPGrothendieck.MarkedLine
