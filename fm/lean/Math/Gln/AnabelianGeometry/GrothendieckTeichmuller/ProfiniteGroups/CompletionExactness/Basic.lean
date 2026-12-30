import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

class abbrev IsProfiniteGroup (P : Type) [Group P] [TopologicalSpace P] : Prop :=
  IsTopologicalGroup P, CompactSpace P, TotallyDisconnectedSpace P

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
def cl (S : Set P) : Subgroup P := (Subgroup.closure S).topologicalClosure
def dr (H : Subgroup P) : Subgroup P := (⁅H, H⁆).topologicalClosure
def ncl (H : Subgroup P) (S : Set P) : Subgroup P := cl {y | ∃ h ∈ H, ∃ s ∈ S, y = h * s * h⁻¹}
def fr {ι : Type} (x : ι → P) : Hat (FreeGroup ι) →ₜ* P := Hat.lift (FreeGroup.lift x)
def Free {ι : Type} (x : ι → P) : Prop := Function.Injective (fr x)
def OpenIn (U H : Subgroup P) : Prop := U ≤ H ∧ ∃ N : OpenNormalSubgroup P, H ⊓ N.toSubgroup ≤ U
end
def zi (n : ℤ) : ProfiniteInt₃ := Hat.of (Multiplicative.ofAdd n)
def Hat.map {G H : Type} [Group G] [Group H] (f : G →* H) : Hat G →ₜ* Hat H :=
  Hat.lift (Hat.of.comp f)
def seg {P : Type} [Group P] (x : ℕ → P) (a b : ℕ) : P := ((List.range' a (b - a)).map x).prod

namespace P1
def ProfiniteExtensionStatement : Prop := ∀ (G P : Type) [Group G] [Group P] [TopologicalSpace P] [IsProfiniteGroup P],
  (∀ f g : Hat G →ₜ* P, (∀ x, f (Hat.of x) = g (Hat.of x)) → f = g) ∧
  ∀ f : G →* P, Set.range (Hat.lift f) = cl (Set.range f)
def ProfiniteClosureFacts : Prop := ∀ (P Q : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q],
  (∀ (f : P →ₜ* Q) (S : Set P), f '' cl S = cl (f '' S)) ∧
  (∀ (f : P →ₜ* Q) (H : Subgroup P), IsClosed (H : Set P) →
    f '' dr H = dr (H.map f.toMonoidHom)) ∧
  (∀ (f g : P →ₜ* Q) (S : Set P) (c : Q), (∀ s ∈ S, f s = c * g s * c⁻¹) →
    ∀ s ∈ cl S, f s = c * g s * c⁻¹) ∧
  (∀ (S : Set P) (p : P), p ∈ closure S ↔
    ∀ N : OpenNormalSubgroup P, ∃ s ∈ S, s⁻¹ * p ∈ N) ∧
  (∀ (S : Set P) (c : P), (∀ s ∈ S, Commute c s) → ∀ s ∈ cl S, Commute c s) ∧
  (∀ U H : Subgroup P, IsClosed (H : Set P) → OpenIn U H →
    IsClosed (U : Set P) ∧ U.relIndex H ≠ 0) ∧
  ∀ U H : Subgroup P, IsClosed (U : Set P) → U ≤ H → U.relIndex H ≠ 0 → OpenIn U H
def ProfiniteQuotientStatement : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (N : Subgroup P) [N.Normal],
  IsClosed (N : Set P) → IsProfiniteGroup (P ⧸ N)
def ClosedSubgroupIsGraph : Prop := ∀ (P Q : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (Γ : Subgroup (P × Q)), IsClosed (Γ : Set (P × Q)) →
  (∀ q, (1, q) ∈ Γ → q = 1) →
  ∃ f : Γ.map (MonoidHom.fst P Q) →ₜ* Q, ∀ p q, (p.1, q) ∈ Γ ↔ f p = q
def MapsDifferByCentraliser : Prop := ∀ (H Q : Type) [Group H] [Group Q] (f g : H →* Q) (R : Set H) (h : H),
  (∀ r ∈ R, h * r * h⁻¹ ∈ R) → (∀ r ∈ R, f r = g r) → ∀ r ∈ R, Commute ((g h)⁻¹ * f h) (g r)
def FiniteIndexOpenSubgroups : Prop := ∀ (G : Type) [Group G],
  (∀ H : Subgroup G, H.FiniteIndex → IsOpen (cl (Hat.of '' (H : Set G)) : Set (Hat G)) ∧
    (cl (Hat.of '' (H : Set G))).comap Hat.of = H ∧ (cl (Hat.of '' (H : Set G))).index = H.index ∧
    (H.Normal → (cl (Hat.of '' (H : Set G))).Normal)) ∧
  ∀ U : Subgroup (Hat G), IsOpen (U : Set (Hat G)) →
    (U.comap Hat.of).FiniteIndex ∧ U = cl (Hat.of '' (U.comap Hat.of : Set G))
def RightExactCompletion : Prop := ∀ (G H : Type) [Group G] [Group H] (f : G →* H), Function.Surjective f →
  Function.Surjective (Hat.map f) ∧ (Hat.map f).toMonoidHom.ker = cl (Hat.of '' (f.ker : Set G))
def CompletionInjectivityTest : Prop := ∀ (G P : Type) [Group G] [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (f : G →* P),
  Function.Injective (Hat.lift f) ↔ ∀ H : Subgroup G, H.Normal → H.FiniteIndex →
    ∃ N : OpenNormalSubgroup P, N.toSubgroup.comap f ≤ H
def CompletionLeftExact : Prop := ∀ (K G : Type) [Group K] [Group G] (f : K →* G), Function.Injective f →
  (f.range.FiniteIndex ∨ (∃ r : G →* K, ∀ k, r (f k) = k) ∨
    (Group.FG K ∧ f.range.Normal ∧ ((∃ C : Subgroup G, f.range.IsComplement' C) ∨
      Subgroup.center (Hat K) = ⊥))) → Function.Injective (Hat.map f)
def HopfianCofinalOpenSubgroups : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (S : Set P), S.Finite →
  cl S = ⊤ → (∃ U : ℕ → OpenNormalSubgroup P, Antitone U ∧ (∀ N, ∃ n, U n ≤ N) ∧
    ∀ (f : P →ₜ* P) n, ∀ p ∈ U n, f p ∈ U n) ∧
  ∀ f : P →ₜ* P, Function.Surjective f → Function.Injective f
def HopfianInAmbient : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (S : Set P), S.Finite →
  (∀ f : P →ₜ* P, f '' cl S = cl S → Set.InjOn f (cl S)) ∧
  ∀ U, OpenIn U (cl S) → ∃ T : Set P, T.Finite ∧ U = cl T
def ProfinitePowerFacts : Prop := ∀ (P Q : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (g : P),
  (∀ n : ℤ, zp g (zi n) = g ^ n) ∧ (∀ m n, zp g (m * n) = zp g m * zp g n) ∧
  (∀ (f : P →ₜ* Q) m, f (zp g m) = zp (f g) m ∧ f (lp g m) = lp (f g) m) ∧
  (∀ c m, zp (c * g * c⁻¹) m = c * zp g m * c⁻¹) ∧ (∀ m, zp g⁻¹ m = (zp g m)⁻¹) ∧
  (∀ h m, Commute g h → zp (g * h) m = zp g m * zp h m) ∧
  (∀ m n : ProfiniteInt₃, zp (zp g m) n = zp g (zp m n)) ∧ Set.range (zp g) = cl {g} ∧
  (∀ m, lp g m = zp g (lp (zi 1) m)) ∧ Continuous fun x : P × ProfiniteInt₃ => zp x.1 x.2
def IsTwoMulAddOneUnit (m : ProfiniteInt₃) : Prop := ∃ k : ProfiniteInt₃, lp k m = zi 1
def ProfiniteIntegerProduct : Prop := (∀ m n : ProfiniteInt₃, m * n = n * m) ∧ (∀ m n : ProfiniteInt₃, zp m n = zp n m) ∧
  (∀ m, zp (zi 1) m = m) ∧ Function.Injective zi ∧
  (∀ (m : ProfiniteInt₃) (k : ℕ), 0 < k → m ^ k = 1 → m = 1) ∧
  (∀ (m : ProfiniteInt₃) (k : ℕ) (n : ℤ), 0 < k → m ^ k = zi n → (k : ℤ) ∣ n) ∧
  ∃ r : ∀ k : ℕ+, ProfiniteInt₃ → ZMod k, (∀ k, IsLocallyConstant (r k)) ∧ (∀ k n, r k (zi n) = n) ∧
    (∀ k m n, r k (m * n) = r k m + r k n ∧ r k (zp m n) = r k m * r k n) ∧
    (∀ m n, (∀ k, r k m = r k n) → m = n) ∧ (∀ k m, r k m = 0 ↔ ∃ n, m = n ^ (k : ℕ)) ∧
    (∀ m, IsTwoMulAddOneUnit m ↔ ∀ k, IsUnit (2 * r k m + 1)) ∧
    ∀ c : ∀ k : ℕ+, ZMod k, (∀ (k l : ℕ+) (h : (k : ℕ) ∣ l), ZMod.castHom h _ (c l) = c k) →
      ∃ m, ∀ k, r k m = c k
def CompletionFact : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (m : ProfiniteInt₃), IsTwoMulAddOneUnit m →
  Function.Bijective (fun g : P => lp g m) ∧ ∀ g : P, cl {lp g m} = cl {g}
structure All : Prop where
  ext : ProfiniteExtensionStatement
  cl : ProfiniteClosureFacts
  quo : ProfiniteQuotientStatement
  gr : ClosedSubgroupIsGraph
  un : MapsDifferByCentraliser
  opn : FiniteIndexOpenSubgroups
  auxiliaryDatum : RightExactCompletion
  inj : CompletionInjectivityTest
  lex : CompletionLeftExact
  hopf : HopfianCofinalOpenSubgroups
  hopf' : HopfianInAmbient
  zp : ProfinitePowerFacts
  zh : ProfiniteIntegerProduct
  uni : CompletionFact
end P1
end PadicSections.GrothendieckTeichmullerTheory
end
