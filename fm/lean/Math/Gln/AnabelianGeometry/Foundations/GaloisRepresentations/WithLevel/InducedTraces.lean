import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.InertiaAverages

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def twMap {G : Type} [Group G] (N N' : Subgroup G) [N.Normal] [N'.Normal] (h : N' ≤ N) :
    G ⧸ N' →* G ⧸ N :=
  QuotientGroup.map N' N (MonoidHom.id G) (fun _ hx => h hx)

abbrev twC {G : Type} [Group G] (N N' : Subgroup G) [N.Normal] [N'.Normal] (h : N' ≤ N)
    (C : Subgroup (G ⧸ N)) : Subgroup (G ⧸ N') :=
  C.comap (twMap N N' h)

def etBar {G E : Type} [Group G] [CommGroup E] (N' : Subgroup G) [N'.Normal] (et : G →* E)
    (he : N' ≤ et.ker) : G ⧸ N' →* E :=
  QuotientGroup.lift N' et he

def twXi {G E : Type} [Group G] [CommGroup E] (N N' : Subgroup G) [N.Normal] [N'.Normal]
    (h : N' ≤ N) (C : Subgroup (G ⧸ N)) (η : C →* E) (et : G →* E) (he : N' ≤ et.ker) :
    twC N N' h C →* E :=
  η.comp ((twMap N N' h).subgroupComap C) * (etBar N' et he).comp (twC N N' h C).subtype

def TwI : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] (N N' : Subgroup G) [N.Normal] [N'.Normal]
    (h : N' ≤ N) [Fintype (G ⧸ N)] [Fintype (G ⧸ N')] (C : Subgroup (G ⧸ N))
    (η : C →* (PadicAlgCl l)ˣ) (et : G →* (PadicAlgCl l)ˣ) (he : N' ≤ et.ker) (t : G),
    indFun C η (QuotientGroup.mk' N t) * (et t : PadicAlgCl l) =
      indFun (twC N N' h C) (twXi N N' h C η et he) (QuotientGroup.mk' N' t)

def EtOrd : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (et : HE.GK K →* (PadicAlgCl l)ˣ), GalOf pi M ch et → ∀ g, et g ^ orderOf ch = 1

def InducedCharacterTraces : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (F : Finset (B.HPlace ka K)) (N' : Subgroup (HE.GK K)) [N'.Normal],
    IsOpen (N' : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ F, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → i ∈ N') →
    ∀ [Fintype (HE.GK K ⧸ N')] (C : Subgroup (HE.GK K ⧸ N')),
  ∃ (J : Type) (_ : Fintype J) (x : J → B.HPlace ka K) (a : J → HE.GK K ⧸ N') (r : ℕ) (c0 : ℤ)
    (u0 : PadicAlgCl l) (n : J → (C →* (PadicAlgCl l)ˣ) → ℤ)
    (s : J → (C →* (PadicAlgCl l)ˣ) → PadicAlgCl l),
    (∀ j, x j ∈ F) ∧ 0 < r ∧ r ∣ C.index ∧ ‖u0‖ = 1 ∧ (∀ j xi, ‖s j xi‖ = 1) ∧
    (∀ j (xi xi' : C →* (PadicAlgCl l)ˣ),
      (∀ c : C, (c : HE.GK K ⧸ N') ∈ (inQ N' (x j)).map (MulAut.conj (a j)).toMonoidHom →
        xi c = xi' c) → n j xi = n j xi' ∧ s j xi = s j xi') ∧
    ∀ xi : C →* (PadicAlgCl l)ˣ,
      (∃ xi' xip : C →* (PadicAlgCl l)ˣ, xi = xi' * xip ∧
        (∃ e : ℕ, 0 < e ∧ ¬ p ∣ e ∧ xi' ^ e = 1) ∧
        ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ c : C,
          (c : HE.GK K ⧸ N') ∈ (inG w).map (QuotientGroup.mk' N') → xip c = 1) →
    ∃ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m → traceWithInertiaAverages pi F N' (indFun C xi) m = ps Bm m - ps Bp m ∧
        traceWithInertiaAverages pi F N' (fun h => indFun C xi h⁻¹) m =
          ps (Bm.map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
            ps (Bp.map fun b => (Nat.card ka : PadicAlgCl l) / b) m) ∧
      (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧
      (∀ k : ℕ, 0 < k → xi ^ k = 1 → ∀ b ∈ Bm, b ^ (r * k) = 1 ∨
        b ^ (r * k) = (Nat.card ka : PadicAlgCl l) ^ (r * k)) ∧
      (Bp.card : ℤ) - Bm.card = c0 + ∑ j, n j xi ∧
      ∃ k : ℕ, 0 < k ∧ (Bp.prod / (Bm.prod * u0 * ∏ j, s j xi)) ^ k = 1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
