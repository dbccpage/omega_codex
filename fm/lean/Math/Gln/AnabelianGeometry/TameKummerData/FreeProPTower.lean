import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Index

namespace TameKummerData

noncomputable section

def NoncommPadicPowerSeries (p : ℕ) [Fact p.Prime] (ι : Type) : Type := List ι → ℤ_[p]

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}

def one : NoncommPadicPowerSeries p ι := fun w => if w = [] then 1 else 0
def var [DecidableEq ι] (c : ι) : NoncommPadicPowerSeries p ι := fun w => if w = [c] then 1 else 0
def add (f g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => f w + g w
def neg (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => - f w
def smul (a : ℤ_[p]) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => a * f w
def mul (f g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι :=
  fun w => ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i)
def npow (f : NoncommPadicPowerSeries p ι) : ℕ → NoncommPadicPowerSeries p ι
  | 0 => one
  | n + 1 => mul (npow f n) f
def aug (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => if w = [] then 0 else f w
def inv (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι :=
  fun w => ∑ n ∈ Finset.range (w.length + 1), npow (neg (aug f)) n w
def padicIntPow (g : NoncommPadicPowerSeries p ι) (a : ℤ_[p]) : NoncommPadicPowerSeries p ι :=
  fun w => ∑ n ∈ Finset.range (w.length + 1), Ring.choose a n * npow (aug g) n w
def conj (b g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := mul (inv b) (mul g b)
def prodL : List (NoncommPadicPowerSeries p ι) → NoncommPadicPowerSeries p ι
  | [] => one
  | f :: l => mul f (prodL l)
def gen [DecidableEq ι] (c : ι) : NoncommPadicPowerSeries p ι := add one (var c)
def magnus [DecidableEq ι] (w : FreeGroup ι) : NoncommPadicPowerSeries p ι :=
  prodL (w.toWord.map fun cb => if cb.2 then gen cb.1 else inv (gen cb.1))
def F (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] : Set (NoncommPadicPowerSeries p ι) :=
  {g | ∀ N k : ℕ, ∃ w : FreeGroup ι, ∀ u : List ι, u.length ≤ N →
    (p : ℤ_[p]) ^ k ∣ g u - magnus w u}
def gam (p : ℕ) [Fact p.Prime] (ι : Type) [DecidableEq ι] (j : ℕ) : Set (NoncommPadicPowerSeries p ι) :=
  {g | g ∈ F p ι ∧ ∀ u : List ι, u ≠ [] → u.length < j → g u = 0}
def subst [Fintype ι] (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p κ :=
  fun w => ∑ l ∈ Finset.range (w.length + 1), ∑ v : Fin l → ι,
    f (List.ofFn v) * prodL (List.ofFn fun i => aug (img (v i))) w

end NoncommPadicPowerSeries

open NoncommPadicPowerSeries

structure S6Cusps where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  ord : List ι

attribute [instance] S6Cusps.fin S6Cusps.dec

namespace S6Cusps

variable {p : ℕ} [Fact p.Prime] (C : S6Cusps)

def Valid : Prop := C.ord.Nodup ∧ ∀ c, c ∈ C.ord

def xoo (p : ℕ) [Fact p.Prime] : NoncommPadicPowerSeries p C.ι := inv (prodL (C.ord.map gen))

abbrev End' (p : ℕ) [Fact p.Prime] := NoncommPadicPowerSeries p C.ι → NoncommPadicPowerSeries p C.ι

def aut (b : C.ι → NoncommPadicPowerSeries p C.ι) : C.End' p := subst (fun c => conj (b c) (gen c))

def AA (p : ℕ) [Fact p.Prime] : Set (C.End' p) :=
  {α | ∃ b : C.ι → NoncommPadicPowerSeries p C.ι, (∀ c, b c ∈ F p C.ι) ∧ α = C.aut b ∧ α (C.xoo p) = C.xoo p}

def AAj (p : ℕ) [Fact p.Prime] (j : ℕ) : Set (C.End' p) :=
  {α | ∃ b : C.ι → NoncommPadicPowerSeries p C.ι, (∀ c, b c ∈ F p C.ι) ∧ α = C.aut b ∧ α (C.xoo p) = C.xoo p ∧
    ∀ c, ∃ z ∈ F p C.ι, mul z (gen c) = mul (gen c) z ∧ mul (inv z) (b c) ∈ gam p C.ι j}

variable {G : Type} [Group G]

def Marked (chi : G →* ℤ_[p]ˣ) (H : Subgroup G) (ρ : G → C.End' p) : Prop :=
  ρ 1 = id ∧
  (∀ si ∈ H, ∀ ta ∈ H, ρ (si * ta) = ρ si ∘ ρ ta) ∧
  (∀ si ∈ H, ρ si = subst (fun c => ρ si (gen c))) ∧
  (∀ si ∈ H, ρ si (C.xoo p) = padicIntPow (C.xoo p) (chi si : ℤ_[p])) ∧
  (∀ si ∈ H, ∀ c, ∃ a ∈ F p C.ι, ρ si (gen c) = conj a (padicIntPow (gen c) (chi si : ℤ_[p])))

def Matched (H : Subgroup G) (ρ ρ0 : G → C.End' p) : Prop :=
  ∃ α ∈ C.AA p, ∀ si ∈ H, ∃ β ∈ C.AAj p 2, ∀ g ∈ F p C.ι, α (ρ si g) = β (ρ0 si (α g))

def towerC (p : ℕ) (c : C.ι) (k : ℕ) : S6Cusps where
  ι := Option (Fin (p ^ k) × {d : C.ι // d ≠ c})
  ord := none :: (List.finRange (p ^ k)).flatMap fun i =>
    (C.ord.filterMap fun d => if h : d = c then none else some ⟨d, h⟩).map fun d => some (i, d)

def towerSchreierGenerator (c : C.ι) (k : ℕ) (q : Fin (p ^ k) × {d : C.ι // d ≠ c}) : NoncommPadicPowerSeries p C.ι :=
  mul (npow (C.xoo p) q.1) (mul (gen q.2.1) (inv (npow (C.xoo p) q.1)))

def towerImg (c : C.ι) (k : ℕ) : (C.towerC p c k).ι → NoncommPadicPowerSeries p C.ι
  | none => inv (mul (prodL (((C.towerC p c k).ord.filterMap id).map (C.towerSchreierGenerator c k)))
      (npow (C.xoo p) (p ^ k)))
  | some q => C.towerSchreierGenerator c k q

def towerEmb (c : C.ι) (k : ℕ) : NoncommPadicPowerSeries p (C.towerC p c k).ι → NoncommPadicPowerSeries p C.ι :=
  subst (C.towerImg c k)

end S6Cusps


def S6Class (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Type 1 :=
  (C : S6Cusps) → Subgroup G → (G → C.End' p) → (G → C.End' p) → Prop

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

def S6ChiInf (chi : G →* ℤ_[p]ˣ) : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → (chi '' (H : Set G)).Infinite

def S6Close (C : S6Cusps) (H : Subgroup G) (ρ ρ0 : G → C.End' p) : Prop :=
  ∀ si ∈ H, ∃ β ∈ C.AAj p 2, ∀ g ∈ F p C.ι, ρ si g = β (ρ0 si g)

def IsClosedMarkedActionPairClass (chi : G →* ℤ_[p]ˣ) (TT : S6Class p G) : Prop :=
  (∀ C H ρ ρ0, TT C H ρ ρ0 → C.Valid ∧ H.FiniteIndex ∧ C.Marked chi H ρ ∧
      C.Marked chi H ρ0 ∧ C.Matched H ρ ρ0) ∧
  (∀ C H ρ ρ0, TT C H ρ ρ0 → ∀ α ∈ C.AA p, ∀ ρ1 : G → C.End' p, C.Marked chi H ρ1 →
      (∀ si ∈ H, ∀ g ∈ F p C.ι, ρ1 si (α g) = α (ρ si g)) → TT C H ρ1 ρ0) ∧
  (∀ C H ρ ρ0, TT C H ρ ρ0 → S6Close C H ρ ρ0 →
      ∀ (c : C.ι) (k : ℕ) (H' : Subgroup G), H' ≤ H → H'.FiniteIndex →
      (∀ si ∈ H', (p : ℤ_[p]) ^ k ∣ (chi si : ℤ_[p]) - 1) →
      ∀ ρ' ρ0' : G → (C.towerC p c k).End' p,
      (C.towerC p c k).Marked chi H' ρ' → (C.towerC p c k).Marked chi H' ρ0' →
      (∀ si ∈ H', ∀ g ∈ F p (C.towerC p c k).ι,
        C.towerEmb c k (ρ' si g) = ρ si (C.towerEmb c k g)) →
      (∀ si ∈ H', ∀ g ∈ F p (C.towerC p c k).ι,
        C.towerEmb c k (ρ0' si g) = ρ0 si (C.towerEmb c k g)) →
      TT (C.towerC p c k) H' ρ' ρ0')

def S6Claim (N : ℕ) (TT : S6Class p G) : Prop :=
  ∀ C H ρ ρ0, TT C H ρ ρ0 → ∃ α ∈ C.AA p, ∀ si ∈ H, ∃ β ∈ C.AAj p (N + 1),
    ∀ g ∈ F p C.ι, α (ρ si g) = β (ρ0 si (α g))

def Block6b : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ), S6ChiInf chi →
    ∀ (C : S6Cusps) (H : Subgroup G) (ρ ρ0 : G → C.End' p), C.Valid → H.FiniteIndex →
      C.Marked chi H ρ → C.Marked chi H ρ0 → ∀ (j : ℕ) (α α' : C.End' p),
      α ∈ C.AA p → α' ∈ C.AA p →
      (∀ si ∈ H, ∃ β ∈ C.AAj p j, ∀ g ∈ F p C.ι, α (ρ si g) = β (ρ0 si (α g))) →
      (∀ si ∈ H, ∃ β ∈ C.AAj p j, ∀ g ∈ F p C.ι, α' (ρ si g) = β (ρ0 si (α' g))) →
      ∃ β ∈ C.AAj p j, ∀ g ∈ F p C.ι, α' g = β (α g)

def Block6c : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ) (TT : S6Class p G),
    IsClosedMarkedActionPairClass chi TT → S6Claim 1 TT

def Block6d : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ) (TT : S6Class p G),
    S6ChiInf chi → IsClosedMarkedActionPairClass chi TT → ∀ N : ℕ, 1 ≤ N → S6Claim N TT → S6Claim (N + 1) TT

def Block6e : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ) (TT : S6Class p G),
    S6ChiInf chi → IsClosedMarkedActionPairClass chi TT → (∀ N, 1 ≤ N → S6Claim N TT) →
    ∀ C H ρ ρ0, TT C H ρ ρ0 →
      ∃! α, α ∈ C.AA p ∧ ∀ si ∈ H, ∀ g ∈ F p C.ι, α (ρ si g) = ρ0 si (α g)

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

def br (f g : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := add (mul f g) (neg (mul g f))

inductive Lie : ℕ → NoncommPadicPowerSeries p ι → Prop
  | var (c : ι) : Lie 1 (var c)
  | br {j : ℕ} (c : ι) {y : NoncommPadicPowerSeries p ι} : Lie j y → Lie (j + 1) (br (var c) y)
  | zero (j : ℕ) : Lie j (fun _ => 0)
  | add {j : ℕ} {f g : NoncommPadicPowerSeries p ι} : Lie j f → Lie j g → Lie j (add f g)
  | smul {j : ℕ} (a : ℤ_[p]) {f : NoncommPadicPowerSeries p ι} : Lie j f → Lie j (smul a f)

def homog (j : ℕ) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => if w.length = j then f w else 0

end NoncommPadicPowerSeries

namespace S6Cusps

variable {p : ℕ} [Fact p.Prime] (C : S6Cusps)

def bracketSum (be : C.ι → NoncommPadicPowerSeries p C.ι) : NoncommPadicPowerSeries p C.ι :=
  fun w => ∑ c, br (var c) (be c) w

def BracketRelationSpace (p : ℕ) [Fact p.Prime] (j : ℕ) : Set (C.ι → NoncommPadicPowerSeries p C.ι) :=
  {be | (∀ c, Lie j (be c)) ∧ C.bracketSum be = fun _ => 0}

def Lead (j : ℕ) (α : C.End' p) (be : C.ι → NoncommPadicPowerSeries p C.ι) : Prop :=
  ∃ b : C.ι → NoncommPadicPowerSeries p C.ι, (∀ c, b c ∈ F p C.ι) ∧ α = C.aut b ∧ α (C.xoo p) = C.xoo p ∧
    ∀ c, ∃ z ∈ F p C.ι, mul z (gen c) = mul (gen c) z ∧ mul (inv z) (b c) ∈ gam p C.ι j ∧
      be c = homog j (mul (inv z) (b c))

end S6Cusps

def Block6a : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : S6Cusps), C.Valid → ∀ j : ℕ, 2 ≤ j →
    (∀ α ∈ C.AAj p j, ∃ be, C.Lead j α be) ∧
    (∀ (α : C.End' p) (be be' : C.ι → NoncommPadicPowerSeries p C.ι), C.Lead j α be → C.Lead j α be' → be = be') ∧
    (∀ (α : C.End' p) (be : C.ι → NoncommPadicPowerSeries p C.ι), C.Lead j α be → be ∈ C.BracketRelationSpace p j) ∧
    (∀ (α α' : C.End' p) (be be' : C.ι → NoncommPadicPowerSeries p C.ι), C.Lead j α be → C.Lead j α' be' →
      C.Lead j (α ∘ α') (fun c => NoncommPadicPowerSeries.add (be c) (be' c))) ∧
    (∀ α : C.End' p, α ∈ C.AAj p (j + 1) ↔ C.Lead j α (fun _ _ => 0)) ∧
    (∀ be ∈ C.BracketRelationSpace p j, ∃ α : C.End' p, C.Lead j α be)

def Block6f : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : S6Cusps), C.Valid → ∀ j : ℕ, 1 ≤ j →
    (∀ (v : C.ι → NoncommPadicPowerSeries p C.ι) (a : ℤ_[p]), a ≠ 1 → (∀ c, NoncommPadicPowerSeries.Lie j (v c)) →
      (fun c => NoncommPadicPowerSeries.smul (a - 1) (v c)) ∈ C.BracketRelationSpace p j → v ∈ C.BracketRelationSpace p j) ∧
    (∀ y : NoncommPadicPowerSeries p C.ι, NoncommPadicPowerSeries.Lie (j + 1) y → ∃ be : C.ι → NoncommPadicPowerSeries p C.ι, (∀ c, NoncommPadicPowerSeries.Lie j (be c)) ∧ C.bracketSum be = y)

def Block6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (chi : G →* ℤ_[p]ˣ) (TT : S6Class p G),
    S6ChiInf chi → IsClosedMarkedActionPairClass chi TT →
    ∀ C H ρ ρ0, TT C H ρ ρ0 →
      ∃! α, α ∈ C.AA p ∧ ∀ si ∈ H, ∀ g ∈ F p C.ι, α (ρ si g) = ρ0 si (α g)

def S6ConjClass (chi : G →* ℤ_[p]ˣ) : S6Class p G := fun C H ρ ρ0 =>
  C.Valid ∧ H.FiniteIndex ∧ C.Marked chi H ρ ∧ C.Marked chi H ρ0 ∧
    ∃ α ∈ C.AA p, ∀ si ∈ H, ∀ g ∈ F p C.ι, ρ si (α g) = α (ρ0 si g)

def Block6Witness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G) (chi : G →* ℤ_[p]ˣ),
    S6ChiInf chi ∧ IsClosedMarkedActionPairClass chi (S6ConjClass chi) ∧
    ∃ (C : S6Cusps) (ρ : G → C.End' p), Nonempty C.ι ∧ S6ConjClass chi C ⊤ ρ ρ

def Block6Witness2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (G : Type) (_ : Group G) (chi : G →* ℤ_[p]ˣ),
    S6ChiInf chi ∧ ∃ (C : S6Cusps) (ρ : G → C.End' p),
      2 ≤ Fintype.card C.ι ∧ S6ConjClass chi C ⊤ ρ ρ

end

end TameKummerData
