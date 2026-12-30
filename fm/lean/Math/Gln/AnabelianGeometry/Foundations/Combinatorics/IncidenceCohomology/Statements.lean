import Mathlib

namespace PadicSections
namespace G

def incidenceConnected {V Cl E : Type} (pi : E → V × Cl) : Prop :=
  ∀ V1 : Set V, (∀ e e', (pi e).2 = (pi e').2 → ((pi e).1 ∈ V1 ↔ (pi e').1 ∈ V1)) → V1 = ∅ ∨ V1 = Set.univ

def incidenceDifferenceMap (l : ℕ) {V Cl E : Type} (pi : E → V × Cl) :
    ((V → ZMod l) × (Cl → ZMod l)) →ₗ[ZMod l] (E → ZMod l) where
  toFun x := fun e => x.1 (pi e).1 - x.2 (pi e).2
  map_add' x y := by funext e; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' c x := by funext e; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def IncidenceKerCoker : Prop := ∀ (l : ℕ) [Fact l.Prime] (V Cl E : Type) [Finite V] [Nonempty V] (pi : E → V × Cl),
  (∀ c : Cl, {e | (pi e).2 = c}.Finite ∧ {e | (pi e).2 = c}.Nonempty) →
  {c : Cl | 1 < Nat.card {e // (pi e).2 = c}}.Finite →
  incidenceConnected pi →
  (∀ x, incidenceDifferenceMap l pi x = 0 ↔ ∃ c : ZMod l, x = (fun _ => c, fun _ => c)) ∧
  FiniteDimensional (ZMod l) ((E → ZMod l) ⧸ LinearMap.range (incidenceDifferenceMap l pi)) ∧
  ((Module.finrank (ZMod l) ((E → ZMod l) ⧸ LinearMap.range (incidenceDifferenceMap l pi)) : ℤ) =
    (∑ᶠ c : Cl, ((Nat.card {e // (pi e).2 = c} : ℤ) - 1)) - Nat.card V + 1)

noncomputable def incidenceExcess {V Cl E : Type} (pi : E → V × Cl) : ℤ :=
  (∑ᶠ c : Cl, ((Nat.card {e // (pi e).2 = c} : ℤ) - 1)) - Nat.card V + 1

def IsConnectedFiniteIncidence {V Cl E : Type} (pi : E → V × Cl) : Prop :=
  Finite V ∧ Nonempty V ∧
  (∀ c : Cl, {e | (pi e).2 = c}.Finite ∧ {e | (pi e).2 = c}.Nonempty) ∧
  {c : Cl | 1 < Nat.card {e // (pi e).2 = c}}.Finite ∧
  incidenceConnected pi

def FreeQuotientCharacterBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [Finite G]
  (V' Cl' E' V Cl E : Type) [MulAction G V'] [MulAction G Cl'] [MulAction G E']
  (pi' : E' → V' × Cl') (pi : E → V × Cl) (qV : V' → V) (qC : Cl' → Cl) (qE : E' → E),
  (∀ (g : G) e, pi' (g • e) = (g • (pi' e).1, g • (pi' e).2)) →
  (∀ (g : G) (x : V'), g • x = x → g = 1) → (∀ (g : G) (c : Cl'), g • c = c → g = 1) →
  Function.Surjective qV → Function.Surjective qC → Function.Surjective qE →
  (∀ x y, qV x = qV y ↔ ∃ g : G, g • x = y) → (∀ x y, qC x = qC y ↔ ∃ g : G, g • x = y) →
  (∀ x y, qE x = qE y ↔ ∃ g : G, g • x = y) →
  (∀ e, pi (qE e) = (qV (pi' e).1, qC (pi' e).2)) →
  incidenceConnected pi' →
  IsConnectedFiniteIncidence pi →
  ∃ m : ℕ, Nat.card (G →* Multiplicative (ZMod l)) = l ^ m ∧ (m : ℤ) ≤ incidenceExcess pi

end G
end PadicSections
