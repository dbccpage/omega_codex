import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G

open Finset HR

def J7c (p a A : ℕ) (j : ℕ) : ℕ := if j = 0 then a * (p - 1) else (p - 1 - j * A % p) + 1

def J7e (p a A : ℕ) (j i : ℕ) : ℕ :=
  if j = 0 then p ^ (i / (p - 1)) else if i + 1 < J7c p a A j then 1 else 0

def J7j (p a A : ℕ) (j i : ℕ) : ℕ :=
  if j = 0 then 0 else if i + 1 < J7c p a A j then 0 else j

def J7S (p a n : ℕ) {F0 : Type} [Field F0] [Fintype F0] (om : F0ˣ →* Qbˣ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra F0 F] (be : Fˣ) : Qb :=
  ∑ x ∈ (univ : Finset ((j : Fin n) → Fin (J7c p a ((p ^ a - 1) / n) j) → Fˣ)).filter
      (fun x => ∀ j, ∑ i, (x j i : F) = 1),
    (((univ : Finset Fˣ).filter (fun w => w ^ (p ^ a - 1) =
        be * ∏ j, ∏ i, (x j i) ^ (-(J7e p a ((p ^ a - 1) / n) j i : ℤ)))).card : Qb) *
      ∏ j, ∏ i, ((om (Units.map (Algebra.norm F0 (S := F)) (x j i)) ^
        (-((J7j p a ((p ^ a - 1) / n) j i * ((p ^ a - 1) / n) : ℕ) : ℤ)) : Qbˣ) : Qb)

def JacobiPointSumUnitPart : Prop :=
  ∀ (p a l b : ℕ) [Fact p.Prime] [Fact l.Prime], 1 ≤ a → 1 ≤ b → l ^ b ∣ p ^ a - 1 →
    (∀ i, 0 < i → i < a → ¬ l ^ b ∣ p ^ i - 1) →
    ∀ (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
    ∀ (F0 : Type) [Field F0] [Fintype F0], Fintype.card F0 = p ^ a →
    ∀ (io0 : F0 →+* IsLocalRing.ResidueField PP) (om : F0ˣ →* Qbˣ)
      (hom : ∀ x : F0ˣ, PP.valuation ((om x : Qbˣ) : Qb) = 1),
      (∀ x : F0ˣ, unitResidue₂ PP (om x) (hom x) = Units.map io0.toMonoidHom x) →
    ∃ (m0 : ℤ) (e1 : ℤ) (z0 : Qbˣ), (e1 = 1 ∨ e1 = -1) ∧ (∃ N, 1 ≤ N ∧ z0 ^ N = 1) ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra F0 F] (be : Fˣ),
        ∃ nt : UnitsGroupRing₂, (∀ y ∈ nt.coeff.support, (y : Qb) ∈ PP) ∧
          (∀ (F' : Type) [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F0 F'] [Algebra F F']
            [IsScalarTower F0 F F'], 1 ≤ Module.finrank F F' →
            groupRingSumHom (groupRingPowerMap (Module.finrank F F') nt) =
              J7S p a (l ^ b) om F' (Units.map (algebraMap F F').toMonoidHom be)) ∧
          uMap PP nt = uMap PP (MonoidAlgebra.single 1 m0 +
            MonoidAlgebra.single
              (om (Units.map (Algebra.norm F0 (S := F)) be) * z0 ^ Module.finrank F0 F)
              e1)

end G
end PadicSections
