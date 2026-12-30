import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def cntRes {S : Set (HPlace k L)} (si : A ≃ₐ[L] A) (g : towerGaloisGroup₂ k L A l S) : Prop :=
  ∀ y : twT k L A l S, ((g y : twT k L A l S) : A) = si (y : A)

def cntTame (z : ℕ → k) (c : ℕ) (ta : A ≃ₐ[L] A) (V : HPlace k L) (m : ZMod (l ^ c)) : Prop :=
  ∀ t : L, IsUnif V t → ∀ y : A, y ^ (l ^ c) = algebraMap L A t →
    ta y = algebraMap L A (algebraMap k L (z c)) ^ m.val * y

def isInvariantAdditiveResidue (D : SdDatum l) {n : ℕ} (ep : D.E → ZMod n) : Prop :=
  IsLocallyConstant ep ∧ (∀ j ∈ sdJ D, ∀ j' ∈ sdJ D, ep (j * j') = ep j + ep j') ∧
    (∀ w : D.E, ∀ j ∈ sdJ D, ep (w * j * w⁻¹) = ep j) ∧ ep D.de = 1

def cntSec (D : SdDatum l) (rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E))
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))) (z : ℕ → k) (c : ℕ)
    (ep : D.E → ZMod (l ^ c)) (ka : ZMod (l ^ c))
    (thR : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)) → towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L)) → Prop)
    (iz : HPlace k L → ZMod (l ^ c)) : Prop :=
  ∃ (a : (A ≃ₐ[L] A) → (D.E ≃ₜ* D.E)) (ee : (A ≃ₐ[L] A) → D.E),
    (∀ (si si' : A ≃ₐ[L] A) (x : D.E), a (si * si') x = a si (a si' x)) ∧
    (∀ (si : A ≃ₐ[L] A) (g : towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))), cntRes si g →
      (∀ x : D.E, a si x = ee si * rho0 (eb.symm g) x * (ee si)⁻¹) ∧
      ∀ g', thR g g' → eb (ee si : DatumQuotientGroup D) * g = g') ∧
    (∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
      ∃ Vg : Subgroup (A ≃ₐ[L] A), IsOpen (Vg : Set (A ≃ₐ[L] A)) ∧
        ∀ si ∈ Vg, ∀ x : D.E, a si x * x⁻¹ ∈ U) ∧
    ∀ (V : HPlace k L) (O : ValuationSubring A), O.comap (algebraMap L A) = V.1 →
      ∀ ta : A ≃ₐ[L] A, (∀ y : A, ta y ∈ O ↔ y ∈ O) →
        ∃ j ∈ sdJ D, (∀ x : D.E, a ta x = j * x * j⁻¹) ∧
          ∀ m : ZMod (l ^ c), cntTame z c ta V m → ep j = ka * iz V * m

def pushOnDatumQuotientAt : Prop :=
  ∀ (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x (∅ : Set (HPlace k L))))
    (Wc : Fin 0 → towerPlace k L A l (insert x (∅ : Set (HPlace k L)))),
    towerDatumHypotheses ∅ x z W Wc →
    ∀ (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x (∅ : Set (HPlace k L))))
      (hr : D.r = 0) (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l (∅ : Set (HPlace k L))),
      isTowerDatum z W Wc D e hr eb →
      ∃ rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E), sdPush0 D rho0 ∧
        ∀ (c : ℕ) (ep : D.E → ZMod (l ^ c)), isInvariantAdditiveResidue D ep →
          ∃ ka : ZMod (l ^ c), IsUnit ka ∧
            (∀ x0 : HPlace k L, cntSec D rho0 eb z c ep ka (fun _ g' => g' = 1)
              (Set.indicator {x0} (fun _ => 1))) ∧
            ∀ (Q : ℕ) (ph : twT k L A l (∅ : Set (HPlace k L)) ≃+* twT k L A l ∅),
              twFrob Q ph →
              cntSec D rho0 eb z c ep ka (twIsConj ph) (Set.indicator (fixedPlacesOfTowerAut ph) (fun _ => 1))

def pushOnDatumQuotientAllTowers : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    pushOnDatumQuotientAt (k := k) (L := L) (A := A) (l := l)

end G
end PadicSections

end
