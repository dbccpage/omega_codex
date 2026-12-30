import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.PlacesOverPoints

noncomputable section

namespace PadicSections
namespace G
namespace IntegralPolynomialReduction

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem mem_w_iff (D : Dat l a u) (x : RatFunc (HE.Cl K)) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) x ∈ D.w ↔ x ∈ D.Ot := by
  rw [← D.wOver]; rfl

theorem poly_eq (P : Polynomial (HE.Cl K)) :
    P.eval₂ (cH l a) (tM l a) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) P) := by
  have e : tM l a = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) RatFunc.X := rfl
  rw [e, eval_alg]
  congr 1
  rw [← Polynomial.aeval_def, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left, AlgHom.id_apply]

theorem poly_mem_iff (D : Dat l a u) (P : Polynomial (HE.Cl K)) :
    P.eval₂ (cH l a) (tM l a) ∈ D.w ↔ ∀ m, P.coeff m ∈ u := by
  rw [poly_eq, mem_w_iff]
  exact D.gauss P

theorem cM_mem (D : Dat l a u) (c : HE.Cl K) (hc : c ∈ u) : cM l a c ∈ D.w := by
  have := (poly_mem_iff D (Polynomial.C c)).2 (fun m => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact hc
    · exact u.zero_mem)
  rwa [Polynomial.eval₂_C] at this

theorem towerCoordinate_mem_valuationRing (D : Dat l a u) : tM l a ∈ D.w := by
  have := (poly_mem_iff D Polynomial.X).2 (fun m => by
    rw [Polynomial.coeff_X]; split_ifs
    · exact u.one_mem
    · exact u.zero_mem)
  rwa [Polynomial.eval₂_X] at this

def cw (D : Dat l a u) : u →+* D.w :=
  ((cH l a).comp u.subtype).codRestrict D.w.toSubring (fun c => cM_mem D c.1 c.2)

def ev (D : Dat l a u) (P : Polynomial u) : D.w := P.eval₂ (cw D) ⟨tM l a, towerCoordinate_mem_valuationRing D⟩

theorem ev_coe (D : Dat l a u) (P : Polynomial u) :
    ((ev D P : D.w) : MarkedLineTower l a) = (P.map u.subtype).eval₂ (cH l a) (tM l a) := by
  unfold ev
  have := Polynomial.hom_eval₂ P (cw D) D.w.subtype ⟨tM l a, towerCoordinate_mem_valuationRing D⟩
  rw [Polynomial.eval₂_map]
  exact this

theorem ev_j (D : Dat l a u) (P : Polynomial u) :
    D.j (IsLocalRing.residue D.w (ev D P)) =
      algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))
        ((P.map (IsLocalRing.residue u)).eval₂ (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u))) RatFunc.X) := by
  unfold ev
  rw [← RingHom.comp_apply D.j, Polynomial.hom_eval₂, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  have hc : (D.j.comp (IsLocalRing.residue D.w)).comp (cw D) =
      ((algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).comp
        (algebraMap (ClosureResidueField u) (RatFunc (ClosureResidueField u)))).comp (IsLocalRing.residue u) := by
    ext c
    simp only [RingHom.comp_apply]
    exact D.jC c.1 c.2 (cM_mem D c.1 c.2)
  rw [hc]
  congr 1
  exact D.jT (towerCoordinate_mem_valuationRing D)

theorem ev_j_ne (D : Dat l a u) (P : Polynomial u) (hP : P.map (IsLocalRing.residue u) ≠ 0) :
    D.j (IsLocalRing.residue D.w (ev D P)) ≠ 0 := by
  rw [ev_j, ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc (ClosureResidueField u)) _).injective]
  intro h
  apply hP
  have := (transcendental_iff_injective (R := ClosureResidueField u)).1 (RatFunc.transcendental_X (K := ClosureResidueField u))
  apply this
  rw [map_zero, Polynomial.aeval_def]
  exact h

end IntegralPolynomialReduction
end G
end PadicSections
