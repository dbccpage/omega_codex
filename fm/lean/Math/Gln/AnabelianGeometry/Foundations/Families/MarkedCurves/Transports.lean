import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.Family

noncomputable section

namespace PadicSections
namespace G
namespace CurveFamilyTransports

open B HR FrobeniusDatumAction GaloisActionValuationRings OrbitRepresentativeChoice TwistedConstantsFunctionField OrbitCurveFamily
open Classical

variable {p l n g : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* HE.GK K} {c : Fin n → π.ker} {S₀ : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} (hL : DecompositionActsOnCurve) (hy : AllGeneraHypotheses p l n g π c PL ka S₀)

theorem extendedAction_curveCastEquiv {r r' : PL} (e : r = r') (h : HE.GK K) (y : (dat hy r).L) :
    trT hL hy r' h (curveCastEquiv hy e y) = curveCastEquiv hy e (trT hL hy r h y) := by
  subst e; rfl

theorem decompositionAction_congr (r : PL) {h h' : HE.GK K} (e : h = h') (hh : HE.act h r.1 = r.1)
    (hh' : HE.act h' r.1 = r.1) (x : (dat hy r).L) : trF hL hy r h hh x = trF hL hy r h' hh' x := by
  subst e; rfl

theorem cusp_gen {r r' : PL} (e : r = r') (φ : (dat hy r).L ≃+* (dat hy r).L) (i : Fin n)
    (hφ : ((dat hy r).S i).1.comap φ.symm.toRingHom = ((dat hy r).S i).1) :
    ((dat hy r').S i).1 = ((dat hy r).S i).1.comap (φ.trans (curveCastEquiv hy e)).symm.toRingHom := by
  subst e; exact hφ.symm

theorem it2 : ∀ g₁ s s' (h : HE.act g₁ s = s'), s ∈ PL → ∀ x y : kF (K := K) p, (y : HE.Cl K) = g₁ x →
    (fam hL hy).tr g₁ s s' h (algebraMap _ _ x) = algebraMap _ _ y := by
  intro g₁ s s' h hs x y hxy
  have hh := hmem hy hs h
  show curveCastEquiv hy (rep_eq hy h) (trT hL hy (rep hy s) ((gs hy s')⁻¹ * g₁ * gs hy s)
      (algebraMap (kF (K := K) p) (DD hy s).L (sg hy s x))) = algebraMap (kF (K := K) p) (DD hy s').L (sg hy s' y)
  rw [extendedAction_eq_of_act_eq hL hy _ _ hh, (isDecompositionActionOnCurve_chosenAction hL hy _).2.1 _ hh (sg hy s x) (sg hy s' y) ?_, curveCastEquiv_algebraMap]
  simp only [kAct_val, hxy, AlgEquiv.mul_apply]
  congr 1
  congr 1
  exact ((gs hy s).apply_symm_apply _).symm

theorem it3 : ∀ g₁ g₂ s s' s'' (h₁ : HE.act (g₁ * g₂) s = s'') (h₂ : HE.act g₁ s' = s'')
    (h₃ : HE.act g₂ s = s'), s ∈ PL →
    ∀ x, (fam hL hy).tr (g₁ * g₂) s s'' h₁ x = (fam hL hy).tr g₁ s' s'' h₂ ((fam hL hy).tr g₂ s s' h₃ x) := by
  intro g₁ g₂ s s' s'' h₁ h₂ h₃ hs
  have hs' : s' ∈ PL := h₃ ▸ stable hy g₂ hs
  have e12 : rep hy s = rep hy s' := rep_eq hy h₃
  have hh12 := hmem hy hs h₃
  have hh23 : HE.act ((gs hy s'')⁻¹ * g₁ * gs hy s') (rep hy s).1 = (rep hy s).1 := e12 ▸ hmem hy hs' h₂
  have hh13 := hmem hy hs h₁
  show ∀ x : (DD hy s).L, curveCastEquiv hy (rep_eq hy h₁) (trT hL hy (rep hy s) ((gs hy s'')⁻¹ * (g₁ * g₂) * gs hy s) x) =
    curveCastEquiv hy (rep_eq hy h₂) (trT hL hy (rep hy s') ((gs hy s'')⁻¹ * g₁ * gs hy s')
      (curveCastEquiv hy (rep_eq hy h₃) (trT hL hy (rep hy s) ((gs hy s')⁻¹ * g₂ * gs hy s) x)))
  have eq : (gs hy s'')⁻¹ * (g₁ * g₂) * gs hy s =
      ((gs hy s'')⁻¹ * g₁ * gs hy s') * ((gs hy s')⁻¹ * g₂ * gs hy s) := by group
  intro x
  rw [extendedAction_curveCastEquiv hL hy, curveCastEquiv_curveCastEquiv hy _ _ (rep_eq hy h₁), extendedAction_eq_of_act_eq hL hy _ _ hh12, extendedAction_eq_of_act_eq hL hy _ _ hh23,
    extendedAction_eq_of_act_eq hL hy _ _ hh13, decompositionAction_congr hL hy _ eq hh13 (eq ▸ hh13) x,
    (isDecompositionActionOnCurve_chosenAction hL hy _).1 _ _ hh23 hh12 (eq ▸ hh13) x]

theorem it4 : ∀ g₁ s s' (h : HE.act g₁ s = s'), s ∈ PL → ∀ i,
    ((fam hL hy).S s' i).1 = ((fam hL hy).S s i).1.comap ((fam hL hy).tr g₁ s s' h).symm.toRingHom := by
  intro g₁ s s' h hs i
  have hh := hmem hy hs h
  show ((DD hy s').S i).1 = ((DD hy s).S i).1.comap
    ((trT hL hy (rep hy s) ((gs hy s')⁻¹ * g₁ * gs hy s)).trans (curveCastEquiv hy (rep_eq hy h))).symm.toRingHom
  rw [extendedAction_eq_of_act_eq hL hy _ _ hh]
  exact cusp_gen hy (rep_eq hy h) _ i ((isDecompositionActionOnCurve_chosenAction hL hy _).2.2.2.1 _ hh i)

theorem tr_self (g₁ : HE.GK K) (s : ValuationSubring (HE.Cl K)) (h : HE.act g₁ s = s) (hs : s ∈ PL) :
    ⇑((fam hL hy).tr g₁ s s h) = ⇑(trF hL hy (rep hy s) ((gs hy s)⁻¹ * g₁ * gs hy s) (hmem hy hs h)) := by
  funext x
  show curveCastEquiv hy (rep_eq hy h) (trT hL hy (rep hy s) ((gs hy s)⁻¹ * g₁ * gs hy s) x) = _
  rw [curveCastEquiv_self, extendedAction_eq_of_act_eq hL hy _ _ (hmem hy hs h)]

theorem it5 : ∀ g₁ s (h : HE.act g₁ s = s), s ∈ PL →
    ∀ x, {y | ∃ m : ℕ, (⇑((fam hL hy).tr g₁ s s h))^[m] x = y}.Finite := by
  intro g₁ s h hs x
  rw [tr_self hL hy g₁ s h hs]
  exact (isDecompositionActionOnCurve_chosenAction hL hy _).2.2.2.2.1 _ _ x

theorem it6 : ∀ g₁ s (h : HE.act g₁ s = s), s ∈ PL → HE.InertAt g₁ s → ∀ x, (fam hL hy).tr g₁ s s h x = x := by
  intro g₁ s h hs hI x
  have hI' : HE.InertAt ((gs hy s)⁻¹ * g₁ * gs hy s) (rep hy s).1 :=
    inert_conj (gs hy s) g₁ (rep hy s).1 (by rw [act_orbitRepresentative_eq hy hs]; exact hI)
  rw [tr_self hL hy g₁ s h hs]
  exact (isDecompositionActionOnCurve_chosenAction hL hy _).2.2.1 _ _ hI' x

end CurveFamilyTransports
end G
end PadicSections
