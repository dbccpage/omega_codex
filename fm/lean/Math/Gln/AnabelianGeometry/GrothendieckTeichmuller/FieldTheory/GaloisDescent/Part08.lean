import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private lemma resultant_map_derivative {A B : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B] (φ : A →+* B) (g : A[X]) (hg : g.Monic) :
    resultant (g.map φ) (derivative (g.map φ)) = φ (resultant g (derivative g)) := by
  rw [derivative_map]
  have h1 : (g.map φ).natDegree = g.natDegree := hg.natDegree_map φ
  have h2 : ((derivative g).map φ).natDegree = (derivative g).natDegree := by
    rw [← derivative_map, natDegree_derivative, natDegree_derivative, h1]
  have := resultant_map_map g (derivative g) g.natDegree (derivative g).natDegree φ
  show resultant (g.map φ) ((derivative g).map φ) (g.map φ).natDegree ((derivative g).map φ).natDegree = _
  rw [h1, h2]; exact this

private lemma separable_iff_resultant_derivative_ne_zero {K : Type*} [Field K] (g : K[X]) (hg : g.Monic) :
    g.Separable ↔ resultant g (derivative g) ≠ 0 := by
  rw [Separable, ← isUnit_resultant_iff_isCoprime hg, isUnit_iff_ne_zero]

theorem b1_pullbackImplication : pullbackImplication := by
  intro hAV j q hq hC
  have hr : Set.range j = (kk : Set ℂ) := (hAV.2.2.2.2.2.1 j).1
  have hl : q ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have : q.coeff n ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro m
      rw [hr]
      exact hC n m
    rw [lifts_iff_set_range] at this
    simpa using this
  obtain ⟨g, hgq, -, hgm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine ⟨g, hgm, hgq, fun u hu => ?_⟩
  set φ : Qb[X] →+* ℂ := (evalRingHom u).comp (mapRingHom j)
  have hφ : g.map φ = q.map (evalRingHom u) := by
    rw [← hgq, Polynomial.map_map]
  rw [← hφ, separable_iff_resultant_derivative_ne_zero _ (hgm.map φ), resultant_map_derivative φ g hgm] at hu
  have h0 : resultant g (derivative g) ≠ 0 := by
    intro h; apply hu; rw [h, map_zero]
  set ψ : Qb[X] →+* RatFunc Qb := algebraMap Qb[X] (RatFunc Qb)
  rw [separable_iff_resultant_derivative_ne_zero _ (hgm.map ψ), resultant_map_derivative ψ g hgm]
  intro h
  apply h0
  rw [← map_zero ψ] at h
  exact RatFunc.algebraMap_injective Qb h

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
