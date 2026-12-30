import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.BivariateReadings

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem rc1SepEv_holds : EvalSeparableAlmostAllPlaces := by
  classical
  intro p l _ K _ D hR P hP i0 hP0
  have hEv := hR.2.2.1
  obtain ⟨a, b, hab⟩ := hP
  have hcommon : ∀ T : Finset D.Om, ∃ i2, ∀ z ∈ T, z ∈ D.R i2 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert z T hz ih =>
      obtain ⟨i1, h1⟩ := ih
      obtain ⟨i2, h2⟩ := hEv.2.1 z
      refine ⟨max i1 i2, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hEv.1 (le_max_right _ _) h2
      · exact hEv.1 (le_max_left _ _) (h1 y hy)
  obtain ⟨i2, hi2⟩ := hcommon (a.support.image a.coeff ∪ b.support.image b.coeff)
  set i1 := max i0 i2 with hi1
  have hcoef : ∀ Q : D.Om[X], (∀ n, n ∈ Q.support → Q.coeff n ∈ D.R i2) → ∀ n, Q.coeff n ∈ D.R i1 := by
    intro Q hQ n
    by_cases hn : n ∈ Q.support
    · exact hEv.1 (le_max_right _ _) (hQ n hn)
    · rw [notMem_support_iff.1 hn]; exact zero_mem _
  have ha : ∀ n, a.coeff n ∈ D.R i1 := hcoef a fun n hn =>
    hi2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
  have hb : ∀ n, b.coeff n ∈ D.R i1 := hcoef b fun n hn =>
    hi2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
  have hp1 : ∀ n, P.coeff n ∈ D.R i1 := fun n => hEv.1 (le_max_left _ _) (hP0 n)
  have hlift : ∀ Q : D.Om[X], (∀ n, Q.coeff n ∈ D.R i1) →
      ∃ Q' : (D.R i1)[X], Q'.map (D.R i1).subtype = Q := fun Q hQ =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hQ n⟩, rfl⟩)
  obtain ⟨A', hA⟩ := hlift a ha
  obtain ⟨B', hB⟩ := hlift b hb
  obtain ⟨P', hP'⟩ := hlift P hp1
  have hinj : Function.Injective (Polynomial.map (D.R i1).subtype) :=
    map_injective _ Subtype.val_injective
  have heq : A' * P' + B' * derivative P' = 1 := hinj (by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hA, hB, hP',
      hab, Polynomial.map_one])
  obtain ⟨S1, hS1f, hS1⟩ := hEv.2.2.2.2 i1
  obtain ⟨S0, hS0f, hS0⟩ := hEv.2.2.2.2 i0
  refine ⟨S0 ∪ S1, hS0f.union hS1f, ?_⟩
  intro u hu hbu
  obtain ⟨h1, hh, -, -, -⟩ := hS1 u hu (fun h => hbu (Or.inr h))
  obtain ⟨-, -, -, hmono, -⟩ := hS0 u hu (fun h => hbu (Or.inl h))
  have ev0 : D.ev i1 u 0 = 0 := by
    have := (hh 0 (zero_mem _) 0 (zero_mem _)).1
    simp only [add_zero] at this
    exact left_eq_add.1 this
  have ev0' : D.ev i0 u 0 = 0 := by
    rw [← hmono i1 (le_max_left _ _) 0 (zero_mem _), ev0]
  let ψ : D.R i1 →+* HE.Cl K :=
    { toFun := fun z => D.ev i1 u z
      map_one' := h1
      map_mul' := fun x y => (hh x x.2 y y.2).2
      map_zero' := ev0
      map_add' := fun x y => (hh x x.2 y y.2).1 }
  have hmapP : P'.map ψ = HE.evPoly D i0 u P := by
    ext n
    rw [coeff_map, HE.evPoly, coeff_sum_support_monomial P (D.ev i0 u) ev0' n]
    show D.ev i1 u (P'.coeff n) = _
    have : ((P'.coeff n : D.R i1) : D.Om) = P.coeff n := by
      rw [← hP', coeff_map]; rfl
    rw [this, hmono i1 (le_max_left _ _) _ (hP0 n)]
  rw [← hmapP]
  exact ⟨A'.map ψ, B'.map ψ, by
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, heq,
      Polynomial.map_one]⟩

end G
end PadicSections

end
