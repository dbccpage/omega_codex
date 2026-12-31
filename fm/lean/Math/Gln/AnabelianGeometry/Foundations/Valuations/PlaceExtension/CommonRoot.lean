import Mathlib

noncomputable section

namespace PadicSections.G.FunctionalGraphSubring

open Polynomial

theorem key_root {A L : Type} [CommRing A] [Field L] [IsAlgClosed L] (g : A →+* L)
    (hm : (RingHom.ker g).IsMaximal) (K : Ideal A[X]) (hK : K.IsMaximal)
    (hC : ∀ a, g a = 0 → C a ∈ K) : ∃ y : L, ∀ P ∈ K, eval₂ g y P = 0 := by
  let m := RingHom.ker g
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  let ι : A ⧸ m →+* L := Ideal.Quotient.lift m g (fun a ha => ha)
  have hι : ι.comp (Ideal.Quotient.mk m) = g := Ideal.Quotient.lift_comp_mk _ _ _
  let π : A[X] →+* (A ⧸ m)[X] := mapRingHom (Ideal.Quotient.mk m)
  have hπ : Function.Surjective π := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π ≤ K := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.map_le_iff_le_comap]
    intro a ha; exact hC a ha
  have hK' : (K.map π).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ hker
  set q := Submodule.IsPrincipal.generator (K.map π)
  have hspan : K.map π = Ideal.span {q} := (Ideal.span_singleton_generator _).symm
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
    rw [hspan] at hK'
    exact Polynomial.not_isField _ (Ring.isField_iff_maximal_bot.mpr hK')
  have hqu : ¬ IsUnit q := by
    intro hu
    rw [Ideal.span_singleton_eq_top.mpr hu] at hspan
    exact hK'.ne_top hspan
  have hdeg : 0 < q.degree := degree_pos_of_ne_zero_of_nonunit hq0 hqu
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (q.map ι) (by
    rw [degree_map]; exact ne_of_gt hdeg)
  refine ⟨y, fun P hP => ?_⟩
  have h1 : π P ∈ Ideal.span {q} := hspan ▸ Ideal.mem_map_of_mem π hP
  rw [Ideal.mem_span_singleton] at h1
  have h2 : q.map ι ∣ (π P).map ι := Polynomial.map_dvd ι h1
  have h3 : (π P).map ι = P.map g := by
    simp only [π, coe_mapRingHom, Polynomial.map_map, hι]
  rw [h3] at h2
  rw [← eval_map]
  exact eval_eq_zero_of_dvd_of_eval_eq_zero h2 hy

end PadicSections.G.FunctionalGraphSubring
