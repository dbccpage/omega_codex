import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem surfaceWordWithFirstCusp_holds : SurfaceWordWithFirstCusp := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 p2 fe mc g2 g H hH gM
  have : Pf Q := {}
  obtain ⟨G, x0, y0, ne⟩ := q2_gh mc
  obtain ⟨g', n, S, V, T, ε, m, t, gn⟩ := exists_surface_tower_genus p2 G
  have k3 := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S (u := x0) (v := y0) fun o => ne (commutatorElement_eq_one_iff_mul_comm.1 o)
  have cu := CuspidalExtension.unitriangular_CU_holds p g' n Q S (by omega)
  let Y : A.P.Su p := { Q := Q, g := g', nn := fun _ => 2, odd := p2, pro := S.pro, sf := ⟨fun _ => le_rfl, cu.1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact S.dense⟩ }
  let μ := (IntermediateField.equivMap _ ε).trans (IntermediateField.equivOfEq (map_fixedField_top_eq (Y := Y) G t))
  obtain rfl : g' = g := genus_unique₂ gM (((genusBasicProperties_holds (PadicAlgCl p) _ M _ gn).1 (.refl _) μ.toRingEquiv μ.commutes _).2 rfl)
  obtain ⟨g0, a0, b0, -⟩ := two_le_genus_and_exists_surface_action (M := M) ⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩ p2
  obtain rfl : g0 = g' := genus_unique₂ gM a0
  have cl : 𝓘 \ {{1}} = surfaceCuspClasses S := Set.ext fun H => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨i, q, rfl⟩ := cl.le hH
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.2; omega⟩
    obtain ⟨S', a, b⟩ := exists_Sf_first_cusp_range_eq_conj S i q
    exact ⟨b0 g2, n, S', a.symm, cl.trans b.symm⟩
  · obtain ⟨U, u, rfl⟩ := mc.2.2.2.2.2.le a
    obtain o | ⟨i, s, o⟩ := m.2 U u
    · exact (b o).elim
    · exact ⟨i, h s, (iv_eq_conj_image s o).trans (by rw [(m.1 i).2.1]; rfl)⟩
  · rintro ⟨i, q, rfl⟩
    obtain ⟨s, rfl⟩ := G.2.2.1 q
    obtain ⟨U, u, o⟩ := exists_place_apply_mem_iff (m.1 i).1 s
    refine ⟨mc.2.2.2.2.2.ge ⟨U, u, ((iv_eq_conj_image s o).trans (by rw [(m.1 i).2.1]; rfl)).symm⟩, fun e => one_ne_zero (α := ℤ_[p]) ((cu.2.2 i).1 (a₁ := ofAdd 1) (a₂ := 1) ?_)⟩
    rw [map_one (S.c i)]
    exact (MulAut.conj (h s)).injective ((Eq.le e ⟨_, ⟨_, rfl⟩, rfl⟩).trans (map_one _).symm)
end ProPGrothendieck.CurveTowers.W
