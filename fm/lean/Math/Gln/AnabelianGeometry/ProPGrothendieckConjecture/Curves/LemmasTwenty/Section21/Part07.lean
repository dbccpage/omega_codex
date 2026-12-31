import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open Multiplicative ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem surfaceWordLemma_of : SurfaceWordLemma := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 p2 fe mc g1
  have : Pf Q := {}
  obtain ⟨G, x0, y0, ne⟩ := q2_gh mc
  obtain ⟨g, n, S, V, T, ε, m, t, gn⟩ := exists_surface_tower_genus p2 G
  obtain ⟨rfl, n0⟩ := genus_eq_one_and_cusps_ne_zero G ne m g1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
  have cu := CuspidalExtension.unitriangular_CU_holds p 1 _ Q S (by omega)
  let Y : A.P.Su p := { Q := Q, g := 1, nn := fun _ => 2, odd := p2, pro := S.pro, sf := ⟨fun _ => le_rfl, cu.1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact S.dense⟩ }
  let μ := (IntermediateField.equivMap _ ε).trans (IntermediateField.equivOfEq (map_fixedField_top_eq (Y := Y) G t))
  refine ⟨((genusBasicProperties_holds (PadicAlgCl p) _ M _ gn).1 (.refl _) μ.toRingEquiv μ.commutes _).2 rfl, n, S, Set.ext fun H => ⟨fun ⟨a, b⟩ => ?_, ?_⟩⟩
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
end ProPGrothendieck.CurveTowers.T.U
