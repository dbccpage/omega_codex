import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.SectionCompatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.CurveTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpenCurveQuotient.PuncturedCurveMarkedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory

noncomputable section

theorem unramifiedTower_quotient_of_open_curve_atEveryPrime (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.PuncturedTowerCurveAtEveryPrime p := by
  intro X0 A0 T0 hU
  have := finiteDimensional_fixedField_top₄_atEveryPrime T0
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := T0.M ⊤)
  obtain ⟨S0, hS0⟩ := Infinite.exists_subset_card_eq (Place (Qb p) (T0.M ⊤)) 3
  obtain ⟨D, S, hS, hL⟩ := (CurveSurfaceGroup.w86_Lay (Qb p) (T0.M ⊤)).1 S0
  have h3 : 3 ≤ S.card := hS0 ▸ Finset.card_le_card hS
  have hc := (CurveSurfaceGroup.w86_Lay (Qb p) (T0.M ⊤)).2 D S hL
  obtain ⟨X, A, b, π, ε, s, hg, hπ, hε, hC, hs, hj⟩ := exists_marked_group_of_three_le_card_atEveryPrime X0.p2 S h3
  have hn := CurveSurfaceGroup.as_card hC
  obtain ⟨T, j, t1, t2, t3, t4, t5⟩ := exists_curve_tower_with_coordinate_atEveryPrime A hπ hε hC hs hj
  obtain ⟨ι, f, f1, f2, f3, f4, f5⟩ := exists_galois_map_onto_tower_group_atEveryPrime T0 hU hπ
  have hK : ∀ z : T0.KK, ι z ∈ ProPCurveIsomorphisms.KernelFixedField₃ π := fun z => (IntermediateField.mem_fixedField_iff _ _).2 fun γ hγ => by
    rw [f4, (MonoidHom.mem_ker.1 hγ : π γ = 1), map_one, galoisTowerAction_one_atEveryPrime]
  let ι1 : T0.KK →ₐ[Qb p] ProPCurveIsomorphisms.KernelFixedField₃ π := { ι.codRestrict (ProPCurveIsomorphisms.KernelFixedField₃ π) hK with
    commutes' := fun c => Subtype.ext ((f1 (algebraMap (Qb p) (T0.M ⊤) c)).trans
      (IsScalarTower.algebraMap_apply (Qb p) (T0.M ⊤) (AlgebraicClosure (T0.M ⊤)) c).symm) }
  have h1 : ∀ r : T0.M ⊤, ι1 r = algebraMap (T0.M ⊤) (ProPCurveIsomorphisms.KernelFixedField₃ π) r := fun r => Subtype.ext (f1 r)
  refine ⟨X, A, T, f, j.comp ι1, by omega, t1, ?_, f2, f3, fun c => ?_, ?_, fun a ha => ?_, fun y a => ?_,
    exists_map_compatible_with_sections_atEveryPrime T0 hπ.2.1 hs hj f1 f3 f4⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, D.card = d + 1 := ⟨D.card - 1, by have := hL.1; omega⟩
    let e := (D.equivFinOfCardEq hd).symm
    refine ⟨d, fun i => e i, by have := hL.1; omega, Subtype.val_injective.comp e.injective, fun i => ?_, ?_⟩
    · obtain ⟨r, r0, r1⟩ := CurveHodgeTateWeights.FixedFieldTower.exists_root_chain_linearParameter_kernelFixedField hL hπ hε (e i).2
      refine ⟨fun k => j (r k), ?_, fun k => by rw [← map_pow, r1]⟩
      show j (r 0) = T.x - _
      rw [r0, CurveHodgeTateWeights.FixedFieldTower.linearParameter, map_sub, map_sub, map_sub, t2, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (T0.M ⊤), ← (j.comp ι1).commutes]
      exact congrArg (T.x - j ·) (h1 (algebraMap (Qb p) (T0.M ⊤) (e i))).symm
    · rw [hd, Nat.add_sub_cancel, hn, ← hg, ← t4] at hc
      exact hc
  · obtain ⟨γ, ⟨O, hO⟩, h2⟩ := hC.2.2 c
    obtain ⟨u, hu⟩ := isConj_iff.1 h2
    rw [← hu, map_mul, map_mul, f5 _ O γ hO.1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · exact (congrArg j (h1 (algebraMap (RatFunc (Qb p)) (T0.M ⊤) RatFunc.X))).trans t2
  · obtain ⟨m, hm⟩ := t3 a ha
    exact ⟨m, m.2, (congrArg j (h1 m)).trans hm⟩
  · obtain ⟨γ, rfl⟩ := hπ.2.1 y
    exact (t5 γ (ι1 a) (ι1 _) (f4 γ a)).symm

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.OpenCurveQuotient
