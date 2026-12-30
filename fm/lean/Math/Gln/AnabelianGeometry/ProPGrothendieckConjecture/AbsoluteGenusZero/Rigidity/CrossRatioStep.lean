import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical

theorem rigidityPreservedData_of_layersGenusZero (ly : LayersGenusZero) (xa : FieldMapsMoveCrossRatios) : RigidityPreservedData := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc u w ζ O a b c fm l t
  obtain ⟨gz, lk, -, hκ⟩ := ly p n P S O l
  obtain ⟨-, T, o, tv, -⟩ := gz
  have sep := fun x y => fm.1.sep O x y l
  refine ⟨fun e ψ hps => ⟨fun d hu => ?_, fun α h1 kp q hq => ?_⟩, fun γ g α og hx kp => ?_⟩
  · obtain ⟨v, hv⟩ := hu
    obtain ⟨k, -, hm, hc⟩ := lk.cusp d
    refine ⟨d.1 ((p : ℤ_[p]) ^ k * (-((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))), (hm _).2 (dvd_mul_right _ _), ?_⟩
    rw [hc e ψ _ hps, ← hv, neg_mul, Units.inv_mul]
  · have hq' : α.1.1 q ∈ O := by
      rw [← kp.1]
      exact Subgroup.mem_map_of_mem α.1.1.toMonoidHom hq
    refine ⟨hq', ?_⟩
    rw [lk.span tv hps o hq', lk.span tv hps o hq]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have := ((hκ α).2 b o).2.1 q hq
    rw [kp.1, ps_congr (kp.2 b) (kp.2 o), h1, Units.val_one, one_mul] at this
    exact this
  · obtain ⟨ta, mv⟩ := xa p n P S F M C h p2 mc u w ζ γ g fm og α hx
    refine ⟨?_, fun d => ?_⟩
    · rw [mv O a b c l t, kp.1]
      simp only [wn, (sep _ _).2 (kp.2 a), (sep _ _).2 (kp.2 b), (sep _ _).2 (kp.2 c)]
    · by_cases td : ThreeDistinctCuspClasses O a b d
      · have := ta O a b c d l t td
        simp only [Tr, cr, kp.1, (sep _ _).2 (kp.2 a), (sep _ _).2 (kp.2 b), (sep _ _).2 (kp.2 c), (sep _ _).2 (kp.2 d)] at this
        simp only [cr]
        exact this.symm
      · have hd : SameCuspClass O d a ∨ SameCuspClass O d b := by
          by_contra hn
          exact td ⟨t.1, fun x => hn (Or.inl x), fun x => hn (Or.inr x)⟩
        have z : cr u O a b c d = 0 := by
          rcases hd with hd | hd
          · simp only [cr, AbsoluteGenusZero.xr, (sep _ _).2 hd, sub_self, zero_mul, zero_div]
          · simp only [cr, AbsoluteGenusZero.xr, (sep _ _).2 hd, sub_self, zero_mul, div_zero]
        rw [z, map_zero]

end ProPGrothendieck.AbsoluteGenusZero
