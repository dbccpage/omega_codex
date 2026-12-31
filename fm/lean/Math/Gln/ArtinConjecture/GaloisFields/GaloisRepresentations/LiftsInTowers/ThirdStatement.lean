import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.ThreeStatements
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem frakKPlus_le_F (d9 : I9 d8) : d7.frakKPlus ≤ d9.F := by
  have h1 := tower_mono d9.tower d9.m le_rfl
  show d7.frakKPlus ≤ d9.t d9.m
  exact le_sup_left.trans h1

theorem kk_sup_le_Kf_sup (d9 : I9 d8) : d7.kk ⊔ d6.Mt ≤ Kf d7 d9.F ⊔ d6.Mt := by
  refine sup_le_sup_right (sup_le ?_ ?_) _
  · exact (le_sup_right.trans le_sup_left).trans le_sup_left
  · exact (frakKPlus_le_F d9).trans (le_sup_right.trans le_sup_left)

theorem kF_le_Kf (d9 : I9 d8) : d2.k ⊔ d9.F ≤ Kf d7 d9.F ⊔ d6.Mt :=
  (sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left) (le_sup_right.trans le_sup_left)).trans le_sup_left

theorem toPadicClosure_injective {E : LocalLiftingRing.Cf p} : Function.Injective (ArtinGalois.Lift.toPadicAlgClosure E) := fun _ _ h => Subtype.ext h

theorem liftUnramifiedOffP_holds : LiftUnramifiedOffP := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 E r₀ r₁ h8 hL P hP hpP g hg
  have hfix : ∀ x ∈ Kf d7 d9.F ⊔ d6.Mt, g x = x := d9.large.1 P hP g hg
  have hδ : g (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) :=
    have hEk : d2.E ≤ d2.k := le_sup_left.trans le_sup_left
    hfix _ (kF_le_Kf d9 ((le_sup_left : d2.k ≤ d2.k ⊔ d9.F) (hEk (IntermediateField.mem_adjoin_simple_self ℚ _))))
  refine ⟨?_, hδ⟩
  have g1 : g ∈ Gal (d7.kk ⊔ d6.Mt) := mem_gal.2 fun x hx => hfix x (kk_sup_le_Kf_sup d9 hx)
  have g2 : g ∈ Gal (d2.k ⊔ d9.F) := mem_gal.2 fun x hx => hfix x (kF_le_Kf d9 hx)
  have h1 : d8.r0 g = 1 := h8.2.1 P hP hpP g ⟨hg.1, g1⟩
  obtain ⟨X, hX⟩ := hL.i0
  have h2 := hX g g2
  rw [h1, mul_one, mul_inv_cancel] at h2
  refine Units.ext (Matrix.ext fun i j => toPadicClosure_injective ?_)
  have := congrArg (fun Y : GL (Fin p) (Ql p) => Y.val i j) h2
  simp only [LocalLiftingRing.push, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
  rw [this, Units.val_one]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end ArtinGaloisProofs.B3pre2
