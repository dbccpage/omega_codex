import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.BracketSymbolStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ThickFamily

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem GZ_of_RP_PZ1_LZ1_IY : FamiliesFromGenerators₂ → GoodMovePointExists → BracketLeadingTerm → GoodnessSpecialisation → GoodThickeningExists := fun rp pz lz iy p _ X σ n _ _ _ _ ρ f => ⟨exists_thickening_of_isIntegralFamily rp f, fun M ρ' i _ h => by
  obtain ⟨Y, c, b⟩ := pz p n M.k (i + 1) M.o M.big
  have o : ∀ k l I, ‖(1 : Matrix n n (PS p Unit)) k l I‖ ≤ 1 := fun k l I => by
    change ‖MvPowerSeries.coeff I ((1 : Matrix n n (PS p Unit)) k l)‖ ≤ 1
    rw [one_apply, apply_ite (MvPowerSeries.coeff I), MvPowerSeries.coeff_one]
    split_ifs <;> simp
  have u : ∀ c k l I, ((MvPowerSeries.X () : PS p Unit) • (Y c).map MvPowerSeries.C) k l I = if I = .single () 1 then Y c k l else 0 := fun c k l I => by
    change MvPowerSeries.coeff I (MvPowerSeries.X () * MvPowerSeries.C (Y c k l)) = _
    simp [MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X]
  obtain ⟨α, ⟨a, e⟩, -⟩ := rp.1 p X Unit n (Sum.elim (fun c => 1 + (MvPowerSeries.X () : PS p Unit) • (Y c).map MvPowerSeries.C) 1 ∘ M.e.symm) fun j k l I => by
    rw [Function.comp_apply]
    obtain c | c := M.e.symm j
    · refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (o k l I) ((congrArg _ (u c k l I)).trans_le ?_)), ?_⟩
      · split_ifs
        exacts [b c k l, by simp]
      · rw [Sum.elim_inl, add_sub_cancel_left, u, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]; simp
    · exact ⟨o k l I, by rw [Sum.elim_inr, Pi.one_apply, sub_self]; exact norm_zero.trans_lt one_pos⟩
  obtain ⟨t, r, m, g⟩ := (iy p X Unit n α a M i).2 (lz p X M n α i Y a (fun c => ⟨by simpa using congrFun e (M.e (.inr c)), by simpa using congrFun e (M.e (.inl c))⟩) c)
  obtain ⟨s, m'⟩ := exists_isSpecialisationAt_of_thickening rp h (isIntegralFamily_of_isSpecialisationAt rp a m)
  exact (iy p X _ n ρ' h.1 M i).1 s r m' g⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
