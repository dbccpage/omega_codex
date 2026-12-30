import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.LineFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SubfieldSeriesRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TransportRankOne.Res Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val ThetaConnection IsEig shift onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cuspProjectorsExist_holds : CuspProjectorsExist p := by
  intro h R f n act N U T δ ρ lam H CC _ _ _ _ _ io F β ζ hβ hζ hio hF
  have Fn := (W71.Fn.fn_fun CC io h β hβ.1 hβ.2.1).1
  obtain ⟨i0, h0⟩ : ∃ i0, β (Pi.single i0 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hβ.2.2.1 (funext fun a => by rw [hβ.2.1 a]; simp [hc])
  have cv : ∀ g : PowerSeries CC, (∀ r, L0.Conv r g) → Hol β g := fun g hg r _ =>
    ⟨{0}, fun _ => g, by rw [Finset.sum_singleton, hβ.2.1 0]; simp [L0.expSeries_zero₅], fun _ _ => hg r⟩
  have hC : ∀ c : CC, Hol β (PowerSeries.C c) := fun c => cv _ fun _ => W72.conv_C c
  have hm : ∀ a b, Hol β a → Hol β b → Hol β (a * b) := fun a b ha hb r hr => (Fn r hr a b (ha r hr) (hb r hr)).2.1
  have fC : ∀ c ∈ F, ∀ m, PowerSeries.coeff m (PowerSeries.C c : PowerSeries CC) ∈ F := fun c hc m => by
    rw [PowerSeries.coeff_C]; split_ifs
    · exact hc
    · exact zero_mem F
  let K : Subring (Unit → PowerSeries CC) :=
    { carrier := {g | Hol β (g ()) ∧ ∀ m, PowerSeries.coeff m (g ()) ∈ F}
      mul_mem' := fun ha hb => ⟨hm _ _ ha.1 hb.1, fun m => by
        rw [Pi.mul_apply, PowerSeries.coeff_mul]; exact sum_mem fun q _ => mul_mem (ha.2 _) (hb.2 _)⟩
      add_mem' := fun ha hb => ⟨fun r hr => (Fn r hr _ _ (ha.1 r hr) (hb.1 r hr)).1, fun m => by
        rw [Pi.add_apply, map_add]; exact add_mem (ha.2 _) (hb.2 _)⟩
      one_mem' := ⟨by simpa using hC 1, by simpa using fC 1 (one_mem F)⟩
      zero_mem' := ⟨by simpa using hC 0, by simp⟩
      neg_mem' := fun ha => ⟨by simpa using hm _ _ (hC (-1)) ha.1, fun m => by
        rw [Pi.neg_apply, map_neg]; exact neg_mem (ha.2 _)⟩ }
  obtain ⟨T', e, h1, h2⟩ := graded_matrix_family_of_lines H hζ (fun _ : Unit => β) (fun _ => hβ) i0 (fun _ => h0) K (fun g hg _ => hg.1)
    (fun g hg => ⟨((W71.Fn.fn_fun CC io h β hβ.1 hβ.2.1).2.2.2.2.2.2.2.2.2 _ hg).1, fun m =>
      TransportRankOne.ConvergesOnOpenPolydisc₂.In_onS F io β (fun _ => hF _) g (fun _ => hio _) _⟩)
    ⟨cv _ fun _ => W72.conv_X, fun m => by
      rw [PowerSeries.coeff_X]; split_ifs
      · exact one_mem F
      · exact zero_mem F⟩
    (fun a => ⟨hC _, fC _ (hF a)⟩) (fun a _ => ⟨hC _, fC _ (inv_mem (hF a))⟩)
    (fun g hg => ⟨fun r hr => (Fn r hr _ _ (hg.1 r hr) (hg.1 r hr)).2.2.1, fun m => by
      rw [PowerSeries.coeff_derivative]
      exact mul_mem (hg.2 _) (add_mem (natCast_mem F m) (one_mem F))⟩)
    (fun g hg hX => ⟨hg (), fun m => by simpa only [PowerSeries.coeff_succ_X_mul] using hX.2 (m + 1)⟩)
  exact ⟨T' (), e (), { h2 () with inF := fun i j => (h1 i j).2 }⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
