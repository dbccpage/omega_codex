import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.UnimodularInvariance

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU UltrafilterModuleSystem
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {z : Φ.T} {o : BoxSides c.b (Fin n)} {m : ℕ → ℕ} {et r : ℕ → ℝ} {v : Win c.F} (E : ScalePairCondition (c := c) et r)
variable {w : c.S.X (P v)}
theorem action_on_reading (hz : z ∈ c.Z) (O : Ord o m) (L : Le' (c := c) 3 (m ·) et) (L' : Le' (c := c) 1 (c.wt (Rc.pw v 1) ·) et) (Bd : Bud c.b et)
    (h : ∀ σ : ∀ j, c.Gx.ι j, o₁ c.S (ι := c.Fx) (κ := c.Fx) (P v) (fun j => c.pm K (θ j (σ j))) (ind c.S w) = ind c.S w)
    (h' : ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (t : ∀ j, (Mx g (o.𝔞 j))ˣ × (o.𝔞 j)ˣ), c.S.op (o.on (M := P v) fun j => tq v j (tens (t j).1.1 (t j).2.1)) (c.S.cp 1 w) = c.S.cp 1 w) :
    E.act (rd v z o) (E.red (c.S.cp 1 (ind c.S w))) = E.red (c.S.cp 1 (ind c.S w)) := by
  obtain ⟨u, B, p, a⟩ := c.Ω_gr z
  choose a' a using a
  have t₁ := (tameness_of_order O L L' Bd θ le_rfl (H := fun _ => 1) (H' := fun _ => 1) (.of_forall fun j => ⟨one_mul _, fun W r r' => and_self_iff.2 fun β _ => by
    rw [one_apply, apply_ite (MvPowerSeries.coeff β), MvPowerSeries.coeff_one]; split_ifs <;> simp⟩)).1
  have t₂ := (tameness_of_order O L L' Bd (fun _ _ => 1) p (.of_forall a)).1
  have t₃ := (tw_S hz O L Bd (FrameProductIndex v)).1
  rw [← act_congr E ((t₁.mul t₂).mul t₃) (t' := rd v z o) (.of_forall fun j => by
    rw [readingMatrix_eq_sheet, ← shM_mul]; simp only [← mul_kronecker_mul, map_one, affineActionMatrix_one, pm_one, one_mul, mul_one]; rfl), (E.act_mul _ _ (t₁.mul t₂) t₃).2, (E.act_mul _ _ t₁ t₂).2,
    act_one_kronecker_of_tame E t₃]
  exact (congrArg _ (act_Ω E u ((inv_ne_zero Complex.two_pi_I_ne_zero).isUnit.map MvPowerSeries.C) rfl t₂ h')).trans (act_θ E rfl t₁ h)
end Cx

end TranscendenceDegreeOne.E
