import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.Subgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.LeafBundles.LeafBundleExample

theorem coboundary_bound_shift_invariant : coboundaryBoundShiftInvariant := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S _hB H a t c ht hR g hg k hk hk0 ε hε
  have hTg := expLattice_stable_subgroup p Cp G S
  have hFH : S.F' ≤ S.fix H := fun x hx σ hσ => (Subgroup.mem_inf.mp hσ).2 x hx
  have hOP : ∀ {f : S.PS}, f ∈ S.PolydiscTateAlgebra S.F' → f ∈ S.PolydiscTateAlgebra (S.fix H) := fun hf =>
    Subring.mem_inf.mpr ⟨(Subring.mem_inf.mp hf).1, fun I => hFH ((Subring.mem_inf.mp hf).2 I)⟩
  have hexp : ∀ x ∈ S.T, S.expLin (S.lin x) ∈ S.PolydiscTateAlgebra (S.fix H) := fun x hx =>
    hOP (AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_lin_mem_OP S hx)
  have hexp1 : ∀ x ∈ S.T, S.gauss (S.expLin (S.lin x)) ≤ 1 := fun x hx =>
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gauss_expLin_lin_le_one S ((AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation.mem_smallExponents_iff S).mp hx)
  set E := S.expLin (S.lin t) with hEdef
  have hE : E ∈ S.PolydiscTateAlgebra (S.fix H) := hexp t ht
  have hmt : -t ∈ S.T := hTg.2.2.1 t ht
  have hEm : S.expLin (S.lin (-t)) ∈ S.PolydiscTateAlgebra (S.fix H) := hexp (-t) hmt
  have hEEm : E * S.expLin (S.lin (-t)) = 1 := by
    rw [hEdef, ← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add, ← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add,
      add_neg_cancel]
    have : S.lin 0 = 0 := by
      have h := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add S 0 0
      rw [add_zero] at h
      have h2 : S.lin 0 + S.lin 0 - S.lin 0 = S.lin 0 - S.lin 0 := by rw [← h]
      simpa using h2
    rw [this, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero]
  have hgE : g * E ∈ S.PolydiscTateAlgebra (S.fix H) := mul_mem hg hE
  have hgle : S.gauss g ≤ S.gauss (g * E) := by
    have h1 : g = g * E * S.expLin (S.lin (-t)) := by rw [mul_assoc, hEEm, mul_one]
    have h2 : S.gauss (g * E * S.expLin (S.lin (-t))) =
        S.gauss (g * E) * S.gauss (S.expLin (S.lin (-t))) := AbsoluteGrothendieck.PadicPeriodAnalysis.R.gauss_mul_of_mem_OP₂ S hgE hEm
    have h3 := hexp1 (-t) hmt
    have h4 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.base_gauss_nonneg S (g * E)
    calc S.gauss g = S.gauss (g * E) * S.gauss (S.expLin (S.lin (-t))) := by rw [← h2, ← h1]
      _ ≤ S.gauss (g * E) * 1 := mul_le_mul_of_nonneg_left h3 h4
      _ = S.gauss (g * E) := mul_one _
  refine le_trans hgle (hR (g * E) hgE k hk hk0 ε ?_)
  intro σ hσ hσa
  have hσt : S.act σ t - t ∈ S.T := by
    rw [sub_eq_add_neg]; exact hTg.2.1 _ (hTg.2.2.2.1 σ t ht) _ hmt
  have hvec : S.act σ (a + t) - (a + t) = (S.act σ a - a) + (S.act σ t - t) := by
    rw [map_add]; abel
  have hσat : S.act σ (a + t) - (a + t) ∈ S.T := by rw [hvec]; exact hTg.2.1 _ hσa _ hσt
  have hact : S.semilinearActPowerSeries σ (g * E) = S.semilinearActPowerSeries σ g * S.expLin (S.lin (S.act σ t)) := by
    rw [← twistedPowerSeriesActionHom_eq, map_mul, twistedPowerSeriesActionHom_eq, twistedPowerSeriesActionHom_eq, hEdef, semilinearActPowerSeries_expLin]
  have hmul : S.expLin (S.lin (S.act σ t)) * S.expLin (S.lin (S.act σ a - a)) =
      E * S.expLin (S.lin (S.act σ (a + t) - (a + t))) := by
    rw [hEdef, ← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add, ← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add,
      ← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add, ← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add, hvec]
    congr 2; abel
  set Z := S.semilinearActPowerSeries σ g * S.expLin (S.lin (S.act σ (a + t) - (a + t))) * k - g * S.semilinearActPowerSeries σ k
    with hZ
  have hkey : S.semilinearActPowerSeries σ (g * E) * S.expLin (S.lin (S.act σ a - a)) * k - g * E * S.semilinearActPowerSeries σ k =
      E * Z := by
    rw [hact, hZ, mul_assoc (S.semilinearActPowerSeries σ g), hmul]; ring
  have hZm : Z ∈ S.PolydiscTateAlgebra (S.fix H) := by
    have h1 := AbsoluteGrothendieck.PadicPeriodAnalysis.R.semilinearActPowerSeries_mem_OP_fix S hσ hg
    have h2 := AbsoluteGrothendieck.PadicPeriodAnalysis.R.semilinearActPowerSeries_mem_OP_fix S hσ hk
    exact sub_mem (mul_mem (mul_mem h1 (hexp _ hσat)) hk) (mul_mem hg h2)
  rw [hkey, AbsoluteGrothendieck.PadicPeriodAnalysis.R.gauss_mul_of_mem_OP₂ S hE hZm]
  have h5 := hε σ hσ hσat
  have h6 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.base_gauss_nonneg S Z
  calc S.gauss E * S.gauss Z ≤ 1 * S.gauss Z := mul_le_mul_of_nonneg_right (hexp1 t ht) h6
    _ = S.gauss Z := one_mul _
    _ ≤ ε * S.gauss k * S.gauss (S.semilinearActPowerSeries σ k) := h5

end AbsoluteGrothendieck.UniformSenBounds.Core
