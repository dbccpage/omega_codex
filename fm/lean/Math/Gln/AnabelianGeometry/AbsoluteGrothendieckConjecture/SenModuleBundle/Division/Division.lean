import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Division.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity

namespace AbsoluteGrothendieck.SenModuleBundle.Div

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem sF_ne_zero_of_ds_eq_one (Y : leafFunctionData S L) : Y.sF ≠ 0 := by
  intro h
  have h1 := Y.leafDeriv_leafCoord
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem jt_prime_pow_mul_sF (Y : leafFunctionData S L) (n : ℕ) (hn : L.n0 ≤ n) :
    C ((p : Cp) ^ n) * Y.sF ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) ∧
      Y.jt n (C ((p : Cp) ^ n) * Y.sF) = S.mono 0 (X 0) := by
  have hp : ((p : Cp) ^ n) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hC : (C ((p : Cp) ^ n) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := MvPowerSeries.isRestricted_C _ _
  have hs := Y.leafCoord_mem _ (Y.rho_mem n)
  refine ⟨Subring.mul_mem _ hC hs, ?_⟩
  rw [Y.jt_mul n hn _ hC _ hs, Y.jt_C n hn, Y.levelRestriction_leafCoord n hn, mono_mul_mono_eq_mono_add_mul, add_zero, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ hp, map_one, one_mul]

theorem divisionFromRestrictions_holds (Y : leafFunctionData S L) : divisionFromRestrictions Y := by
  intro f hf ⟨n1, hn1, hF⟩
  have key : ∀ n, n1 ≤ n → ∃ q, q ∈ tateAlgebraEqualRadius Cp S.g (Y.rk n) ∧ f = Y.sF * q := by
    intro n hn
    have hn0 : L.n0 ≤ n := hn1.trans hn
    obtain ⟨F', hF'A, hfe⟩ := hF n hn
    obtain ⟨hsm, hjs⟩ := jt_prime_pow_mul_sF Y n hn0
    have hXA : S.mono 0 (X 0) ∈ S.A n ⊤ := hjs ▸ Y.levelRestriction_mem₂ n hn0 _ hsm
    have hC : (C ((p : Cp) ^ n) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rk n) := MvPowerSeries.isRestricted_C _ _
    refine ⟨C ((p : Cp) ^ n) * Y.k n F', Subring.mul_mem _ hC (Y.k_mem n hn0 F' hF'A), ?_⟩
    have h1 := Y.k_levelRestriction n hn0 f (hf _ (Y.rho_mem n))
    rw [hfe, Y.k_mul n hn0 _ hXA _ hF'A, ← hjs, Y.k_levelRestriction n hn0 _ hsm] at h1
    rw [← h1]
    ring
  obtain ⟨q, -, hq⟩ := key n1 le_rfl
  refine ⟨q, fun r hr => ?_, hq⟩
  have hev : ∀ᶠ n in Filter.atTop, r < Y.rk n := Y.rk_tend.eventually (lt_mem_nhds hr.2.1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨q', hq'm, hq'⟩ := key (max n1 N) (le_max_left _ _)
  have hqq : q = q' := mul_left_cancel₀ (sF_ne_zero_of_ds_eq_one Y) (hq.symm.trans hq')
  rw [hqq]
  exact mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hr).1 (hN _ (le_max_right _ _)).le hq'm

end

end AbsoluteGrothendieck.SenModuleBundle.Div
