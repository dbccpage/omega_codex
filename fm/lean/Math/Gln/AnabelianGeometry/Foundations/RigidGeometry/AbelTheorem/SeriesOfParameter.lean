import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.ShiftedSeriesProduct
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisor
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y1eSaB
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} (U : TiltedModelCover X Y) (j : Fin (r + 1))

theorem exists_eq_sum_smul_red_discRegular {h : U.L (X.w j).1} (hh : h ∈ DiscRegularSpan X B U.L j) : ∃ (q : ℕ) (cs : Fin q → B) (xs : Fin q → F),
    (∀ e, xs e ∈ DiscRegularFunctions X j) ∧ h = ∑ e, cs e • algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (xs e)) := by
  obtain ⟨q, cs, v, hv⟩ := Submodule.mem_span_set'.1 hh
  choose xs hxs hxe using fun e => (v e).2
  refine ⟨q, cs, xs, hxs, ?_⟩
  rw [← hv]
  exact Finset.sum_congr rfl fun e _ => by rw [← hxe e]

theorem series_sum_smul_red_eq {s : U.L (X.w j).1 → PowerSeries B}
    (hs1 : ∀ x ∈ DiscRegularFunctions X j, s (algebraMap _ _ (M.red (X.w j).1 x)) = DiscPowerSeries X U.rd j x)
    (hadd : ∀ h ∈ DiscRegularSpan X B U.L j, ∀ h' ∈ DiscRegularSpan X B U.L j, s (h + h') = s h + s h')
    (hsm : ∀ (c : B), ∀ h ∈ DiscRegularSpan X B U.L j, s (c • h) = c • s h)
    {q : ℕ} (cs : Fin q → B) (xs : Fin q → F) (hxs : ∀ e, xs e ∈ DiscRegularFunctions X j) :
    (∑ e, cs e • algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (xs e))) ∈ DiscRegularSpan X B U.L j ∧
    s (∑ e, cs e • algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (xs e))) = ∑ e, cs e • DiscPowerSeries X U.rd j (xs e) := by
  have hv : ∀ e, algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (xs e)) ∈ DiscRegularSpan X B U.L j :=
    fun e => Submodule.subset_span ⟨xs e, hxs e, rfl⟩
  obtain ⟨hm, hsum⟩ := sum_smul_mem_and_map_sum_smul _ s hadd hsm cs _ hv
  exact ⟨hm, by rw [hsum]; exact Finset.sum_congr rfl fun e _ => by rw [hs1 _ (hxs e)]⟩

theorem parameter_mem_and_discPowerSeries_eq_X : X.ta j ∈ DiscRegularFunctions X j ∧ DiscPowerSeries X U.rd j (X.ta j) = PowerSeries.X := by
  have hpl := (X.pl.2.2.2.2 j).2.2.2
  have hrd1 : U.rd 1 = 1 := by simpa using U.xt.2.1 1
  have hrd0 : U.rd 0 = 0 := by simpa using U.xt.2.1 0
  refine ⟨⟨((X.xp.2.2 (X.ta j)).2.2.2 j).1.2 fun n => ?_, fun n hn => ?_⟩, ?_⟩
  · rw [hpl, Pi.single_apply]; split_ifs <;> simp
  · rw [hpl, Pi.single_apply, if_neg (by omega)]; simp
  · ext n
    simp only [DiscPowerSeries, PowerSeries.coeff_mk, hpl, Pi.single_apply, PowerSeries.coeff_X]
    by_cases hn : n = 1
    · subst hn; simp [hrd1]
    · rw [if_neg (by exact_mod_cast hn), if_neg hn, hrd0]
end Y1eSaB
end PadicSections.G.LocalCurveModels
