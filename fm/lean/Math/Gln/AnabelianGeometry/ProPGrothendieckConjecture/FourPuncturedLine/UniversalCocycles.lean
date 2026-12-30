import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CommutatorInKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative MvPowerSeries ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q)
theorem exists_series_cocycle_with_cusp_values {I : Type} {κ : Q →* MvPowerSeries I ℤ_[p]} (c : Continuous κ) (u v w : MvPowerSeries I ℤ_[p]) : ∃ z : Q → MvPowerSeries I ℤ_[p], Continuous z ∧
    (∀ x y, z (x * y) = z x + κ x * z y) ∧ z (S.c 0 (ofAdd 1)) = u ∧ z (S.c 1 (ofAdd 1)) = v ∧ z (S.c 3 (ofAdd 1)) = w := by
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace (MvPowerSeries I ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have : CompactSpace (⊤ : AddSubgroup (MvPowerSeries I ℤ_[p])) := isCompact_iff_compactSpace.1 isCompact_univ
  refine p0_ex S (A := ⊤) (fun _ _ _ => trivial) c ?_ trivial trivial trivial
  simpa [Function.comp_def] using ((WithPiTopology.continuous_C (σ := I) (R := ℤ_[p])).tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
theorem exists_universal_character_and_cocycles : ∃ κ : Q →* MvPowerSeries (Fin 2) ℤ_[p], Continuous κ ∧ κ (S.c 3 (ofAdd 1)) = 1 + X 0 ∧ κ (S.c 1 (ofAdd 1)) * (1 + X 0) = 1 ∧ κ (S.c 0 (ofAdd 1)) = 1 + X 1 ∧
    ∀ u v w, ∃ z : Q → MvPowerSeries (Fin 2) ℤ_[p], Continuous z ∧ (∀ x y, z (x * y) = z x + κ x * z y) ∧ z (S.c 0 (ofAdd 1)) = u ∧ z (S.c 1 (ofAdd 1)) = v ∧ z (S.c 3 (ofAdd 1)) = w := by
  obtain ⟨_, h, -⟩ := padicPowersInProPGroups_holds p
  obtain ⟨f, cf, hf⟩ := exists_padic_power_one_add_X (p := p) (0 : Fin 2)
  obtain ⟨g, cg, hg⟩ := exists_padic_power_one_add_X (p := p) (1 : Fin 2)
  obtain ⟨s, s0, s1, s3⟩ := p0_free S h 1 (ofAdd 1)⁻¹ (ofAdd 1)
  obtain ⟨t, t0, t1, t3⟩ := p0_free S h (ofAdd 1) 1 1
  have c : Continuous (f.comp s.toMonoidHom * g.comp t.toMonoidHom) := (cf.comp s.continuous_toFun).mul (cg.comp t.continuous_toFun)
  have e : ∀ q, (f.comp s.toMonoidHom * g.comp t.toMonoidHom) q = f (s q) * g (t q) := fun _ => rfl
  refine ⟨_, c, ?_, ?_, ?_, exists_series_cocycle_with_cusp_values S c⟩
  · rw [e, s3, t3, hf, map_one, mul_one]
  · rw [e, s1, t1, map_one g, mul_one, ← hf, ← map_mul, inv_mul_cancel, map_one]
  · rw [e, s0, t0, hg, map_one, one_mul]
end ProPGrothendieck.FourPuncturedLine
