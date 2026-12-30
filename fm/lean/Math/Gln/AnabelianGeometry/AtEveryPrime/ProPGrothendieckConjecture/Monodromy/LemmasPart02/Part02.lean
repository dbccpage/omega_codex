import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part08


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset MvPowerSeries ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂ twistedCocycle_rel exists_cocycle_with_values₂ onePlusXMulPderiv)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor ac PreservesLinesSemilinearly od lf wg)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : Pt p h} {D : CharacterVariety.DerivationFamily p h}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} {g : G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p h)} {Y : Type} [Fintype Y] {A : G → Matrix Y Y (padicIntMvPowerSeries p h)} {δ : Y → padicIntMvPowerSeries p h}

theorem monodromy_lemma_of_finitelyGenerated_atEveryPrime (dg : K.ChainDegreesNonneg) : ZeroLocusAndDegreeAtOneAtEveryPrime := fun p _ G _ _ _ W X m y δ n sl v s => by
  obtain ⟨D, d, -⟩ := exists_dr_proj_eq_klD (p := p) (h := X.h)
  obtain ⟨w, l⟩ := sl_holds_atEveryPrime p G W X m y δ D n sl d
  obtain ⟨c, o⟩ := exists_isLineMultiplier v l s
  obtain ⟨a, b, e⟩ := count_by_orders X.ad d n.1 o v rfl (X.ak dg n m y δ sl) w
  refine ⟨a, c, o, b, e, fun f f0 q q0 r => ?_⟩
  have := uniqueFactorizationMonoid_series_ring (p := p) (h := X.h)
  obtain ⟨f, q, g, k, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors f f0 q
  have g0 := left_ne_zero_of_mul f0
  replace r e : c e * X.σ e f * q = f * X.σ e q := mul_left_cancel₀ (mul_ne_zero g0 ((map_ne_zero_iff _ (X.σ e).injective).2 g0)) (by have := r e; simp only [map_mul] at this; linear_combination this)
  choose u hu using fun e => (o.un e).dvd_mul_left.1 (k.dvd_of_dvd_mul_right ⟨_, r e⟩)
  have z := (level_zero_iff_constantCoeff (p := p) (h := X.h)).2 rfl
  obtain ⟨-, i, i1, i2⟩ := exists_ml_and_order_of_semiinvariant X.ad z (right_ne_zero_of_mul f0) hu
  obtain ⟨⟨A, t⟩, j, j1, j2⟩ := exists_ml_and_order_of_semiinvariant X.ad z (right_ne_zero_of_mul q0) (c := c * u) fun e => mul_left_cancel₀ (right_ne_zero_of_mul f0) (by rw [← r, hu, Pi.mul_apply]; ring)
  obtain ⟨x, x1⟩ := ENat.ne_top_iff_exists.1 (mt order_eq_top_iff.1 fun z => g0 (MvPowerSeries.ext fun e => IR.padicInt_to_padicComplex_injective ((congrArg (coeff e) (show X.φ g = 0 from z)).trans (by simp))))
  have := t.uq X.ad z j2 (GermWeightData.cg (GermWeightData.mul (b _ ⟨0, z⟩).1 i2) (.of_forall fun _ => (map_mul ..).symm))
  simp only [map_mul, order_mul, ← i1, ← j1, ← x1, ← Nat.cast_add, ENat.toNat_natCast]; omega

theorem monodromy_lemma_holds_atEveryPrime : ZeroLocusAndDegreeAtOneAtEveryPrime := monodromy_lemma_of_finitelyGenerated_atEveryPrime K.chainDegreesNonneg_holds

end ProPGrothendieck.MonodromyTensorLemmas.D
