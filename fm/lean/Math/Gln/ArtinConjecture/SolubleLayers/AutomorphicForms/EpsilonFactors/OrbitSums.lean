import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.SchwartzDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.NeighbourhoodMajorant
noncomputable section
namespace ArtinSoluble.X.L7
open NumberField MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.Sv
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} {K : ℝ} {j : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k r → ℂ}

open ArtinGaloisProofs.SliceDerivativeRegularity (SliceWeightMajorant sliceWeightMajorant_nonneg W_mul_le W_nonneg Th_fin S0_meas)
namespace Orbit

theorem den {k : Type} [Field k] [NumberField k] (x : RamanujanSelberg.Ad k) :
    ∀ᶠ n : ℕ in atTop, ∀ w : RamanujanSelberg.Pl k, Valued.v ((n.factorial : w.adicCompletion k) * x.2 w) ≤ 1 := by
  have l (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : ∀ᶠ n : ℕ in atTop, n.factorial * y ∈ w.adicCompletionIntegers k := by
    have p := (FinitePlace.norm_lt_one_iff_mem k w _).2 w.asIdeal.absNorm_mem
    simp only [map_natCast] at p
    obtain ⟨m, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one p).mul_const y).eventually_mem
      ((AutomorphicRepresentationsGL.int_open w).mem_nhds (by simp))).exists
    filter_upwards [eventually_ge_atTop (w.asIdeal.absNorm ^ m)] with n le
    obtain ⟨c, e⟩ := Nat.dvd_factorial (Nat.pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot))) le
    rw [e, Nat.cast_mul, Nat.cast_pow, mul_right_comm]; exact mul_mem h (natCast_mem _ c)
  refine ((eventually_cofinite.1 x.2.2).eventually_all.2 fun w _ => l w (x.2 w)).mono fun n h w => ?_
  exact (em _).elim ((w.adicCompletionIntegers k).mul_mem _ _ (natCast_mem _ _)) (h w)

theorem exists_E (t : RamanujanSelberg.G k r) : ∃ R, 0 < R ∧ t ∈ SliceBoundedDenominatorSet R :=
  let ⟨n, h⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (den (t.1 i j)).and (den (t⁻¹.1 i j))).exists
  ⟨_, n.factorial_pos, fun w i j => ⟨(h i j).1 w, (h i j).2 w⟩⟩

theorem E_mul {R S : ℕ} {a b : RamanujanSelberg.G k r} (ha : a ∈ SliceBoundedDenominatorSet R) (hb : b ∈ SliceBoundedDenominatorSet S) : a * b ∈ SliceBoundedDenominatorSet (R * S) := fun w i j => by
  have key {R S : ℕ} {a b : RamanujanSelberg.G k r} (ha : a ∈ SliceBoundedDenominatorSet R) (hb : b ∈ SliceBoundedDenominatorSet S) : Valued.v (((R * S : ℕ) : w.adicCompletion k) * (cpt w (a * b)).val i j) ≤ 1 := by
    rw [(cpt w).map_mul, Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [Nat.cast_mul, mul_mul_mul_comm, Valuation.map_mul]; exact mul_le_one' (ha w i l).1 (hb w l j).1
  refine ⟨key ha hb, ?_⟩
  rw [mul_inv_rev, mul_comm R]; exact key (a := b⁻¹) (b := a⁻¹) (fun w i j => (hb w i j).symm) fun w i j => (ha w i j).symm

theorem le (hr : 1 ≤ r) (hK : 0 ≤ K) (hF : IsSchwartzSlice K j Sg F) (t : RamanujanSelberg.G k r) : ∃ (R : ℕ+) (C : ℝ), ∀ z, ‖F z‖ₑ ≤ .ofReal C * .ofReal (SliceWeightMajorant K R (t * z)) := by
  obtain ⟨C, hC⟩ := hF.dec
  obtain ⟨R, R0, hR⟩ := hF.supp
  obtain ⟨S, S0, hS⟩ := exists_E t
  obtain ⟨A, A1, hA⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun w =>
    (eventually_ge_atTop (ArtinGalois.KA.entrywiseNorm (cI w t))).and (eventually_ge_atTop (ArtinGalois.KA.entrywiseNorm (cI w t⁻¹))))).exists
  have inv (z : RamanujanSelberg.G k r) : SliceArchWeight K z⁻¹ = SliceArchWeight K z := Finset.prod_congr rfl fun _ _ => by rw [inv_inv, add_comm]
  refine ⟨⟨S * R, Nat.mul_pos S0 R0⟩, |C| * ∏ _w : InfinitePlace k, A ^ K, fun z => ?_⟩
  by_cases h : F z = 0
  · rw [h, enorm_zero]; exact bot_le
  have w := W_mul_le hr hK A1 (t * z)⁻¹ t hA
  rw [inv, mul_inv_rev, inv_mul_cancel_right, inv] at w
  show _ ≤ _ * ENNReal.ofReal (SliceWeightMajorant K (S * R) _)
  rw [← ENNReal.ofReal_mul' (sliceWeightMajorant_nonneg ..), ← ofReal_norm, SliceWeightMajorant, if_pos (E_mul hS (hR z h)), mul_one, mul_assoc]
  exact ENNReal.ofReal_le_ofReal ((hC [] (Nat.zero_le _) z).trans (mul_le_mul (le_abs_self C) w (W_nonneg ..) (abs_nonneg C)))

end Orbit

theorem IsSchwartzSlice.orbit (Z : Fix k r) (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hθ : ∀ R : ℕ, 0 < R → eLpNorm (SliceThetaMajorant Z K R) 2 (Z.μ.restrict Z.D) ≠ ⊤) (hF : IsSchwartzSlice K j Sg F) (g : RamanujanSelberg.G k r) :
    IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖F (u.1⁻¹ * a.1 * g)‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖F (u.1⁻¹ * a.1 * g)‖ := by
  have fin (R : ℕ+) := Th_fin Z hr hK R (hθ R R.pos) g
  constructor
  · obtain ⟨R, C, h⟩ := Orbit.le hr hK hF 1
    have : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩
    have c : Continuous F := (hF.sm [] (Nat.zero_le _)).1
    have m : Measurable fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖F (u.1⁻¹ * a.1 * g)‖ₑ :=
      .ennreal_tsum fun a => (c.comp ((continuous_subtype_val.inv.mul continuous_const).mul continuous_const)).measurable.enorm
    refine (integrable_toReal_of_lintegral_ne_top m.aemeasurable (ne_top_of_le_ne_top (ENNReal.mul_ne_top (@ENNReal.ofReal_ne_top C) (fin R)) ?_)).congr
      (.of_forall fun u => ENNReal.tsum_toReal_eq fun _ => enorm_ne_top)
    rw [ArtinGaloisProofs.SliceDerivativeRegularity.Th_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [one_mul] at h
    exact lintegral_mono fun u => (ENNReal.tsum_le_tsum fun a => h _).trans_eq ENNReal.tsum_mul_left
  intro u
  have := ae_restrict_neBot.2 (Z.one.trans_ne one_ne_zero)
  obtain ⟨v, s⟩ := (ae_all_iff.2 fun R : ℕ+ => ae_lt_top (S0_meas hr K R g) (fin R)).exists
  obtain ⟨R, C, h⟩ := Orbit.le hr hK hF (v.1⁻¹ * u.1)
  refine tsum_enorm_ne_top_iff_summable_norm.1 (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun a => h _))
  simp only [ENNReal.tsum_mul_left, ← mul_assoc, mul_inv_cancel_right]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (s R).ne

end ArtinSoluble.X.L7
