import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.NearlyRegularModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.KernelBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SizeOneMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.SmoothComplexModule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

variable [NeZero d]

variable (X) in
theorem exists_unit (K : ℝ) : ∃ J ≥ (1 : ℝ), ∃ A > (0 : ℝ), ∀ {I : Type} {l : Filter I} [l.IsCountablyGenerated] {H : I → _} {t : ∀ i, Test (H i)} {D} {p : ∀ i, Deg (H i)} {a},
    (∀ᶠ i in l, X.IsBig (H i) ∧ IsAmple (X.self.all.rich (H i)) (p i) ∧ ∀ z ∈ D i, 0 ≤ z) → 0 ≤ a → (∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∀ᶠ i in l,
      ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (H i)⦄, IsFine (D i) (K • p i) E → HasModulus (p i) ω 1 E → |value (t i) E| ≤ a + ε) → Deep X l t D (J • p ·) (A * a) := by
  obtain ⟨J, one, unit⟩ := ((eventually_ge_atTop 1).and (Covers.exists_size_one X K)).exists
  have := cost_twist_constant_pos d d
  refine ⟨J, one, (d + 1) * cost d d, by positivity, fun {I l _ H t D p a} good a0 bound =>
    Short.deep_of_weight (good.mono fun _ k => (k.2.1.smul (one_pos.trans_le one)).nef) (by positivity) fun ω lim ε ε0 => ?_⟩
  filter_upwards [good, bound (Covers.tendsto_modulus (Short.tendsto_pushed lim d d) d 1) (ε / ((d + 1) * cost d d)) (by positivity)] with i ⟨big, am, nonneg⟩ bound Y E m m0 fine mod
  obtain ⟨F, rows, good, -, tame⟩ := Short.exists_image fine mod lim (.refl X) (Tests.Space.polar (H i)).2 am
    ((IsConvex.const_mul am.nef (sub_nonneg.2 one)).congr fun _ => by dsimp; ring)
  obtain ⟨T, x, y, chi⟩ := unit (E := F) (s := (d + 1) * cost d d * m) (Short.tendsto_pushed lim d d) big am nonneg (by positivity) (good (g := J • p i) (D := D i) (IsConvex.zero.congr fun _ => (sub_self _).symm) fun _ => id) tame
  rw [Transport.value, show E.obj.chi = _ from rows.symm.trans chi, map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (bound x y) (by positivity)).trans_eq (by field_simp)

omit [NeZero d] in
theorem reach_rows (E : Y.Cx H) (a v s) : Summit.Model.reach (Frame.rowsOf E) a (a + v) s = rank ((coh 0 E).act a (a + v) (Y.all.of v s)) :=
  (rank_act (RegularPairs.hasRows_rowModule _) rfl s).symm.trans (RegularPairs.rank_iso (RegularPairs.pointRowsModuleIso (coh 0 E)) ..).symm

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_plain {K : ℝ} (K0 : 0 ≤ K) : ∀ᶠ J : ℝ in atTop, ∀ {Y : X.Over} {H} {p : Deg H} {D ω θ η} {E : Y.Cx H}, X.IsBig H → IsAmple (X.self.all.rich H) p → 0 ≤ p.1 →
    AreSmall X.self D ((1 : ℝ) • p) → IsFine D (J • p) E → HasModulus p ω 1 E → Tendsto ω (𝓝[>] 0) (𝓝 0) → θ ∈ Set.Ioc 0 1 → 0 < η → cost d K * ω θ ≤ η / 2 →
      ∃ M : Y.Mod H, IsRough p K θ (cost d K) η M E.obj.chi ∧ (∀ ⦃g : Deg H⦄, g.1 ∈ D → ∀ a, Summit.Model.reach M a (a + g) 1 = 0) ∧
        ∀ a w : Deg H, In K p a → 0 ≤ w.1 → X.Effective (θ • p.1 - w.1) → dim M a ≤ Summit.Model.reach M a (a + w) 1 + η := by
  filter_upwards [Covers.exists_deep X K0, eventually_gt_atTop 0, eventually_ge_atTop (K + 1), (tendsto_id.const_mul_atTop (Layers.slight_pos d)).eventually_ge_atTop 1]
    with J deep J0 long wide Y H p D ω θ η E big am pos small fine mod lim mθ η0 thin
  have cp : Cvx p := am.nef
  have c0 := cost_twist_constant_pos d K
  obtain ⟨M, deep, -, N, f, g, null, bij⟩ := deep (Y := Y) big am fine mod lim
  have : IsIso ((GrMod.mapCoefficientsFunctor _ (toQuot Y.Cᵐᵒᵖ)).map f) := (GrMod.isIso_iff _).2 fun a =>
    Localization.inverts (toQuot _) (BigLength.null _).isoModSerre (f.app a) ⟨(Rate.elen_kernel_eq_Rk _).trans (null a).1, (Rate.elen_cokernel_eq_Rk _).trans (null a).2⟩
  let u : M.map (toQuot Y.Cᵐᵒᵖ) ⟶ (coh 0 E).map (isFinite _).ι := (GrMod.mapCoefficientsFunctor _ (toQuot _)).map g ≫ inv ((GrMod.mapCoefficientsFunctor _ (toQuot _)).map f) ≫
    (GrMod.mapCoefficientsFunctor _ (isFinite _).ι).map (RegularPairs.pointRowsModuleIso (coh 0 E)).inv
  replace thin : cost d K * thinAt p θ E ≤ η / 2 := by grw [mod.thin θ mθ, one_mul, thin]
  obtain ⟨S, i, h⟩ := RegularPairs.exists_ready (Y := Y) (E := E) (K := K) (D := D) (s := ⟨_, c0.le⟩) (η := ⟨η / 4, by positivity⟩) big am mθ.1.le pos ⟨(isThick_iff (Y := Y) am).1 fine.thick, fun y ⟨m, e⟩ => by
      rw [e]; exact (Frame.killedByEquation_iff (small _ m).1).1 (Short.annihilates_of_fine_sheaf fine big (am.smul J0) (by rw [smul_smul]; exact Values.small_of_le small cp wide) m), nofun⟩
    deep.plain (Frame.liftToModuleHom u) (fun a k => ⟨(fine.regular.irreg (k.mono cp long)).trans_le (NNReal.coe_nonneg _), by
      have := (ConcreteCategory.isIso_iff_bijective _).2 (bij a (k.mono cp (by simp)))
      have : IsIso (u.app a) := IsIso.comp_isIso' ((toQuot _).map_isIso (g.app a)) ((GrMod.isIso_iff _).1
        (IsIso.comp_isIso' IsIso.inv_isIso ((GrMod.mapCoefficientsFunctor _ (isFinite _).ι).mapIso (RegularPairs.pointRowsModuleIso (coh 0 E))).isIso_inv) a)
      have : Epi (u.app a) := @IsIso.epi_of_iso _ _ _ _ _ this
      exact le_of_eq_of_le ((Rate.elen_cokernel_eq_Rk _).symm.trans (Frame.null_liftToModuleHom u a)) bot_le⟩)
    (mul_le_of_le_one_right c0.le mod.size) (thin.trans_eq (show η / 2 = η / 4 + η / 4 by ring))
  have half : η / 4 + η / 4 ≤ η := by linarith
  refine ⟨S, ⟨h.plain, h.thick, ?_, h.size, fun a k => ⟨(h.kernels k).mono half, (h.grows k).trans_eq (congrArg _ (show 2 * (η / 4 + η / 4) = η by ring))⟩,
    h.worth.mono cp le_rfl half, h.parameterCondition K⟩, h.kills, fun a w k w0 eff => ?_⟩
  · obtain ⟨δ, δ0, narrow⟩ := (Covers.eventually_narrow am one_pos).exists
    obtain ⟨x, steady, x0, l⟩ := ((h.steady (-((2 : ℝ) • p))).dense_compl ℝ).exists_between δ0
    exact ⟨-(-((2 : ℝ) • p) + x • (convex P).polar H), (narrow.add (Cvx.polar.smul (sub_nonneg.2 l.le))).congr, (cp.add (Cvx.polar.smul x0.le)).congr,
      by rw [neg_neg]; exact not_not.1 steady⟩
  obtain ⟨t, unit, broad⟩ := eff Y
  have m : t ∈ Y.all.sec ↑(θ • p) := one_mul t ▸ broad.mem (D := θ • p.1) (cp.smul mθ.1.le) (by simpa) (Y.all.one le_rfl)
  have : HasLengths S := fun a => ⟨h.worth.1 a⟩
  have x := ker_le (b := a + w) i (h.injective a) 1
  have y := (RegularPairs.loss_rowsOf (E := E) (b := a + θ • p) cp k m unit).trans thin
  have z := rank_le_of_broad w0 m broad E a
  rw [← reach_rows, ← reach_rows] at z
  rw [Summit.Model.Over.loss_eq (Frame.finite_rowsOf E _) (Frame.finite_rowsOf E _)] at y
  linarith only [x, y, z, η0, Summit.Model.reach_le_right (a := a) (s := t) (Frame.finite_rowsOf E (a + θ • p))]

variable (X) in
theorem exists_enlarge : ∃ δ > (0 : ℝ), ∃ J ≥ (1 : ℝ), ∃ A > (0 : ℝ), ∀ {I : Type} {l : Filter I} [l.IsCountablyGenerated] {H : I → _} {t : ∀ i, Test (H i)} {D} {p e : ∀ i, Deg (H i)} {a b},
    (∀ᶠ i in l, X.IsBig (H i) ∧ IsFull X (p i) (t i) b ∧ AreSmall X.self (D i) (δ • p i) ∧ Cvx (e i) ∧ 0 ≤ (e i).1 ∧ X.Pseudo ((p i).1 - (e i).1)) → 0 ≤ a →
      (∀ᶠ ν : ℝ in 𝓝[>] 0, Deep X l t D (p + ν • e) a) → Deep X l t D (J • p ·) (A * a) := by
  obtain ⟨K, K3, A, A0, C, C0, rough⟩ := exists_rough d
  obtain ⟨W, plain⟩ := (exists_plain X (K := K) (by linarith)).exists
  obtain ⟨J, one, B, B0, unit⟩ := exists_unit X W
  have := cost_twist_constant_pos d K; have K0 : 0 < K := by linarith
  refine ⟨K⁻¹, by positivity, J, one, B * (A * cost d K), by positivity, fun {I l _ H t D p e a b} good a0 deep => ?_⟩
  rw [mul_assoc]
  refine unit (good.mono fun _ k => ⟨k.1, k.2.1.ample, (k.2.2.1 · · |>.1)⟩) (by positivity) fun ω lim ε ε0 => ?_
  obtain ⟨η, η0, cheap⟩ := (Short.eventually_mul_le (C * (a + b + 1)) ε0).exists_gt
  obtain ⟨θ, thin, mθ⟩ := (((lim.const_mul (cost d K)).eventually_le_const (u := η / 2) (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨ν, (ν0 : 0 < ν), deep, rough, tiny⟩ := (eventually_mem_nhdsWithin.and (deep.and ((rough θ mθ (cost d K) η η0).and
    ((Short.eventually_mul_le K (half_pos mθ.1)).filter_mono nhdsWithin_le_nhds)))).exists
  filter_upwards [good, rough deep a0] with i ⟨big, full, small, ce, e0, pseudo⟩ rough Y E fine mod
  obtain ⟨M, h, kills, inj⟩ := plain big full.ample full.nonneg (Values.small_of_le small full.ample.nef (inv_le_one_of_one_le₀ (by linarith))) fine mod lim mθ η0 thin
  have pos : 0 ≤ ν • (e i).1 := smul_nonneg ν0.le e0
  refine (rough big full small h (fun _ m _ _ => kills m _) (ce.smul ν0.le) pos ((pseudo.smul ν0.le).mono (smul_sub ..).le) fun a j k l => inj _ _ k (nsmul_nonneg pos j) ?_).trans (by linarith only [cheap])
  refine (pseudo (half_pos mθ.1) (Summit.Model.IsBig.smul ⟨full.ample.nef, full.nonneg, Covers.vol_pos big full.ample⟩ (half_pos mθ.1))).mono fun q => ?_
  have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right l ν0.le).trans tiny) (e0 q)
  simp; linarith only [this]

end FormsAsCovers.Summit.Far.Spare
