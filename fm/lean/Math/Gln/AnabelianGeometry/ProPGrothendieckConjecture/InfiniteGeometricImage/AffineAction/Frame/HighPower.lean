import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.RootDifferences

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut Multiplicative
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ}
theorem small_automorphism_pow (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (n : ℕ) : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (s ^ n) := by
  have ad : ∀ {l}, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → ∀ a b : Y.Q, l (a * b) = l a + l b := fun z a b => by simpa using (z.2.2.2 a trivial b trivial).2
  have on : ∀ {l}, PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (1 : Y.Q) = 0 := fun z => by simpa using ad z 1 1
  refine ⟨continuous_coe_pow h.1 n, fun _ => .rfl, ?_⟩
  induction n with
  | zero => exact fun u _ => ⟨1, trivial, fun l z => by simp [on z]⟩
  | succ n i =>
    intro u _
    obtain ⟨v, -, i⟩ := i (s u) trivial
    obtain ⟨w, -, j⟩ := h.2.2 u trivial
    exact ⟨w * v, trivial, fun l z => by rw [pow_succ, MulAut.mul_apply, i l z, j l z, ad z]; ring⟩
theorem log_pow_eq_nsmul_log (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (n : ℕ) : lg (s ^ n) l = (n : ℂ_[p]) • lg s l := by
  obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen o
  obtain ⟨_, dd⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero hs cr 2
  exact funext fun y => ((dd l (logarithmCondition_mono (matrixLog_ho h) le le_rfl)).2.1 n y).limUnder_eq
theorem norm_unit_pow_sub_one_lt_one (nq : ‖(q : ℤ_[p]) - 1‖ < 1) (n : ℕ) : ‖((q ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < 1 :=
  (PadicInt.norm_lt_one_iff_dvd _).2 (((PadicInt.norm_lt_one_iff_dvd _).1 nq).trans (by simpa using sub_dvd_pow_sub_pow (q : ℤ_[p]) 1 n))
theorem fr_lq (nq : ‖(q : ℤ_[p]) - 1‖ < 1) (n : ℕ) : lm p (zC p (q ^ n : ℤ_[p]ˣ)) = n * lm p (zC p q) := by
  obtain ⟨c, a, e, -⟩ := fr_q nq
  have t := ((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp (isLog_pow a n)
  rw [map_nsmul, nsmul_eq_mul] at t
  rw [e]
  exact Tendsto.limUnder_eq (t.congr fun k => by simp; exact .inl rfl)
theorem line_generator_zpow (n : ℤ) : τ (ofAdd 1) ^ n = τ (ofAdd (n : ℤ_[p])) := by simp [← map_zpow, ← ofAdd_zsmul]
variable (tp : IsInfiniteTwistedPairMultiplier τ s q u)
include tp
theorem twisted_pair_pow (hs : Continuous s) {n : ℕ} (n0 : n ≠ 0) : IsInfiniteTwistedPairMultiplier τ (s ^ n) (q ^ n) (u ^ n) :=
  ⟨tp.1, hasMultiplier_pow tp.2.1 n, fun f => tp.2.2.1 (f.of_pow n0), (exists_pow_conj_line_eq_inner_mul_scaled tp hs n 1).imp fun d e => by rw [e, mul_one, Units.val_pow_eq_pow_val, mul_inv_cancel_right], tp.2.2.2.2⟩
theorem exists_high_pow_conj_line_eq_inner_mul_scaled (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (nq : ‖(q : ℤ_[p]) - 1‖ < 1) (o : IsOpen (U : Set Y.Q)) (z : ℤ_[p]) : ∃ a : ℕ, IsOpenInvariant (s ^ p ^ a) U ∧ ∃ d ∈ U, s ^ p ^ a * τ (ofAdd z) * (s ^ p ^ a)⁻¹ = conj d * τ (ofAdd ((q : ℤ_[p]) ^ p ^ a * z)) := by
  choose d hd using fun a : ℕ => exists_pow_conj_line_eq_inner_mul_scaled tp hs.1 (p ^ a) z
  obtain ⟨δ, -, hδ⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map d) (by simp)
  replace hδ : Tendsto d (hyperfilter ℕ) (𝓝 δ) := hδ
  have qt : Tendsto (fun a : ℕ => (q : ℤ_[p]) ^ p ^ a) atTop (𝓝 1) := by
    obtain ⟨c, a, -⟩ := fr_q nq
    exact tendsto_subtype_rng.2 ((tendsto_pow_prime_pow_one_of_isLog a).congr fun k => by simp)
  have lim := tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf hs
  have fx : ∀ y, τ (ofAdd z) y = δ * τ (ofAdd z) y * δ⁻¹ := fun y => by
    have R := (tp.1.tendsto (ofAdd (1 * z), y)).comp (((continuous_ofAdd.tendsto _).comp (qt.mul_const z)).prodMk_nhds (lim y))
    rw [one_mul] at R
    refine tendsto_nhds_unique ((lim (τ (ofAdd z) y)).mono_left Nat.hyperfilter_le_atTop) (((hδ.mul (R.mono_left Nat.hyperfilter_le_atTop)).mul hδ.inv).congr fun a => ?_)
    simpa using (DFunLike.congr_fun (hd a) ((s ^ p ^ a) y)).symm
  obtain rfl : δ = 1 := eq_of_conj_eq_conj (MulEquiv.ext fun y => by simpa using (fx ((τ (ofAdd z))⁻¹ y)).symm)
  obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen o
  obtain ⟨a, a1, a2⟩ := ((hδ.eventually (o.mem_nhds U.one_mem)).and ((eventually_pow_prime_pow_apply_mul_inv_mem hs cr).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact ⟨a, ⟨o, fun y => by rw [← inv_mul_cancel_right ((s ^ p ^ a) y) y, mul_mem_cancel_left (le (a2 y))]⟩, d a, a1, hd a⟩
end ProPGrothendieck.SO.A
