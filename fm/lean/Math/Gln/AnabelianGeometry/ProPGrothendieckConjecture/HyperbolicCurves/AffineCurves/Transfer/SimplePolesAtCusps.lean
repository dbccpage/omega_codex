import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.TwistedTransfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Generators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω} [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) L] {P : Place (Qb p) L} {W : X.ValuationRings} (hW : W.comap (algebraMap L _) = P.1)
include hW
theorem mem_iff_ord_nonneg₂ (x : L) : x.1 ∈ W ↔ 0 ≤ ord P x := by rw [← mem_iff_ord, ← hW]; rfl
theorem mem_iff_ord_nonneg_of_pow_eq {y : X.Ω} {q : ℕ} (q0 : q ≠ 0) {h : L} (e : y ^ q = h) : y ∈ W ↔ 0 ≤ ord P h := by
  rw [← mem_iff_ord_nonneg₂ hW, ← e, ← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le q0]
theorem root_mul_mem_iff_ord_nonneg {y : X.Ω} {q : ℕ} (q0 : q ≠ 0) {h z : L} (e : y ^ q = h) (y0 : y ≠ 0) (z0 : z ≠ 0) :
    (y * z ∈ W ↔ 0 ≤ ord P h + q * ord P z) ∧ (W.valuation (y * z) < 1 ↔ 0 < ord P h + q * ord P z) := by
  have h0 : h ≠ 0 := fun o => pow_ne_zero q y0 (by rw [e, o]; rfl)
  have o : ord P (h * z ^ q) = ord P h + q * ord P z := by rw [ord_mul _ h0 (pow_ne_zero _ z0), ord_pow]
  have e1 : (y * z) ^ q = (h * z ^ q : L) := by rw [mul_pow, e]; rfl
  refine ⟨o ▸ mem_iff_ord_nonneg_of_pow_eq hW q0 e1, ?_⟩
  rw [Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, mem_iff_ord_nonneg_of_pow_eq hW q0 (h := (h * z ^ q)⁻¹) (by rw [inv_pow, e1]; rfl), ord_inv, o]
  have : y * z ≠ 0 := mul_ne_zero y0 (by simpa using z0)
  simp only [this, false_or]; omega
theorem valuation_eq_uniformizer_zpow_ord {u f : L} (hu : IsUnif P u) (f0 : f ≠ 0) : W.valuation f = W.valuation u ^ ord P f := by
  have u0 : u ≠ 0 := hu.1
  have o : ord P (f / u ^ ord P f) = 0 := by rw [ord_div _ f0 (zpow_ne_zero _ u0), ord_zpow, ord_unif _ hu]; simp
  obtain ⟨a, b⟩ := root_mul_mem_iff_ord_nonneg hW (y := 1) one_ne_zero (h := 1) (z := f / u ^ ord P f) (by simp) one_ne_zero (div_ne_zero f0 (zpow_ne_zero _ u0))
  rw [ord_one, o, one_mul] at a b
  have := ((W.valuation_le_one_iff _).2 (a.2 (by simp))).eq_or_lt.resolve_right fun l => by simpa using b.1 l
  rw [show ((f / u ^ ord P f : L) : X.Ω) = f / u ^ ord P f from (map_div₀ (algebraMap L X.Ω) _ _).trans (congrArg _ (map_zpow₀ _ _ _)), map_div₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero _ (by simpa using u0))] at this
  exact this
theorem pow_dvd_sub_ord_of_canonical_generator (hp : p ≠ 2) (v : IsPlaceTrivialOnConstants ℚ_[p] W) {u : L} (hu : IsUnif P u) (un : IsUniformiserIn X L W u) {s : X.Au} (cg : IsCanonicalInertiaGenerator X L W s) {y : X.Ω} {M : ℕ} {h : L} (e : y ^ p ^ M = h) (y0 : y ≠ 0)
    {η : Qb p} (hy : X.c η * s y = y) {ε : ℤ} (hε : η * X.ζ M ^ ε = 1) : ((p ^ M : ℕ) : ℤ) ∣ ε - ord P h := by
  have h0 : h ≠ 0 := fun o => pow_ne_zero _ y0 (by rw [e, o]; rfl)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u : X.Ω) (Nat.pos_of_ne_zero (prime_pow_ne_zero₂ (p := p) M))
  have := apply_eq_pow_mul_of_valuation_pow_eq ev_holds₂ hp v (fun a => mem_Fx_iff_forall_apply_eq.1 cg.1 _ (L.algebraMap_mem a)) cg.2.1 (x := r) (y := y) (prime_pow_ne_zero₂ M) (k := ord P h)
    (fun z => hu.1 (Subtype.ext (by rw [← hr, z, zero_pow (prime_pow_ne_zero₂ M)]; rfl))) (by rw [e, hr, valuation_eq_uniformizer_zpow_ord hW hu h0])
    (by rw [e]; exact mem_Fx_iff_forall_apply_eq.1 cg.1 _ h.2) (by rw [hr]; exact mem_Fx_iff_forall_apply_eq.1 cg.1 _ u.2) (cg.2.2 u M r un hr)
  rw [this, ← mul_assoc, ← map_zpow₀, ← map_mul, mul_eq_right₀ y0, ← map_one X.c] at hy
  have z0 := (X.ep M).1.ne_zero (prime_pow_ne_zero₂ M)
  rw [← (X.ep M).1.zpow_eq_one_iff_dvd, zpow_sub₀ z0, div_eq_one_iff_eq (zpow_ne_zero _ z0)]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hε) (hε.trans (X.c.injective hy).symm)
theorem exists_ordw_dx_eq_ord_sub_one {τ : L} (ht : Transcendental (Qb p) τ.1) {B : Set (Qb p)} {w w' : X.Ω} (h : IsParameterWithDlog τ.1 B W w w') : ∃ ω : L, ω ≠ 0 ∧ w' = ω ∧ formOrder₂ P (dx (Qb p) L τ) = ord P ω - 1 := by
  rcases h with ⟨m, rfl, rfl⟩ | ⟨v, m, rfl, rfl⟩
  · have z : τ - algebraMap (Qb p) L (X.ev W τ) ≠ 0 := fun e => ht (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have := (root_mul_mem_iff_ord_nonneg hW (y := 1) one_ne_zero (h := 1) (by simp) one_ne_zero z).2.1 (by simpa [c_eq_algebraMap₂] using valuation_sub_placeValue_lt_one m.1 m.2.1)
    rw [ord_one] at this
    exact ⟨_, z, rfl, by rw [← (ordw_dx_eq_ord_sub_one P (by omega)).2]; simp⟩
  · rw [mem_iff_ord_nonneg₂ hW] at m
    exact ⟨-τ, neg_ne_zero.2 fun e => m (by rw [e, ord_zero]), rfl, by rw [ord_neg, (ordw_dx_eq_ord_sub_one P (by omega)).2]⟩
theorem coordinate_is_parameter_off_branch_set (hp : p ≠ 2) {τ : L} {B : Set (Qb p)} (rc : IsUnramifiedContinuousRep X τ.1 B (X.PointwiseFixingSubgroup L) (n := 0) 1) (m : W ∈ X.PP τ.1 Bᶜ) {u : L} (hu : IsUnif P u) (un : IsUniformiserIn X L W u) :
    formOrder₂ P (dx (Qb p) L τ) = 0 := by
  obtain ⟨ω, z, e, o⟩ := exists_ordw_dx_eq_ord_sub_one hW rc.1 (B := Bᶜ) (.inl ⟨m, rfl, rfl⟩)
  have l := (root_mul_mem_iff_ord_nonneg hW (y := 1) one_ne_zero (h := 1) (by simp) one_ne_zero z).2.1 (by simpa [← e] using valuation_sub_placeValue_lt_one m.1 m.2.1)
  rw [ord_one] at l
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ord P ω = n := ⟨(ord P ω).toNat, by omega⟩
  have := (((lp_cg padicSimpson_w0 p X hp L τ τ.2 rc.1 (gm_mem_of_rc rc) W m.1).2.2 u un).2.2 ω ω.2 n (by rw [valuation_eq_uniformizer_zpow_ord hW hu z, hn, zpow_natCast])).2 (by omega)
  suffices k : n = 1 by omega
  refine this.1.symm.trans (Subgroup.relIndex_eq_one.2 fun s hs => ⟨(rc.2.2.2.2.2.2 W m s ?_ hs.2).1, hs.2⟩)
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs.1
  rw [← e, map_sub, b, sub_left_inj] at a
  exact mem_Fx_insert_Cs_iff.2 ⟨a, b⟩
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q)
def cwR (G : X.Ω) : Prop := (∀ V : A.P, G ∈ V.1) ∧ ∀ V w w', IsParameterWithDlog A.t A.B V w w' → w' * G ∈ V ∧ (A.IsCuspPlace V ∨ V.valuation (w' * G) < 1)
variable {A}
theorem mem_fixing_coordinate_and_constants {g : X.Au} (hg : g ∈ A.J) : g ∈ X.PointwiseFixingSubgroup (insert A.t X.ConstantField₃) := mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (A.mp.ft hg), A.mp.rc.2.2.1 hg⟩
theorem cusp_smul₂ {g : X.Au} (hg : g ∈ A.J) {V : X.ValuationRings} (h : A.IsCuspPlace V) : A.IsCuspPlace (g • V) := by
  obtain ⟨v, s, hs, e, n⟩ := h
  refine ⟨Pl_smul_valuationSubring v g, g * s * g⁻¹, mul_mem (mul_mem hg hs) (inv_mem hg), by rw [mul_smul, inv_smul_smul, mul_smul, e], fun k => n ?_⟩
  rwa [A.mp.mul _ (mul_mem hg hs) _ (inv_mem hg), A.mp.mul _ hg _ hs, co_inv A.mp hg, conj_eq_one_iff] at k
theorem simplePolesAtCusps_apply {g : X.Au} (hg : g ∈ A.J) {G : X.Ω} (h : cwR A G) : cwR A (g G) := by
  have gi := mem_fixing_coordinate_and_constants (inv_mem hg)
  obtain ⟨g1, g2⟩ := mem_Fx_insert_Cs_iff.1 gi
  obtain ⟨g3, g4⟩ := mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_and_constants hg)
  refine ⟨fun V => by simpa using (apply_mem_smul_valuationSubring_iff (s := g)).2 (h.1 ⟨_, smul_mem_PP_of_mem_Fx_insert_Cs gi V.2⟩), fun V w w' m => ?_⟩
  have : IsParameterWithDlog A.t A.B (g⁻¹ • V) w w' ∧ g w' = w' := by
    rcases m with ⟨m, rfl, rfl⟩ | ⟨v, m, rfl, rfl⟩
    · have := ev_smul_apply_of_fixes_c m.1 g2 m.2.1
      rw [g1] at this
      exact ⟨.inl ⟨smul_mem_PP_of_mem_Fx_insert_Cs gi m, by rw [this], rfl⟩, by rw [map_sub, g3, g4]⟩
    · exact ⟨.inr ⟨Pl_smul_valuationSubring v _, fun k => m (apply_mem_smul_valuationSubring_iff.1 (g1.symm ▸ k)), rfl, rfl⟩, by rw [map_neg, g3]⟩
  obtain ⟨a, b⟩ := h.2 _ _ _ this.1
  rw [← this.2, ← map_mul, ← smul_inv_smul g V]
  exact ⟨apply_mem_smul_valuationSubring_iff.2 a, b.imp (cusp_smul₂ hg) valuation_smul_apply_lt_one_iff.2⟩
theorem fx_LO_eq_co_sub (hp : p ≠ 2) (O : OpenSubgroup Q) : X.PointwiseFixingSubgroup (A.LayerFunctionSet O.toSubgroup) = co_sub A.mp O.toSubgroup := by
  obtain ⟨-, L, -, a, b, -⟩ := exists_fg_intermediateField_fx_eq ev_holds₂ hp A.mp.rc.1 (J := co_sub A.mp O.toSubgroup) (fun _ h => mem_fixing_coordinate_and_constants h.1) (gm_mem_of_rc (co_rc0 A.mp O))
  rw [← a, b]; rfl
end
end ProPGrothendieck.HyperbolicCurves
