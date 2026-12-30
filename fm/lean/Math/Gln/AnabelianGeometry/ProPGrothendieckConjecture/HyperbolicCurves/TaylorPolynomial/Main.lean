import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V : X.ValuationRings}
def derivationTaylorPolynomial (D : Derivation (Qb p) X.Ω X.Ω) (V : X.ValuationRings) (u : X.Ω) (e : ℕ) (x : X.Ω) : X.Ω := ∑ j ∈ Finset.range e, X.c (X.ev V (D^[j] x) / j.factorial) * u ^ j
theorem valuation_sub_derivationTaylorPolynomial_le (v : IsPlaceTrivialOnConstants ℚ_[p] V) (D : Derivation (Qb p) X.Ω X.Ω) {L : IntermediateField (Qb p) X.Ω} {u : X.Ω} (h : isUniformizerOn L V u) (d : D u = 1)
    (k : ∀ x ∈ L, x ∈ V → D x ∈ L) (e : ℕ) : ∀ x ∈ L, x ∈ V → V.valuation (x - derivationTaylorPolynomial D V u e x) ≤ V.valuation u ^ e := by
  have := charZero_ambientField (X := X)
  have um : u ∈ V := (V.valuation_le_one_iff _).1 h.2.2.1.le
  induction e with
  | zero => exact fun x _ m => by simpa [derivationTaylorPolynomial] using m
  | succ e ih =>
    intro x o m
    have a := ih _ (k x o m) ((V.valuation_le_one_iff _).1 (by simpa [d] using valuation_derivation_le_uniformizer (isRationalPlace_of_place v) D h o m))
    have b : D (x - derivationTaylorPolynomial D V u (e + 1) x) = D x - derivationTaylorPolynomial D V u e (D x) := by
      rw [map_sub, derivationTaylorPolynomial, derivationTaylorPolynomial, Finset.sum_range_succ', map_add, map_sum]
      congr 1
      rw [pow_zero, mul_one, c_eq_algebraMap₂, D.map_algebraMap, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((j : X.Ω) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have f : ((j.factorial : ℕ) : X.Ω) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      rw [c_eq_algebraMap₂, ← Algebra.smul_def, D.map_smul, Derivation.leibniz_pow, d, Algebra.smul_def, Function.iterate_succ_apply, c_eq_algebraMap₂, Nat.factorial_succ]
      simp only [map_div₀, map_natCast, Nat.cast_mul, map_mul, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      field_simp
    by_cases z : x - derivationTaylorPolynomial D V u (e + 1) x = 0
    · simp [z]
    have l : V.valuation (x - derivationTaylorPolynomial D V u (e + 1) x) < 1 := by
      rw [derivationTaylorPolynomial, Finset.sum_range_succ', add_comm, ← sub_sub]
      refine V.valuation.map_sub_lt (by simpa using valuation_sub_placeValue_lt_one v m) ?_
      simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, map_mul]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (sum_mem fun j _ => mul_mem (c_mem_valuationSubring v _) (pow_mem um _)))).trans_lt h.2.2.1
    have c := valuation_logDeriv_eq_of_lt_one (isRationalPlace_of_place v) D h (sub_mem o (sum_mem fun j _ => mul_mem (L.algebraMap_mem _) (pow_mem h.1 j))) z l (by simp [d])
    change V.valuation (x - derivationTaylorPolynomial D V u (e + 1) x) * _ = _ * V.valuation (D (x - derivationTaylorPolynomial D V u (e + 1) x)) at c
    rw [d, map_one, mul_one, b] at c
    rw [c, pow_succ']
    exact mul_le_mul_right a _
def fixedFieldOfSubgroup (h : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) : IntermediateField (Qb p) X.Ω where
  carrier := {x | ∀ s ∈ J, s x = x}
  mul_mem' a b s m := by rw [map_mul, a s m, b s m]
  add_mem' a b s m := by rw [map_add, a s m, b s m]
  algebraMap_mem' a s m := (mem_Fx_insert_Cs_iff.1 (h m)).2 a
  inv_mem' x a s m := by rw [map_inv₀, a s m]
theorem taylorPoly_ord (hp : p ≠ 2) (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) (m : V ∈ X.PP t Bᶜ) (D : Derivation (Qb p) X.Ω X.Ω) (d : D t = 1) (e : ℕ) {x : X.Ω} (o : ∀ s ∈ J, s x = x) (k : x ∈ V) :
    V.valuation (x - derivationTaylorPolynomial D V (t - X.c (X.ev V t)) e x) ≤ V.valuation (t - X.c (X.ev V t)) ^ e := by
  have := charZero_ambientField (X := X)
  have le := re_le rc ft
  have h : isUniformizerOn (fixedFieldOfSubgroup le) V (t - X.c (X.ev V t)) := ⟨sub_mem (fun s a => (mem_Fx_insert_Cs_iff.1 (le a)).1) ((fixedFieldOfSubgroup le).algebraMap_mem _), sub_const_ne_zero_of_transcendental₂ rc.1 _, valuation_sub_placeValue_lt_one m.1 m.2.1,
    fun f a b => valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp rc ft m a b⟩
  have du : D (t - X.c (X.ev V t)) = 1 := by simp [c_eq_algebraMap₂, d]
  refine valuation_sub_derivationTaylorPolynomial_le m.1 D h du (fun y a b s c => ?_) e x o k
  have := valuation_derivation_le_uniformizer (isRationalPlace_of_place m.1) (hf2_D s D - D) h a b
  have e1 := hf2_D_apply (s := s) D (t - X.c (X.ev V t))
  have e2 := hf2_D_apply (s := s) D y
  rw [h.1 s c] at e1
  rw [a s c] at e2
  rw [Derivation.sub_apply, Derivation.sub_apply, e1, e2, du, map_one, sub_self, map_zero, le_zero_iff, map_eq_zero] at this
  exact sub_eq_zero.1 this
theorem taylorPoly_bd (hp : p ≠ 2) (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) {ρ : Qb p} {b G : X.Ω} (sh : IsSheetOverDisc X t B J V ρ b) (gr : ∀ W ∈ X.PP t Bᶜ, G ∈ W) :
    ∃ M : ℝ, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W G‖ ≤ M := by
  obtain ⟨c, ec, z, g⟩ := rankOnePlace_chart rc.1 (X.ev V t) sh.1 1 rankOnePlace_un1
  have h : PadicSimpsonCocycles.IsChartInSheetDisc t B J c V ρ b := ⟨sh, ft, rc, _, _, by simp, le_rfl, ec⟩
  have r0 := norm_pos_iff.2 sh.1
  have eT : c.τ 0 = X.c ρ⁻¹ * (t - X.c (X.ev V t)) := by
    rw [sub_eq_of_eq_add' ec, ← mul_assoc, ← map_mul, inv_mul_cancel₀ sh.1, map_one, one_mul]
  have Y : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ c.Y := fun W m => by
    have a := sub_mem m.1.2.1 (c_mem_valuationSubring m.1.1 (X.ev V t))
    refine ⟨m.1.1, eT ▸ mul_mem (c_mem_valuationSubring m.1.1 _) a, by simp [z], ?_, by simp [g]⟩
    rw [eT, place_ev_c_mul m.1.1 _ a, place_ev_sub m.1.1 m.1.2.1 (c_mem_valuationSubring m.1.1 _), placeValue_const m.1.1, norm_mul, norm_inv, inv_mul_le_one₀ r0]
    exact mem_closedBall_iff_norm.1 m.1.2.2
  obtain ⟨K, hK⟩ := rankOnePlace_bd padicSimpson_w0.gm hp z (fun W (m : W ∈ c.Y) => gr W (chartPlaces_subset_placesOver_compl h m)) padicSimpson_w0.ev
  exact ⟨K, fun W m => (hK W (Y W m)).2⟩
end
theorem orderOfZeroOfForms_holds : OrderOfZeroOfForms := by
  intro p _ X hp t B J Q _ _ _ _ _ _ π mp n G a D e d lg V m z
  have le := re_le mp.rc mp.ft
  obtain ⟨ρ, b, sh⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 t B J 0 1 mp.rc mp.ft).1 V m
  let H : Fin n → X.Ω := fun i => G i - derivationTaylorPolynomial D V (t - X.c (X.ev V t)) e (G i)
  have um : ∀ W ∈ X.PP t Bᶜ, ∀ j, (t - X.c (X.ev V t)) ^ j ∈ W := fun W w j => pow_mem (sub_mem w.2.1 (c_mem_valuationSubring w.1 _)) j
  have tm : ∀ W ∈ X.PP t Bᶜ, ∀ x, derivationTaylorPolynomial D V (t - X.c (X.ev V t)) e x ∈ W := fun W w x => sum_mem fun j _ => mul_mem (c_mem_valuationSubring w.1 _) (um W w j)
  have hm : ∀ i, ∀ W ∈ X.PP t Bᶜ, H i ∈ W := fun i W w => sub_mem ((lg i).2.1 W w) (tm W w _)
  have hj : ∀ i, H i ∈ fixedFieldOfSubgroup le := fun i => sub_mem (lg i).1 (sum_mem fun j _ => mul_mem ((fixedFieldOfSubgroup le).algebraMap_mem _)
    (pow_mem (sub_mem (show t ∈ fixedFieldOfSubgroup le from fun s a => (mem_Fx_insert_Cs_iff.1 (le a)).1) ((fixedFieldOfSubgroup le).algebraMap_mem _)) j))
  choose M hM using fun i => taylorPoly_bd hp mp.rc mp.ft sh (hm i)
  have Z := fun i => ze_holds₂ p X hp t B J V ρ b (H i) (M i) e mp.rc mp.ft sh (hj i) (hm i) (hM i) (taylorPoly_ord hp mp.rc mp.ft m D d e (lg i).1 ((lg i).2.1 V m))
  have E : ∀ W ∈ X.PP t Bᶜ, jt D G a W 0 = ∑ i, a i * X.ev W (H i) := fun W w => by
    have f : ∀ i, ((X.ev W (H i) : Qb p) : ℂ_[p]) = X.ev W (G i) - ∑ j ∈ Finset.range e, (X.ev V (D^[j] (G i)) : ℂ_[p]) * (X.ev W ((t - X.c (X.ev V t)) ^ j) / j.factorial : Qb p) := fun i => by
      rw [place_ev_sub w.1 ((lg i).2.1 W w) (tm W w _), coe_Qb_sub, derivationTaylorPolynomial, place_ev_sum w.1 _ _ fun j _ => mul_mem (c_mem_valuationSubring w.1 _) (um W w j), coe_Qb_eq_algebraMap (∑ _ ∈ _, _), map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [place_ev_c_mul w.1 _ (um W w j), ← coe_Qb_mul, coe_Qb_eq_algebraMap]
      congr 1; ring
    simp only [f, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_zero (s := Finset.range e), sub_zero]
    · rfl
    intro j k
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact mul_eq_zero_of_left (z j (Finset.mem_range.1 k)) _
  set K := ∑ i, ‖a i‖ * M i
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (r := min ‖ρ‖ (|K| + 1)⁻¹) (lt_min (norm_pos_iff.2 sh.1) (by positivity))
  have r2 := (r1.trans_le (min_le_left _ _)).le
  have r3 : K * ‖r‖ ≤ 1 := by
    have := (r1.trans_le (min_le_right _ _)).le
    rw [← one_div, le_div_iff₀ (by positivity)] at this
    nlinarith [le_abs_self K]
  refine ⟨r, b, (padicSimpson_areEdgeRepresentatives p X hp).2.2 t B J V ρ b sh V sh.2.1 r (norm_pos_iff.1 r0) r2, fun W w => ?_⟩
  have w' : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := ⟨PP_mono (Metric.closedBall_subset_closedBall r2) w.1, w.2⟩
  have A : ‖jt D G a W 0‖ * ‖ρ‖ ^ e ≤ K * ‖X.ev W t - X.ev V t‖ ^ e := by
    rw [E W ⟨w.1.1, w.1.2.1, (sh.2.2.2.1 _ w'.1.2.2).1⟩, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_assoc, mul_assoc, PadicComplex.norm_extends]
    exact mul_le_mul_of_nonneg_left (Z i W w') (norm_nonneg _)
  calc _ ≤ ‖jt D G a W 0‖ * ‖ρ‖ ^ e * ‖r‖ := by rw [pow_succ, ← mul_assoc]; gcongr
    _ ≤ K * ‖X.ev W t - X.ev V t‖ ^ e * ‖r‖ := by gcongr
    _ ≤ _ := by rw [mul_right_comm]; exact mul_le_of_le_one_left (by positivity) r3
end ProPGrothendieck.HyperbolicCurves
