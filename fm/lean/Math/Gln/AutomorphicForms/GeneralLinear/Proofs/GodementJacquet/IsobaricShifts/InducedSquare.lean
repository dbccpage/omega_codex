import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IsobaricShifts.DisjointSummability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.InducedSystemPowerSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem sq_congr {S : Finset (Pl k)} {a b : Sys k} (h : ∀ v ∉ S, a v = b v) (ha : RankinSelbergSquareSummable S a) : RankinSelbergSquareSummable S b := by
  intro s hs
  refine (ha s hs).congr fun p => ?_
  by_cases hp : p.1 ∈ S
  · simp only [lw, if_pos hp]
  · simp only [lw, if_neg hp, ps, h _ hp]

def IsPlaceFibreData (T : Pl k → Finset (Pl K)) : Prop := ∀ v : Pl k, (∀ w, w ∈ T v ↔ w.under (𝓞 k) = v) ∧
  ∑ w ∈ T v, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) = Module.finrank k K ∧
  (∀ w ∈ T v, 0 < w.asIdeal.ramificationIdx (𝓞 k)) ∧
  ∀ c : Sys K, ind k c v = ∑ w ∈ T v, (c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))

theorem card_le (hup : NumberFieldPlaces.St_up) (T : Pl k → Finset (Pl K)) (hT : IsPlaceFibreData T) (v : Pl k) :
    (T v).card ≤ Module.finrank k K ∧ ∀ w ∈ T v, w.asIdeal.inertiaDeg (𝓞 k) ≤ Module.finrank k K := by
  obtain ⟨-, hs, he, -⟩ := hT v
  refine ⟨?_, fun w hw => ?_⟩
  · rw [← hs, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w hw => Nat.mul_pos (he w hw) ((hup k K).2.2 w).1
  · rw [← hs]
    exact (Nat.le_mul_of_pos_left _ (he w hw)).trans (Finset.single_le_sum
      (f := fun w => w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k)) (fun _ _ => Nat.zero_le _) hw)

def PlacesDividingExponent (T : Pl k → Finset (Pl K)) (b : PlaceExponentPair k) : Finset (PlaceExponentPair K) :=
  ((T b.1).filter (fun w => w.asIdeal.inertiaDeg (𝓞 k) ∣ (b.2 : ℕ))).image
    (fun w => (w, Nat.toPNat' ((b.2 : ℕ) / w.asIdeal.inertiaDeg (𝓞 k))))

theorem mem_and_under_eq_and_inertiaDeg_mul_of_mem_Fb {T : Pl k → Finset (Pl K)} (hT : ∀ v w, w ∈ T v ↔ w.under (𝓞 k) = v)
    (hf : ∀ w : Pl K, 0 < w.asIdeal.inertiaDeg (𝓞 k)) {b : PlaceExponentPair k} {p : PlaceExponentPair K} (hp : p ∈ PlacesDividingExponent T b) :
    p.1 ∈ T b.1 ∧ p.1.under (𝓞 k) = b.1 ∧ p.1.asIdeal.inertiaDeg (𝓞 k) * (p.2 : ℕ) = b.2 := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hwT, hd⟩ := Finset.mem_filter.mp hw
  refine ⟨hwT, (hT _ _).mp hwT, ?_⟩
  show _ * ((Nat.toPNat' _ : ℕ+) : ℕ) = _
  rw [coe_toPNat_div b.2 (hf w) hd, Nat.mul_div_cancel' hd]

theorem ps_ind (hup : NumberFieldPlaces.St_up) (T : Pl k → Finset (Pl K)) (hT : IsPlaceFibreData T) (a : Sys K) (b : PlaceExponentPair k) :
    ps 1 (ind k a) b = ∑ p ∈ PlacesDividingExponent T b, ((p.1.asIdeal.inertiaDeg (𝓞 k) : ℕ) : ℂ) * ps 1 a p := by
  have hf : ∀ w : Pl K, 0 < w.asIdeal.inertiaDeg (𝓞 k) := fun w => ((hup k K).2.2 w).1
  rw [PlacesDividingExponent, Finset.sum_image (fun w _ w' _ h => (Prod.ext_iff.mp h).1), Finset.sum_filter]
  simp only [ps, one_mul]
  rw [(hT b.1).2.2.2 a, sum_map_pow_finset_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [psum_bind _ _ (hf w) b.2.pos]
  split_ifs with hd
  · rw [coe_toPNat_div b.2 (hf w) hd]
  · rfl

theorem prod_ind (hup : NumberFieldPlaces.St_up) (T : Pl k → Finset (Pl K)) (hT : IsPlaceFibreData T) (a : Sys K) (v : Pl k)
    (ha : ∀ w ∈ T v, ‖(a w).prod‖ = 1) : ‖(ind k a v).prod‖ = 1 := by
  have hf : ∀ w : Pl K, 0 < w.asIdeal.inertiaDeg (𝓞 k) := fun w => ((hup k K).2.2 w).1
  rw [(hT v).2.2.2 a]
  have : ∀ U : Finset (Pl K), U ⊆ T v →
      ‖(∑ w ∈ U, (a w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))).prod‖ = 1 := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert w U hw ih =>
      intro hU
      rw [Finset.sum_insert hw, Multiset.prod_add, norm_mul, norm_bind_nth _ (hf w),
        ha w (hU (Finset.mem_insert_self _ _)), ih ((Finset.subset_insert _ _).trans hU), one_mul]
  exact this _ subset_rfl

def gK (S : Finset (Pl K)) (a : Sys K) (s : ℝ) (p : PlaceExponentPair K) : ℝ :=
  ‖lw S (fun p => ps 1 a p * conj (ps 1 a p)) p‖ * Qp p ^ (-s)

theorem Qp_rpow_neg_nonneg (hq : NumberFieldPlaces.St_q1) (s : ℝ) {F : Type} [Field F] [NumberField F] (p : PlaceExponentPair F) : 0 ≤ Qp p ^ (-s) :=
  Real.rpow_nonneg (pow_nonneg (by have := (hq F).1 p.1; linarith) _) _

theorem gK_nonneg (hq : NumberFieldPlaces.St_q1) (S : Finset (Pl K)) (a : Sys K) (s : ℝ) (p : PlaceExponentPair K) : 0 ≤ gK S a s p :=
  mul_nonneg (norm_nonneg _) (Qp_rpow_neg_nonneg hq s p)

theorem norm_sq_mul_log_le_gK (hq : NumberFieldPlaces.St_q1) (hup : NumberFieldPlaces.St_up) {T : Pl k → Finset (Pl K)} (hTm : ∀ v w, w ∈ T v ↔ w.under (𝓞 k) = v)
    (S : Finset (Pl K)) (Sk : Finset (Pl k)) (hS : ∀ w ∈ S, w.under (𝓞 k) ∈ Sk) (a : Sys K) (s : ℝ) (b : PlaceExponentPair k)
    (hb : b.1 ∉ Sk) (p : PlaceExponentPair K) (hp : p ∈ PlacesDividingExponent T b) :
    ‖ps 1 a p‖ ^ 2 * (Real.log (q b.1) * Qp b ^ (-s)) ≤ gK S a s p := by
  have hf : ∀ w : Pl K, 0 < w.asIdeal.inertiaDeg (𝓞 k) := fun w => ((hup k K).2.2 w).1
  have hlv : 0 ≤ Real.log (q b.1) := Real.log_nonneg (by have := (hq k).1 b.1; linarith)
  have e := mem_and_under_eq_and_inertiaDeg_mul_of_mem_Fb hTm hf hp
  have hpS : p.1 ∉ S := fun h' => hb (by rw [← e.2.1]; exact hS _ h')
  have hu := (hup k K).2.2 p.1
  have eQ : Qp p = Qp b := by
    simp only [Qp]
    rw [hu.2, e.2.1, ← pow_mul, e.2.2]
  have eL : Real.log (q p.1) = (p.1.asIdeal.inertiaDeg (𝓞 k) : ℝ) * Real.log (q b.1) := by
    rw [hu.2, e.2.1, Real.log_pow]
  have h1 : Real.log (q b.1) ≤ (p.1.asIdeal.inertiaDeg (𝓞 k) : ℝ) * Real.log (q b.1) :=
    le_mul_of_one_le_left hlv (by exact_mod_cast hu.1)
  have hlp : 0 ≤ Real.log (q p.1) := Real.log_nonneg (by have := (hq K).1 p.1; linarith)
  have h2 : 0 ≤ ‖ps 1 a p‖ ^ 2 * Qp b ^ (-s) := mul_nonneg (by positivity) (Qp_rpow_neg_nonneg hq s b)
  unfold gK
  simp only [lw, if_neg hpS]
  rw [norm_mul_conj_mul_ofReal _ _ hlp, eL, eQ]
  calc ‖ps 1 a p‖ ^ 2 * (Real.log (q b.1) * Qp b ^ (-s)) = (‖ps 1 a p‖ ^ 2 * Qp b ^ (-s)) * Real.log (q b.1) := by ring
    _ ≤ (‖ps 1 a p‖ ^ 2 * Qp b ^ (-s)) * ((p.1.asIdeal.inertiaDeg (𝓞 k) : ℝ) * Real.log (q b.1)) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

theorem bd_b (hq : NumberFieldPlaces.St_q1) (hup : NumberFieldPlaces.St_up) (T : Pl k → Finset (Pl K)) (hT : IsPlaceFibreData T) (S : Finset (Pl K))
    (Sk : Finset (Pl k)) (hS : ∀ w ∈ S, w.under (𝓞 k) ∈ Sk) (a : Sys K) (s : ℝ) (b : PlaceExponentPair k) :
    ‖lw Sk (fun p => ps 1 (ind k a) p * conj (ps 1 (ind k a) p)) b‖ * Qp b ^ (-s) ≤
      ∑ p ∈ PlacesDividingExponent T b, (Module.finrank k K : ℝ) ^ 3 * gK S a s p := by
  have hf : ∀ w : Pl K, 0 < w.asIdeal.inertiaDeg (𝓞 k) := fun w => ((hup k K).2.2 w).1
  have hTm : ∀ v w, w ∈ T v ↔ w.under (𝓞 k) = v := fun v => (hT v).1
  by_cases hb : b.1 ∈ Sk
  · simp only [lw, if_pos hb, norm_zero, zero_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (gK_nonneg hq S a s p)
  have hlv : 0 ≤ Real.log (q b.1) := Real.log_nonneg (by have := (hq k).1 b.1; linarith)
  have hL : 0 ≤ Real.log (q b.1) * Qp b ^ (-s) := mul_nonneg hlv (Qp_rpow_neg_nonneg hq s b)
  have hcd := card_le hup T hT b.1
  have key : ‖ps 1 (ind k a) b‖ ^ 2 ≤ (Module.finrank k K : ℝ) ^ 3 * ∑ p ∈ PlacesDividingExponent T b, ‖ps 1 a p‖ ^ 2 := by
    rw [ps_ind hup T hT a b]
    exact cs_bound (PlacesDividingExponent T b) (fun p => ((p.1.asIdeal.inertiaDeg (𝓞 k) : ℕ) : ℂ)) (fun p => ps 1 a p) _
      (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcd.1))
      (fun p hp => by rw [Complex.norm_natCast]; exact_mod_cast hcd.2 _ (mem_and_under_eq_and_inertiaDeg_mul_of_mem_Fb hTm hf hp).1)
  simp only [lw, if_neg hb]
  rw [norm_mul_conj_mul_ofReal _ _ hlv]
  calc ‖ps 1 (ind k a) b‖ ^ 2 * Real.log (q b.1) * Qp b ^ (-s)
      = ‖ps 1 (ind k a) b‖ ^ 2 * (Real.log (q b.1) * Qp b ^ (-s)) := by ring
    _ ≤ ((Module.finrank k K : ℝ) ^ 3 * ∑ p ∈ PlacesDividingExponent T b, ‖ps 1 a p‖ ^ 2) * (Real.log (q b.1) * Qp b ^ (-s)) :=
        mul_le_mul_of_nonneg_right key hL
    _ = ∑ p ∈ PlacesDividingExponent T b, (Module.finrank k K : ℝ) ^ 3 * (‖ps 1 a p‖ ^ 2 * (Real.log (q b.1) * Qp b ^ (-s))) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (norm_sq_mul_log_le_gK hq hup hTm S Sk hS a s b hb p hp) (by positivity)

theorem eq_of_mem_Fb_of_mem_Fb (hup : NumberFieldPlaces.St_up) {T : Pl k → Finset (Pl K)} (hT : IsPlaceFibreData T) (b b' : PlaceExponentPair k) (p : PlaceExponentPair K)
    (hp : p ∈ PlacesDividingExponent T b) (hp' : p ∈ PlacesDividingExponent T b') : b = b' := by
  have hf : ∀ w : Pl K, 0 < w.asIdeal.inertiaDeg (𝓞 k) := fun w => ((hup k K).2.2 w).1
  have hTm : ∀ v w, w ∈ T v ↔ w.under (𝓞 k) = v := fun v => (hT v).1
  obtain ⟨-, e1, e2⟩ := mem_and_under_eq_and_inertiaDeg_mul_of_mem_Fb hTm hf hp
  obtain ⟨-, e1', e2'⟩ := mem_and_under_eq_and_inertiaDeg_mul_of_mem_Fb hTm hf hp'
  have h1 : b.1 = b'.1 := e1.symm.trans e1'
  have h2 : (b.2 : ℕ) = b'.2 := e2.symm.trans e2'
  exact Prod.ext h1 (PNat.eq h2)

theorem sq_ind (hq : NumberFieldPlaces.St_q1) (hup : NumberFieldPlaces.St_up) (T : Pl k → Finset (Pl K)) (hT : IsPlaceFibreData T) (S : Finset (Pl K))
    (Sk : Finset (Pl k)) (hS : ∀ w ∈ S, w.under (𝓞 k) ∈ Sk) (a : Sys K) (h : RankinSelbergSquareSummable S a) : RankinSelbergSquareSummable Sk (ind k a) := by
  intro s hs
  have hs' : Summable (gK S a s) := h s hs
  have hs3 : Summable (fun p => (Module.finrank k K : ℝ) ^ 3 * gK S a s p) := hs'.mul_left _
  exact summable_of_le_sum_pairwise_disjoint (fun p => (Module.finrank k K : ℝ) ^ 3 * gK S a s p)
    (fun b => ‖lw Sk (fun p => ps 1 (ind k a) p * conj (ps 1 (ind k a) p)) b‖ * Qp b ^ (-s)) (PlacesDividingExponent T)
    (fun p => mul_nonneg (by positivity) (gK_nonneg hq S a s p)) hs3 (eq_of_mem_Fb_of_mem_Fb hup hT)
    (fun b => mul_nonneg (norm_nonneg _) (Qp_rpow_neg_nonneg hq s b)) (fun b => bd_b hq hup T hT S Sk hS a s b)

end GeneralLinearForms.GodementJacquet.InducedSystemPowerSums
