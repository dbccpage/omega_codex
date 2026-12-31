import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakLiftUnitarity₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem summable_comp_of_card_fiber_le {α β : Type*} (φ : α → β) (g : β → ℝ) (N : ℕ) (hg : ∀ b, 0 ≤ g b) (hs : Summable g)
    (hf : ∀ (F : Finset α) b, (F.filter (fun a => φ a = b)).card ≤ N) : Summable fun a => g (φ a) := by
  refine summable_of_sum_le (c := N * ∑' b, g b) (fun a => hg _) fun F => ?_
  rw [Finset.sum_comp g φ]
  calc ∑ b ∈ F.image φ, (F.filter (fun a => φ a = b)).card • g b ≤ ∑ b ∈ F.image φ, (N : ℝ) * g b := by
        apply Finset.sum_le_sum
        intro b _
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf F b) (hg b)
    _ = N * ∑ b ∈ F.image φ, g b := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun b _ => hg b)) (Nat.cast_nonneg _)

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

def ph (hup : NumberFieldPlaces.St_up) (p : PlaceExponentPair K) : PlaceExponentPair k :=
  (p.1.under (𝓞 k), ⟨p.1.asIdeal.inertiaDeg (𝓞 k) * p.2, Nat.mul_pos ((hup k K).2.2 p.1).1 p.2.pos⟩)

theorem exists_places_above_sum_ramification_inertia (hup : NumberFieldPlaces.St_up) (v : Pl k) : ∃ T : Finset (Pl K), (∀ w, w ∈ T ↔ w.under (𝓞 k) = v) ∧
    ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) = Module.finrank k K ∧
    ∀ w ∈ T, 0 < w.asIdeal.ramificationIdx (𝓞 k) := by
  obtain ⟨T, hT⟩ := (hup k K).1 {v}
  have hTv : ∀ w, w ∈ T ↔ w.under (𝓞 k) = v := fun w => by rw [hT w, Finset.mem_singleton]
  refine ⟨T, hTv, ?_, fun w _ => Ideal.ramificationIdx_pos _ _⟩
  have hpS : Ideal.map (algebraMap (𝓞 k) (𝓞 K)) v.asIdeal ≠ ⊥ := by
    intro h
    apply v.ne_bot
    have := Ideal.le_comap_map (f := algebraMap (𝓞 k) (𝓞 K)) (I := v.asIdeal)
    rw [h, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 K))] at this
    exact le_bot_iff.mp this
  have hlo : ∀ w ∈ T, w.asIdeal.LiesOver v.asIdeal := fun w hw => ⟨by rw [← (hTv w).mp hw]; rfl⟩
  have h1 : ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) =
      ∑ w ∈ T, (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
    apply Finset.sum_congr rfl
    intro w hw
    have := hlo w hw
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' v.asIdeal w.asIdeal hpS,
      Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal w.asIdeal]
  have himg : T.image (fun w : Pl K => w.asIdeal) = IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K) := by
    ext P
    rw [← Finset.mem_coe (s := IsDedekindDomain.primesOverFinset _ _),
      IsDedekindDomain.coe_primesOverFinset v.ne_bot, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, hlo w hw⟩
    · rintro ⟨hP, hPl⟩
      refine ⟨⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, (hTv _).mpr ?_, rfl⟩
      ext1
      rw [HeightOneSpectrum.under_asIdeal]
      exact (Ideal.over_def P v.asIdeal).symm
  rw [h1, ← Finset.sum_image (f := fun P => v.asIdeal.ramificationIdx' P * v.asIdeal.inertiaDeg' P)
    (fun x _ y _ h => HeightOneSpectrum.ext h), himg]
  exact Ideal.sum_ramification_inertia (𝓞 K) k K v.ne_bot

theorem fib_bd (hup : NumberFieldPlaces.St_up) (v : Pl k) : ∃ T : Finset (Pl K), (∀ w, w ∈ T ↔ w.under (𝓞 k) = v) ∧
    T.card ≤ Module.finrank k K ∧ ∀ w ∈ T, w.asIdeal.inertiaDeg (𝓞 k) ≤ Module.finrank k K := by
  obtain ⟨T, hT, hs, he⟩ := exists_places_above_sum_ramification_inertia (K := K) hup v
  have h1 : ∀ w ∈ T, w.asIdeal.inertiaDeg (𝓞 k) ≤ w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k) :=
    fun w hw => Nat.le_mul_of_pos_left _ (he w hw)
  refine ⟨T, hT, ?_, fun w hw => ?_⟩
  · rw [← hs, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w hw => Nat.mul_pos (he w hw) ((hup k K).2.2 w).1
  · rw [← hs]
    exact (h1 w hw).trans (Finset.single_le_sum (f := fun w => w.asIdeal.ramificationIdx (𝓞 k) * w.asIdeal.inertiaDeg (𝓞 k))
      (fun _ _ => Nat.zero_le _) hw)

theorem fib_card (hup : NumberFieldPlaces.St_up) (F : Finset (PlaceExponentPair K)) (b : PlaceExponentPair k) :
    (F.filter (fun p => ph hup p = b)).card ≤ Module.finrank k K := by
  obtain ⟨T, hT, hc, -⟩ := fib_bd (K := K) hup b.1
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) hc
  · intro p hp
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    exact Finset.mem_coe.mpr ((hT _).mpr (by rw [← hp']; rfl))
  · intro p hp p' hp' h
    have e := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have e' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
    have e2 : ((ph (k := k) hup p).2 : ℕ) = ((ph (k := k) hup p').2 : ℕ) := by rw [e, e']
    have e3 : p.1.asIdeal.inertiaDeg (𝓞 k) * (p.2 : ℕ) = p'.1.asIdeal.inertiaDeg (𝓞 k) * (p'.2 : ℕ) := e2
    have h' : p.1 = p'.1 := h
    rw [← h'] at e3
    exact Prod.ext h' (PNat.eq (Nat.eq_of_mul_eq_mul_left ((hup k K).2.2 p.1).1 e3))

theorem sq_res (hq : NumberFieldPlaces.St_q1) (hup : NumberFieldPlaces.St_up) (S : Finset (Pl k)) (S' : Finset (Pl K)) (a : Sys k) (A : Sys K)
    (hS : ∀ w ∉ S', w.under (𝓞 k) ∉ S) (hA : ∀ w ∉ S', A w = res K a w) (h : RankinSelbergSquareSummable S a) : RankinSelbergSquareSummable S' A := by
  intro s hs
  set g : PlaceExponentPair k → ℝ := fun p => ‖lw S (fun p => ps 1 a p * conj (ps 1 a p)) p‖ * Qp p ^ (-s) with hg
  have hQ : ∀ (F : Type) [Field F] [NumberField F] (p : PlaceExponentPair F), 0 ≤ Qp p ^ (-s) := fun F _ _ p =>
    Real.rpow_nonneg (pow_nonneg (by have := (hq F).1 p.1; linarith) _) _
  have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (norm_nonneg _) (hQ k p)
  have h1 : Summable fun p : PlaceExponentPair K => g (ph hup p) :=
    summable_comp_of_card_fiber_le _ g (Module.finrank k K) hg0 (h s hs) (fun F b => by convert fib_card (k := k) hup F b)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (hQ K p)) (fun p => ?_)
    (h1.mul_left (Module.finrank k K : ℝ))
  by_cases hw : p.1 ∈ S'
  · simp only [lw, if_pos hw, norm_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hg0 _)
  have hu := (hup k K).2.2 p.1
  have e1 : ps 1 A p = ps 1 a (ph hup p) := by
    simp only [ps, hA _ hw, res, Multiset.map_map, ph, Function.comp_def, PNat.mk_coe, one_mul, ← pow_mul]
  have e2 : Qp p = Qp (ph (k := k) hup p) := by
    simp only [Qp, ph, PNat.mk_coe, pow_mul]
    rw [hu.2]
  have e3 : Real.log (q p.1) = (p.1.asIdeal.inertiaDeg (𝓞 k) : ℝ) * Real.log (q (p.1.under (𝓞 k))) := by
    rw [hu.2, Real.log_pow]
  have e4 : lw S' (fun p => ps 1 A p * conj (ps 1 A p)) p =
      (p.1.asIdeal.inertiaDeg (𝓞 k) : ℂ) * lw S (fun p => ps 1 a p * conj (ps 1 a p)) (ph hup p) := by
    have hv : (ph hup p).1 ∉ S := hS _ hw
    simp only [lw, if_neg hw, if_neg hv]
    rw [e1, e3]
    show _ = _ * (_ * ((Real.log (q (p.1.under (𝓞 k))) : ℝ) : ℂ))
    push_cast
    ring
  rw [e4, e2, norm_mul, Complex.norm_natCast, mul_assoc]
  obtain ⟨T, hT, -, hd⟩ := fib_bd (K := K) hup (p.1.under (𝓞 k))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd p.1 ((hT _).mpr rfl)) (hg0 _)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → RankinSelbergIntegrals.SatakeTheoryBasicProperties → St_sq → CuspidalSumHasNoShift → SatakeUniqueness.SatakeParametersUnique₂ → ArchimedeanParameters.WeakLiftUnitary := by
  intro hq hup hapi hsq hno hsat k K _ _ _ _ _ f Y hf hY
  have hf' : {v | ¬ ∃ a, Sat v f.φ a}.Finite := hf
  have hY' : {w : Pl K | ¬ ∃ a, Sat (w.under (𝓞 k)) f.φ a ∧ Y.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))}.Finite := hY
  obtain ⟨S1, hS1⟩ := (hup k K).1 hf'.toFinset
  have ha : ∀ v, ∃ a, v ∉ hf'.toFinset → Sat v f.φ a := by
    intro v
    by_cases h : ∃ a, Sat v f.φ a
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (hf'.mem_toFinset.mpr h) h'⟩
  choose a ha using ha
  have hS : ∀ w ∉ S1 ∪ hY'.toFinset, w.under (𝓞 k) ∉ hf'.toFinset := fun w hw h =>
    hw (Finset.mem_union_left _ ((hS1 w).mpr h))
  have hYs : ∀ w ∉ S1 ∪ hY'.toFinset, Y.HasIsobaricSatakeParameters w (res K a w) := by
    intro w hw
    have h2 : w ∉ hY'.toFinset := fun h => hw (Finset.mem_union_right _ h)
    rw [hY'.mem_toFinset, Set.mem_ofPred_eq, not_not] at h2
    obtain ⟨a', h3, h4⟩ := h2
    have : a' = a (w.under (𝓞 k)) := hsat k f _ _ _ h3 (ha _ (hS w hw))
    rw [this] at h4; exact h4
  have hb : ∀ w, ∃ b : Fin Y.r → Multiset ℂ, w ∉ S1 ∪ hY'.toFinset → (∀ i, Sat w (Y.f i).φ (b i)) ∧
      res K a w = ∑ i, (b i).map fun z : ℂ => z * (q w ^ (-Y.x i) : ℝ) := by
    intro w
    by_cases h : w ∈ S1 ∪ hY'.toFinset
    · exact ⟨fun _ => 0, fun h' => absurd h h'⟩
    · obtain ⟨b, hb⟩ := hYs w h
      exact ⟨b, fun _ => hb⟩
  choose b hb using hb
  have hev : ∀ w ∉ S1 ∪ hY'.toFinset,
      IsobaricUniqueness.ev (Finset.univ.val.map fun i => (-Y.x i, fun w => b w i)) w = res K a w := by
    intro w hw
    rw [(hb w hw).2, IsobaricUniqueness.ev, Multiset.bind_map]
    rfl
  have hc : satakeSystemTheory.Cusp hf'.toFinset a := ⟨f, fun v hv => ha v hv⟩
  have h0 := hno K (S1 ∪ hY'.toFinset) (Finset.univ.val.map fun i => (-Y.x i, fun w => b w i)) ?_
    (sq_res hq hup _ _ a _ hS hev (hsq k _ a hc)) ?_
  · intro i
    have := h0 (-Y.x i, fun w => b w i) (Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩)
    exact neg_eq_zero.mp this
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨Y.f i, fun w hw => (hb w hw).1 i⟩
  · intro w hw
    rw [hev w hw, res, Multiset.prod_map_pow, Multiset.map_id', norm_pow, ((hapi k).nrm _ a hc _ (hS w hw)).1, one_pow]

end GeneralLinearForms.Proofs₂.WeakLiftUnitarity₂
