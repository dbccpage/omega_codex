import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals
import Gln.GaussianModel.Foundations.Hecke.Main

noncomputable section

namespace Grand.FPrime
open NumberField Filter Topology GaussianFoundations.Ideles MeasureTheory
variable {F : Type} [Field F] [NumberField F] {P : FPrime F → Prop}

theorem hecke (h : ∀ᶠ 𝔭 in cofinite, P 𝔭) {V : Set (GaussianFoundations.Ideles.Class F)} (m : V ∈ 𝓝 1) :
    ∀ᶠ z in comap pos atTop, ∃ 𝔭 : FPrime F, P 𝔭 ∧ primeClass 𝔭.place * z⁻¹ ∈ V := by
  obtain ⟨O, sub, o, one⟩ := mem_nhds_iff.1 (inter_mem m ((continuous_pos.tendsto' 1 0 pos_one).eventually_const_lt neg_one_lt_zero))
  obtain ⟨f, e, zero, k, m⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := 1)) o.isClosed_compl (by simpa)
  have i : 0 < ∫ u, f u := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k (fun u => (m u).1) (x := 1) (by simp [e rfl])
  have good : ∀ᶠ v : Place F in cofinite, (pnorm v).Prime → ∃ 𝔭, P 𝔭 ∧ 𝔭.place = v := by
    filter_upwards [eventually_place F, ((eventually_cofinite.1 h).image place).eventually_cofinite_notMem] with v a b p
    exact (a p).imp fun 𝔭 e => ⟨by_contra fun n => b ⟨𝔭, n, e⟩, e⟩
  filter_upwards [(GaussianFoundations.equidistribution F f f.continuous k).eventually_ne i.ne',
    ((eventually_cofinite.1 good).eventually_all.2 fun v _ => eventually_gt_atTop (Real.log (pnorm v) + 1)).comap pos] with z ne far
  obtain ⟨v, m⟩ : ∃ v : DegOne F, primeClass v.1 * z⁻¹ ∈ O := by contrapose! ne; simp [fun v => zero (ne v)]
  have l : -1 < pos (primeClass v.1 * z⁻¹) := (sub m).2
  rw [pos_mul, pos_primeClass, pos_inv] at l
  obtain ⟨𝔭, p, e⟩ := not_not.1 (mt (far v.1) (by linarith)) v.2
  exact ⟨𝔭, p, e ▸ (sub m).1⟩

theorem exists_idele (h : ∀ᶠ 𝔭 in cofinite, P 𝔭) {y : Idele F} {O} (m : O ∈ 𝓝 y) :
    ∀ᶠ t in atTop, ∃ (𝔭 : FPrime F) (c : Fˣ), P 𝔭 ∧ ∃ x ∈ O, x * primeIdele 𝔭.place = realIdele F t * diag c := by
  have n := (QuotientGroup.isOpenMap_coe (N := IdeleGroup.principalSubgroup (𝓞 F) F)).image_mem_nhds
    (((continuous_inv.const_mul y).tendsto' 1 y (by simp)) m)
  have t : Tendsto (fun t => ((y⁻¹ * realIdele F t : Idele F) : GaussianFoundations.Ideles.Class F)) atTop (comap pos atTop) := tendsto_comap_iff.2 <|
    (tendsto_atTop_add_const_left _ (pos ((y⁻¹ : Idele F) : GaussianFoundations.Ideles.Class F)) tendsto_id).congr fun t => 
      ((pos_mul ((y⁻¹ : Idele F) : GaussianFoundations.Ideles.Class F) (real F t)).trans (congrArg _ (pos_real t))).symm
  filter_upwards [t.eventually (hecke h n)] with t ⟨𝔭, p, x, m, e⟩
  obtain ⟨c, e⟩ := QuotientGroup.eq.1 (show (x : GaussianFoundations.Ideles.Class F) = (primeIdele 𝔭.place * (y⁻¹ * realIdele F t)⁻¹ : Idele F) from e)
  refine ⟨𝔭, c, p, _, m, ?_⟩
  rw [show diag c = _ from e]
  have {G : Type} [CommGroup G] (y x a r : G) : y * x⁻¹ * a = r * (x⁻¹ * (a * (y⁻¹ * r)⁻¹)) := by
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel
  exact this y x (primeIdele 𝔭.place) (realIdele F t)

theorem norm_eq_adicAbv (v : Place F) (c : F) : ‖algebraMap F (v.adicCompletion F) c‖ = NumberField.HeightOneSpectrum.adicAbv F v c := FinitePlace.norm_embedding v c

theorem exists_integer {c : F} (h : ∀ v : Place F, ‖algebraMap F (v.adicCompletion F) c‖ ≤ 1) : ∃ a : 𝓞 F, (a : F) = c :=
  IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F c fun v => (v.valuedAdicCompletion_eq_valuation' c).ge.trans (mem_integers.2 (h v))

theorem dvd_of_norm_le {a b : 𝓞 F} (z : b ≠ 0) (h : ∀ v : Place F, ‖algebraMap F (v.adicCompletion F) a‖ ≤ ‖algebraMap F (v.adicCompletion F) b‖) : b ∣ a :=
  (exists_integer (c := (a / b : F)) fun v => by rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (h v) (norm_nonneg _)).imp fun c e =>
    RingOfIntegers.ext ((mul_div_cancel₀ (a : F) (b := (b : F)) (by simpa)).symm.trans (congrArg _ e.symm))

open Classical in
theorem exists_generator (h : ∀ᶠ 𝔭 in cofinite, P 𝔭) {N : ℕ} (z : N ≠ 0) {a : 𝓞 F} (u : IsCoprime a N) {x : mixedEmbedding.mixedSpace F} {U} (m : U ∈ 𝓝 x) :
    ∀ᶠ T : ℝ in atTop, ∃ (𝔭 : FPrime F) (ϖ : 𝓞 F), P 𝔭 ∧ 𝔭.place.asIdeal = .span {ϖ} ∧ (N : 𝓞 F) ∣ ϖ - a ∧ T⁻¹ • mixedEmbedding F ϖ ∈ U := by
  have le (v : Place F) (b : 𝓞 F) : ‖algebraMap F (v.adicCompletion F) b‖ ≤ 1 := algebraMap_mem_integral b v
  have one (v : Place F) (b : 𝓞 F) : ‖algebraMap F (v.adicCompletion F) b‖ = 1 ↔ b ∉ v.asIdeal := FinitePlace.norm_eq_one_iff_notMem F v b
  obtain ⟨w, ⟨w₁, w₂⟩, o⟩ := ((dense_pi .univ fun _ _ => dense_compl_singleton (0 : ℝ)).prod (dense_pi .univ fun _ _ => dense_compl_singleton (0 : ℂ))).inter_nhds_nonempty
    (interior_mem_nhds.2 m)
  obtain ⟨w, rfl⟩ : IsUnit w := Prod.isUnit_iff.2 ⟨Pi.isUnit_iff.2 fun i => Ne.isUnit (w₁ i trivial), Pi.isUnit_iff.2 fun i => Ne.isUnit (w₂ i trivial)⟩
  have mk (w) (f : ∀ v : Place F, v.adicCompletion F) (h : ∀ v, ‖f v‖ ≤ 1) : ∃ y : Adele F, arch y = w ∧ ∀ v, ev v y = f v :=
    ⟨withArch w (0, ⟨f, .of_forall fun v => mem_integers.2 (h v)⟩), arch_withArch .., fun _ => rfl⟩
  have (v : Place F) : ∃ f : v.adicCompletion F, ‖f‖ = 1 ∧ ‖f - algebraMap F _ a‖ ≤ ‖(N : v.adicCompletion F)‖ := by
    by_cases m : a ∈ v.asIdeal
    · obtain ⟨s, t, e⟩ := u
      have := (le v (1 - a)).trans ((one v N).2 fun n => v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ m) (Ideal.mul_mem_left _ _ n))).ge
      exact ⟨1, norm_one, by simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one, map_natCast] using this⟩
    · exact ⟨_, (one v a).2 m, by simp⟩
  choose f unit near using this
  obtain ⟨y, ya, yf⟩ := mk w.1 f fun v => (unit v).le
  obtain ⟨y', ya', yf'⟩ := mk w⁻¹.1 (fun v => (f v)⁻¹) (by simp [unit])
  obtain ⟨y, rfl⟩ : IsUnit y := .of_mul_eq_one y' (Adele.ext (by simp [ya, ya']) fun v => by
    rw [map_mul, yf, yf', map_one, mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [unit]))])
  have O : ∀ᶠ x : Idele F in 𝓝 y, arch x.1 ∈ U ∧ x.1 - algebraMap F _ a ∈ multiples F N ∧ ∀ v, ‖ev v x.1‖ = 1 := by
    have l : y.1 - algebraMap F _ a ∈ multiples F N := mem_multiples.2 fun v => by simpa only [map_sub, yf, ev_algebraMap] using near v
    refine (((continuous_arch.comp Units.continuous_val).tendsto' y _ ya).eventually_mem (mem_interior_iff_mem_nhds.1 o)).and
      ((((Units.continuous_val.tendsto y).sub_const (algebraMap F _ a)).eventually_mem ((isOpen_multiples z).mem_nhds l)).and ?_)
    filter_upwards [((continuous_mul_const y⁻¹).tendsto' y 1 (by simp)).eventually units_nhds] with x h v
    simpa only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, fin_eq_ev v y, yf, unit, inv_one, mul_one, fin_eq_ev v x] using h v
  have d : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  filter_upwards [(Real.tendsto_log_atTop.const_mul_atTop d).eventually (exists_idele (h.and (eventually_res (c := (N : 𝓞 F)) (by simpa))) O), eventually_gt_atTop 0]
    with T ⟨𝔭, c, ⟨p, large⟩, x, ⟨real, level, unit⟩, e⟩ pos
  have k (v) : algebraMap F _ c.1 = ev v x.1 * ev v (primeIdele 𝔭.place).1 := by
    have := congrArg (fun x : Idele F => ev v x.1) e
    simp only [Units.val_mul, map_mul, ev_realIdele, one_mul] at this; exact this.symm
  have at_p : ‖algebraMap F (𝔭.place.adicCompletion F) c.1‖ = ((𝔭.p : ℕ) : ℝ)⁻¹ := by rw [k, norm_mul, unit, norm_ev_primeIdele, pnorm_place, one_mul]
  have off (v) (n : v ≠ 𝔭.place) : algebraMap F _ c.1 = ev v x.1 := by rw [k, ev_primeIdele_ne n, mul_one]
  obtain ⟨ϖ, q⟩ := exists_integer (c := c.1) fun v => by
    obtain rfl | n := eq_or_ne v 𝔭.place
    exacts [at_p.trans_le (Nat.cast_inv_le_one _), by rw [off v n, unit]]
  rw [← q] at at_p off
  refine ⟨𝔭, ϖ, p, le_antisymm (fun b m => Ideal.mem_span_singleton.2 (dvd_of_norm_le (fun e => c.ne_zero (by simp [← q, e])) fun v => ?_))
    ((Ideal.span_singleton_le_iff_mem _).2 (by_contra fun n => 𝔭.p.2.ne_one (by simpa using at_p.symm.trans ((one ..).2 n)))), dvd_of_norm_le (by simpa) fun v => ?_, ?_⟩
  · obtain rfl | n := eq_or_ne v 𝔭.place
    · rw [at_p, norm_eq_adicAbv, adicAbv_place]; exact 𝔭.norm_le_of_res m
    · rw [off v n, unit]; exact le v b
  · obtain rfl | n := eq_or_ne v 𝔭.place
    · exact (le ..).trans ((one 𝔭.place N).2 large).ge
    · simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_natCast, ← off v n, ev_algebraMap] using level v
  · have := congrArg (fun x : Idele F => arch x.1) e
    simp only [Units.val_mul, map_mul, arch_realIdele, arch_primeIdele, mul_one] at this
    rwa [this, neg_div, mul_div_cancel_left₀ _ d.ne', Real.exp_neg, Real.exp_log pos, ← Algebra.smul_def, show arch (diag c).1 = _ from arch_algebraMap c.1, ← q] at real

end Grand.FPrime
