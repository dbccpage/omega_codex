import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.PartialFourierSample
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Matrix
open ArtinSoluble.Z.K (psi idem Af Pl)
open ArtinSoluble.Z.K.Ad (ev val psi_spec)
open ArtinSoluble.X.Katz (SquareMatrix₂ IsSchwartzBruhat₂)
open ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral (J isInt_J schwartzBruhatMatrix)
open scoped Classical
namespace ArtinAllFieldsLemmas.DeformedThetaSumEntire

variable {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {h : SquareMatrix₂ 1 (Af K) → ℂ}

theorem psi_ne_zero (a : Af K) : psi K a ≠ 0 := fun e => by
  have := AddChar.map_add_eq_mul (psi K) a (-a)
  simp [e] at this

theorem J_smul (c : ℂ) {f : SquareMatrix₂ 1 (Af K) → ℂ} (hf : IsSchwartzBruhat₂ f) : J (fun u => c * f u) = c * J f :=
  isInt_J.smul c f hf

theorem J_sum {ι : Type} [Fintype ι] (f : ι → SquareMatrix₂ 1 (Af K) → ℂ) (hf : ∀ i, IsSchwartzBruhat₂ (f i)) :
    ∑ i, J (f i) = J (fun u => ∑ i, f i u) := by
  let L : schwartzBruhatMatrix K 1 →ₗ[ℂ] ℂ := ⟨⟨fun g => J g.1, fun a b => isInt_J.add _ _ a.2 b.2⟩, fun c a => isInt_J.smul c _ a.2⟩
  have := map_sum L (fun i => (⟨f i, hf i⟩ : schwartzBruhatMatrix K 1)) Finset.univ
  refine this.symm.trans (congrArg J ?_)
  funext u
  simp

theorem val_idem_mul {w : Pl K} (hw : w ∈ T) (x : Af K) : val w (idem T * x) = val w x := by
  rw [ArtinSoluble.Z.K.Ad.val_eq, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, if_pos hw, one_mul, ArtinSoluble.Z.K.Ad.val_eq]

theorem idem_mul_mem_integralAdeles₂ (P : Set (Pl K)) {z : Af K} (hz : z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) : idem P * z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
  intro w
  rw [ArtinSoluble.Z.K.Ad.val_eq, map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
  split_ifs
  · rw [one_mul]; exact hz w
  · simp

variable (s : IsSchwartzBruhat₂ h)
include s

theorem exists_nat_period : ∃ m : ℕ, m ≠ 0 ∧
    ∀ z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, ∀ y, h (y + sc ((m : Af K) * z)) = h y :=
  (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually (eventually_period s)).exists.elim fun j e => ⟨_, j.factorial_ne_zero, e⟩

theorem eventually_psi : ∀ᶠ a : Af K in 𝓝 0, ∀ y ∈ (fun y : SquareMatrix₂ 1 (Af K) => y 0 0) '' Function.support h,
    ∀ z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, psi K (-(idem T * y * (a * z))) = 1 := by
  have hU : {z : Af K | psi K z = 1} ∈ 𝓝 (0 : Af K) :=
    (psi_spec.1.isClopen_fiber 1).2.mem_nhds (AddChar.map_zero_eq_one _)
  have c : Continuous fun q : Af K × (Af K × Af K) => -(idem T * q.2.1 * (q.1 * q.2.2)) := by fun_prop
  have := ((cpt_supp s).prod (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K))).eventually_forall_of_forall_eventually
    (P := fun a q => psi K (-(idem T * q.1 * (a * q.2))) = 1) fun q _ => (c.tendsto' ((0 : Af K), q) 0 (by simp)) hU
  exact this.mono fun a ha y hy z hz => ha (y, z) ⟨hy, hz⟩

theorem exists_periodic : ∃ m : ℕ, m ≠ 0 ∧ ∀ (x : K) (a : 𝓞 K), sampleFunction T h (x + m * a) = sampleFunction T h x := by
  obtain ⟨j, e1, e2⟩ := (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually ((eventually_period s).and (eventually_psi (T := T) s))).exists
  refine ⟨_, j.factorial_ne_zero, fun x a => ?_⟩
  rw [sample_eq_selfDual_mul_haarIntegral s, sample_eq_selfDual_mul_haarIntegral s]
  congr 2; funext u
  have ha := ArtinSoluble.Z.K.Ad.alg_mem (k := K) a
  rw [map_add, map_mul, map_natCast, F_shift (h := h) (fun y => by rw [mul_left_comm]; exact e1 _ (idem_mul_mem_integralAdeles₂ _ ha) y)]
  by_cases z : F T h (algebraMap K (Af K) x) u = 0
  · simp [z]
  · rw [psi_eq (u 0 0) (algebraMap K (Af K) x) _, e2 _ (F_ne z) _ ha, mul_one]

theorem psi_of_ne {x : K} (ne : sampleFunction T h x ≠ 0) {m : ℕ}
    (hm : ∀ z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, ∀ y, h (y + sc ((m : Af K) * z)) = h y) {z : Af K} (hz : z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) :
    psi K (-(idem T * ((m : Af K) * z) * algebraMap K (Af K) x)) = 1 := by
  set a := algebraMap K (Af K) x
  set v : Af K := idem T * ((m : Af K) * z)
  rw [sample_eq_selfDual_mul_haarIntegral s] at ne
  have e : (fun u => F T h a (u + sc v)) = fun u => psi K (-(v * a)) * F T h a u := by
    funext u
    have q : idem Tᶜ * (u + sc v) 0 0 = idem Tᶜ * u 0 0 := by
      simp only [Matrix.add_apply, sc, Matrix.of_apply, v, mul_add]
      rw [← mul_assoc, mul_comm (idem Tᶜ) (idem T), mul_assoc, idem_compl, add_zero]
    by_cases i : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T
    · have i' : u + sc v ∈ ArtinSoluble.X.Katz.integralMatricesOff T := (mem_integralOutside_iff_idem_mul_mem T).2 (q ▸ (mem_integralOutside_iff_idem_mul_mem T).1 i)
      simp only [F, Set.indicator_of_mem i, Set.indicator_of_mem i']
      have h1 : h (sc (idem T * (u + sc v) 0 0 + idem Tᶜ * a)) = h (sc (idem T * u 0 0 + idem Tᶜ * a)) := by
        simp only [Matrix.add_apply, sc, Matrix.of_apply, v, mul_add, idem_idem]
        rw [add_right_comm]
        have := hm _ (idem_mul_mem_integralAdeles₂ T hz) (sc (idem T * u 0 0 + idem Tᶜ * a))
        rw [← sc_add, mul_left_comm] at this
        exact this
      rw [h1, mul_left_comm (psi K _), ← AddChar.map_add_eq_mul]
      congr 2
      simp only [Matrix.add_apply, sc, Matrix.of_apply, add_mul, mul_add, v, mul_assoc, idem_idem]
      ring
    · have i' : u + sc v ∉ ArtinSoluble.X.Katz.integralMatricesOff T := fun w => i ((mem_integralOutside_iff_idem_mul_mem T).2 (q ▸ (mem_integralOutside_iff_idem_mul_mem T).1 w))
      simp [F, Set.indicator_of_notMem i, Set.indicator_of_notMem i']
  have := isInt_J.inv (sc v) _ (schwartz_fourierIntegrand (T := T) s a)
  rw [e, J_smul _ (schwartz_fourierIntegrand s a)] at this
  exact mul_eq_right₀ (right_ne_zero_of_mul ne) |>.1 this

theorem exists_den : ∃ M : ℕ, M ≠ 0 ∧ ∀ x : K, sampleFunction T h x ≠ 0 → ∃ a : 𝓞 K, (a : K) = M * x := by
  obtain ⟨m, m0, hm⟩ := exists_nat_period s
  let S : AddSubgroup (Unit → Af K) := AddSubgroup.pi Set.univ fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toAddSubgroup
  have hS : (S : Set (Unit → Af K)) = Set.univ.pi fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)) := rfl
  have hc : IsCompact (S : Set (Unit → Af K)) := hS ▸ isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
  have ho : IsOpen (S : Set (Unit → Af K)) := hS ▸ isOpen_set_pi Set.finite_univ fun _ _ => ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂
  let Q : Set (Af K) := (fun q : (Unit → Af K) × Af K => q.1 () + (m : Af K) * (idem Tᶜ * q.2)) ''
    ({u | ∀ t ∈ S, psi K (u ⬝ᵥ t) = 1} ×ˢ ((fun y : SquareMatrix₂ 1 (Af K) => y 0 0) '' Function.support h))
  have cQ : IsCompact Q := ((ArtinSoluble.Z.K.Ad.perp S hc ho).1.prod (cpt_supp s)).image
    (((continuous_apply ()).comp continuous_fst).add (continuous_const.mul (continuous_const.mul continuous_snd)))
  have ev : ∀ᶠ a : Af K in 𝓝 0, ∀ q ∈ Q, a * q ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K :=
    cQ.eventually_forall_of_forall_eventually fun q _ =>
      (continuous_mul.tendsto' ((0 : Af K), q) 0 (zero_mul _)) (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.mem_nhds (zero_mem _))
  obtain ⟨j, hj⟩ := (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually ev).exists
  refine ⟨j.factorial * m, mul_ne_zero j.factorial_ne_zero m0, fun x ne => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, F T h (algebraMap K (Af K) x) u ≠ 0 := by
    by_contra e
    push Not at e
    apply ne
    rw [sample_eq_selfDual_mul_haarIntegral s, funext e]
    have j0 := J_smul (0 : ℂ) (schwartz_fourierIntegrand (T := T) s 0)
    simp only [zero_mul] at j0
    rw [j0, mul_zero]
  have key : (m : Af K) * algebraMap K (Af K) x ∈ Q := by
    refine ⟨(fun _ => (m : Af K) * (idem T * algebraMap K (Af K) x), _), ⟨fun t ht => ?_, F_ne hu⟩, ?_⟩
    · have := psi_of_ne s ne hm (neg_mem (ht () trivial))
      rw [← this]
      congr 1
      simp [dotProduct]
      ring
    · dsimp only
      rw [mul_add (idem Tᶜ), ← mul_assoc (idem Tᶜ) (idem T), mul_comm (idem Tᶜ) (idem T), mul_assoc (idem T), idem_compl, zero_add]
      have : idem Tᶜ * (idem Tᶜ * algebraMap K (Af K) x) = idem Tᶜ * algebraMap K (Af K) x := idem_idem Tᶜ _
      rw [this, ← mul_add, idem_split]
  have := hj _ key
  rw [← mul_assoc, ← Nat.cast_mul, ← map_natCast (algebraMap K (Af K)), ← map_mul] at this
  obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem this
  exact ⟨a, ha⟩

theorem exists_bound : ∃ B : ℝ, ∀ x : K, ‖sampleFunction T h x‖ ≤ B := by
  obtain ⟨M, M0, hM⟩ := exists_den (T := T) s
  obtain ⟨m, m0, hm⟩ := exists_periodic (T := T) s
  let I : Ideal (𝓞 K) := Ideal.span {((M * m : ℕ) : 𝓞 K)}
  have : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _
    (by rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; exact mul_ne_zero M0 m0)
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : 𝓞 K ⧸ I => ‖sampleFunction T h ((q.out : K) / M)‖
  refine ⟨max B 0, fun x => ?_⟩
  by_cases z : sampleFunction T h x = 0
  · simp [z]
  obtain ⟨a, ha⟩ := hM x z
  obtain ⟨c, hc⟩ : ((M * m : ℕ) : 𝓞 K) ∣ a - (Ideal.Quotient.mk I a).out :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _).symm)
  have ex : x = ((Ideal.Quotient.mk I a).out : K) / M + m * c := by
    have := congrArg (algebraMap (𝓞 K) K) hc
    simp only [map_sub, map_mul, map_natCast, ha, Nat.cast_mul] at this
    have : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0
    field_simp
    linear_combination ‹(M : K) * x - _ = _›
  rw [ex, hm]
  exact (hB _).trans (le_max_left _ _)

theorem sample_zero_eq_zero {w : Pl K} (hw : w ∉ T) (supp : ∀ y, h y ≠ 0 → val w (y 0 0) = 1) : sampleFunction T h 0 = 0 := by
  have e : F T h (0 : Af K) = fun u => (0 : ℂ) * F T h (0 : Af K) u := by
    funext u
    rw [zero_mul]
    by_contra ne
    obtain ⟨y, hy, e⟩ := F_ne ne
    have := supp y hy
    rw [show y 0 0 = _ from e, mul_zero, add_zero, ArtinSoluble.Z.K.Ad.val_eq, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, if_neg hw, zero_mul, map_zero] at this
    exact zero_ne_one this
  rw [sample_eq_selfDual_mul_haarIntegral s, map_zero, e, J_smul _ (schwartz_fourierIntegrand s 0)]
  simp

omit s in
theorem exists_killer {w : Pl K} (hw : w ∈ T) {m : ℕ} (_m0 : m ≠ 0) {y : Af K} (hy : val w y = 1) :
    ∃ e : K, idem Tᶜ * algebraMap K (Af K) (e / m) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ∧
      psi K (-(idem T * y * algebraMap K (Af K) e)) ≠ 1 := by
  by_contra no
  push Not at no
  let U : Set (Af K) := (fun z => idem Tᶜ * (z * algebraMap K (Af K) ((m : K)⁻¹))) ⁻¹' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K))
  have oU : IsOpen U := ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage (continuous_const.mul (continuous_id.mul continuous_const))
  have cC : IsClosed {z : Af K | psi K (-(idem T * y * z)) = 1} :=
    (psi_spec.1.isClopen_fiber 1).1.preimage (continuous_const.mul continuous_id).neg
  have d : DenseRange (algebraMap K (Af K)) := ArtinSoluble.Z.K.Ad.denseRange_algebraMap
  have sub := ArtinSoluble.Z.K.Ad.of_dense d oU cC fun e he => no e (by
    have he' : idem Tᶜ * (algebraMap K (Af K) e * algebraMap K (Af K) ((m : K)⁻¹)) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := he
    rwa [← map_mul, ← div_eq_mul_inv] at he')
  have all : ∀ a : Af K, psi K (idem T * y * a) = 1 := fun a => by
    have mem : idem T * -a ∈ U := by
      show idem Tᶜ * (idem T * -a * _) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K
      rw [mul_assoc, ← mul_assoc, mul_comm (idem Tᶜ) (idem T), mul_assoc, idem_compl]
      exact zero_mem _
    have : psi K (-(idem T * y * (idem T * -a))) = 1 := sub mem
    rw [← this]
    congr 1
    calc idem T * y * a = idem T * (y * a) := mul_assoc _ _ _
      _ = idem T * (idem T * (y * a)) := (idem_idem T _).symm
      _ = _ := by ring
  let S : AddSubgroup (Unit → Af K) := AddSubgroup.pi Set.univ fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toAddSubgroup
  have hS : (S : Set (Unit → Af K)) = Set.univ.pi fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)) := rfl
  have hc : IsCompact (S : Set (Unit → Af K)) := hS ▸ isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
  have ho : IsOpen (S : Set (Unit → Af K)) := hS ▸ isOpen_set_pi Set.finite_univ fun _ _ => ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂
  obtain ⟨π, hπ, π0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have mem := (ArtinSoluble.Z.K.Ad.perp S hc ho).2.2 (fun _ => idem T * y * algebraMap K (Af K) ((π : K)⁻¹)) fun u _ => by
    rw [← all (u () * algebraMap K (Af K) ((π : K)⁻¹))]
    congr 1
    simp [dotProduct]
    ring
  have le : val w (idem T * y * algebraMap K (Af K) ((π : K)⁻¹)) ≤ 1 := mem () trivial w
  rw [map_mul, val_idem_mul hw, hy, one_mul, ArtinSoluble.Z.K.Ad.val_alg, map_inv₀] at le
  have lt : w.valuation K (π : K) < 1 := (w.valuation_lt_one_iff_mem π).2 hπ
  exact absurd le (not_le.2 ((one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 (by simpa using π0)))).2 lt))

omit s in
theorem comb_mem {ι : Type} [Fintype ι] (c : ι → ℕ) (e : ι → K) {m : ℕ} (m0 : m ≠ 0)
    (he : ∀ i, idem Tᶜ * algebraMap K (Af K) (e i / m) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) :
    ∃ z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, idem Tᶜ * algebraMap K (Af K) (∑ i, (c i : K) * e i) = (m : Af K) * z := by
  refine ⟨_, sum_mem (t := Finset.univ) fun i _ => mul_mem (natCast_mem _ (c i)) (he i), ?_⟩
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← mul_div_cancel₀ (e i) (Nat.cast_ne_zero.2 m0 : (m : K) ≠ 0), map_mul, map_mul, map_natCast, map_natCast]
  ring

omit s in
theorem char_zero {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (χ : ι → ℂ) (b : ι) (hb : χ b ≠ 1) (hN : χ b ^ N = 1) :
    ∑ a : ι → Fin N, ∏ y, χ y ^ (a y : ℕ) = 0 := by
  rw [← Fintype.prod_sum (fun y => fun i : Fin N => χ y ^ (i : ℕ))]
  refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => χ b ^ i), geom_sum_eq hb, hN, sub_self, zero_div]

omit s in
theorem psi_sum {ι : Type} (S : Finset ι) (f : ι → Af K) : psi K (∑ i ∈ S, f i) = ∏ i ∈ S, psi K (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

omit s in
theorem psi_comb {ι : Type} [Fintype ι] (c : ι → ℕ) (e : ι → K) (u x : Af K) :
    psi K (-(idem T * (u * algebraMap K (Af K) (∑ i, (c i : K) * e i)))) =
      ∏ i, psi K (-(idem T * (idem T * u + idem Tᶜ * x) * algebraMap K (Af K) (e i))) ^ c i := by
  rw [psi_eq u x]
  simp only [← AddChar.map_nsmul_eq_pow, ← psi_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, map_natCast, nsmul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
theorem exists_kill {w : Pl K} (hw : w ∈ T) (supp : ∀ y, h y ≠ 0 → val w (y 0 0) = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (u : ι → K), ∀ x, ∑ i, sampleFunction T h (x + u i) = 0 := by
  obtain ⟨m, m0, hm⟩ := exists_nat_period s
  have hk : ∀ y ∈ (fun y : SquareMatrix₂ 1 (Af K) => y 0 0) '' Function.support h, ∃ e : K,
      idem Tᶜ * algebraMap K (Af K) (e / m) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ∧ psi K (-(idem T * y * algebraMap K (Af K) e)) ≠ 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact exists_killer hw m0 (supp y hy)
  choose! e he hne using hk
  obtain ⟨S, hS, hcov⟩ := (cpt_supp s).elim_nhds_subcover
    (fun y => {z | psi K (-(idem T * z * algebraMap K (Af K) (e y))) ≠ 1}) fun y hy =>
      ((psi_spec.1.isClopen_fiber 1).1.isOpen_compl.preimage
        ((continuous_const.mul continuous_id).mul continuous_const).neg).mem_nhds (hne y hy)
  let D : Finset (Af K) := S.image fun y => algebraMap K (Af K) (e y)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ y ∈ (fun y : SquareMatrix₂ 1 (Af K) => y 0 0) '' Function.support h, ∀ d ∈ D,
      psi K (-(idem T * y * d)) ^ j.factorial = 1 := by
    have c : Continuous fun q : Af K × (Af K × Af K) => q.1 * -(idem T * q.2.1 * q.2.2) :=
      continuous_fst.mul (((continuous_const.mul continuous_snd.fst).mul continuous_snd.snd).neg)
    have hU : {z : Af K | psi K z = 1} ∈ 𝓝 (0 : Af K) :=
      (psi_spec.1.isClopen_fiber 1).2.mem_nhds (AddChar.map_zero_eq_one _)
    have ev := ((cpt_supp s).prod D.finite_toSet.isCompact).eventually_forall_of_forall_eventually
      (P := fun a q => psi K (a * -(idem T * q.1 * q.2)) = 1) fun q _ => (c.tendsto' ((0 : Af K), q) 0 (zero_mul _)) hU
    obtain ⟨j, hj⟩ := (ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually ev).exists
    refine ⟨j, fun y hy d hd => ?_⟩
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    exact hj (y, d) ⟨hy, hd⟩
  have : Nonempty (Fin j.factorial) := ⟨⟨0, j.factorial_pos⟩⟩
  refine ⟨S → Fin j.factorial, inferInstance, inferInstance, fun a => ∑ y : S, ((a y : ℕ) : K) * e y.1, fun x => ?_⟩
  have shift : ∀ (a : S → Fin j.factorial) (z : SquareMatrix₂ 1 (Af K)),
      h (z + sc (idem Tᶜ * algebraMap K (Af K) (∑ y : S, ((a y : ℕ) : K) * e y.1))) = h z := fun a z => by
    obtain ⟨q, hq, eq⟩ := comb_mem (T := T) (fun y : S => (a y : ℕ)) (fun y : S => e y.1) m0 fun y => he y.1 (hS y.1 y.2)
    rw [eq]
    exact hm q hq z
  simp only [sample_eq_selfDual_mul_haarIntegral s, map_add, ← Finset.mul_sum]
  rw [J_sum _ fun a => schwartz_fourierIntegrand s _]
  have zero : (fun u => ∑ a : S → Fin j.factorial, F T h (algebraMap K (Af K) x +
      algebraMap K (Af K) (∑ y : S, ((a y : ℕ) : K) * e y.1)) u) = fun u => (0 : ℂ) * F T h (algebraMap K (Af K) x) u := by
    funext u
    rw [zero_mul, Finset.sum_congr rfl fun a _ => F_shift (h := h) (shift a) u, ← Finset.mul_sum]
    by_cases z : F T h (algebraMap K (Af K) x) u = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    set y₀ := idem T * u 0 0 + idem Tᶜ * algebraMap K (Af K) x
    have mem := F_ne z
    obtain ⟨b, hb, hb'⟩ : ∃ b ∈ S, psi K (-(idem T * y₀ * algebraMap K (Af K) (e b))) ≠ 1 := by
      simpa using hcov mem
    rw [Finset.sum_congr rfl fun a _ => psi_comb (T := T) (fun y : S => (a y : ℕ)) (fun y : S => e y.1) (u 0 0) (algebraMap K (Af K) x)]
    exact char_zero (fun y : S => psi K (-(idem T * y₀ * algebraMap K (Af K) (e y.1)))) ⟨b, hb⟩ hb'
      (hj _ mem _ (Finset.mem_image_of_mem _ hb))
  rw [zero, J_smul _ (schwartz_fourierIntegrand s _)]
  simp

end ArtinAllFieldsLemmas.DeformedThetaSumEntire
