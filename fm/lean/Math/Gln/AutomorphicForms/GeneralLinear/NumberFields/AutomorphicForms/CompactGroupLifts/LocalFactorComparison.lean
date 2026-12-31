import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.EulerFactorOrders

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top Maass.Further.Relation
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

namespace Refl
variable {p ℓ : ℕ} {L L' : ℂ → ℂ} {d d' : ℂ → ℤ}

theorem mul (h : Refl p L d) (h' : Refl p L' d') : Refl p (fun z => L z * L' z) (d + d') :=
  ⟨fun x => (h.1 x).mul (h'.1 x), fun s hs => ((h.2 s hs).and (h'.2 s hs)).mono fun _ ⟨⟨b, h1, h2⟩, b', h1', h2'⟩ =>
    ⟨b + b', by rw [Pi.add_apply, add_add_add_comm]; exact h1.mul h1', h2.mul h2'⟩⟩

theorem inv (h : Refl p L d) : Refl p (fun z => (L z)⁻¹) (-d) :=
  ⟨fun x => (h.1 x).inv, fun s hs => (h.2 s hs).mono fun _ ⟨b, h1, h2⟩ => ⟨-b, by rw [Pi.neg_apply, ← neg_add]; exact h1.inv, h2.inv⟩⟩

theorem prod {ι : Type} (T : Finset ι) {F : ι → ℂ → ℂ} {o : ι → ℂ → ℤ} (h : ∀ i, Refl p (F i) (o i)) : Refl p (fun z => ∏ i ∈ T, F i z) (∑ i ∈ T, o i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => analyticAt_const.meromorphicAt, fun _ _ => .of_forall fun _ => ⟨0, ord_const one_ne_zero, ord_const one_ne_zero⟩⟩
  | insert i T hi ih => simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using (h i).mul ih

theorem euler (hp : p.Prime) (hl : ℓ.Prime) {A : Multiset ℂ} (h : ∀ z ∈ A, ‖z‖ ≤ 1) :
    Refl p (fun z => eulerFactorPolynomial A ((ℓ : ℂ) ^ (-z))) fun z => if ℓ = p then A.count z else 0 := by
  refine ⟨fun x => (ord_eul hl A x).meromorphic, fun s hs => (ord_eul_point hp hl A s).mono fun m h1 => ⟨0, by rwa [zero_add], ?_⟩⟩
  have := ord_eul hl A (point p (1 - conj s) m)
  rwa [Multiset.count_eq_zero.2 fun h0 => (h _ h0).not_gt ?_] at this
  rw [norm_natCast_cpow_of_pos hl.pos, point_re]
  exact Real.one_lt_rpow (by exact_mod_cast hl.one_lt) (by simp; linarith)

theorem zero (hp : p.Prime) (h : Meromorphic L) {T : ℝ} (h0 : ∀ s : ℂ, s.re ≠ 1 / 2 → T < |s.im| → HasOrder L s 0) : Refl p L 0 := by
  have ev : ∀ s : ℂ, s.re ≠ 1 / 2 → ∀ᶠ m : ℤ in cofinite, HasOrder L (point p s m) 0 := fun s hs => by
    have c : 0 < 2 * Real.pi / Real.log p := div_pos Real.two_pi_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
    refine (((tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite).atTop_mul_const c).eventually_gt_atTop (T + |s.im|)).mono fun m hm => h0 _ (by rwa [point_re]) ?_
    have := abs_sub (point p s m).im s.im
    rw [point_im, add_sub_cancel_left, abs_mul, abs_of_pos c, ← point_im] at this
    exact lt_of_add_lt_add_right (hm.trans_le this)
  exact ⟨h, fun s hs => ((ev s hs.ne).and (ev _ (by simp; linarith))).mono fun _ h => ⟨0, h⟩⟩

theorem uniq (hp : p.Prime) (h : Refl p L d) (h' : Refl p L' d') (e : ∀ s : ℂ, 2 < s.re → L s = L' s) {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ ^ 2 < p) : d z = d' z := by
  have E : ∀ x, L =ᶠ[𝓝[≠] x] L' := fun x => (meromorphicOrderAt_eq_top_iff.1 (order_eq_top (f := L - L') (x := 3) (fun x => (h.1 x).sub (h'.1 x))
    (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds (((isOpen_lt continuous_const continuous_re).eventually_mem (x := 3) (show 2 < re 3 by norm_num)).mono
      fun s hs => sub_eq_zero.2 (e s hs)))) x)).mono fun _ => sub_eq_zero.1
  have l : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hs : (log z / Real.log p).re < 1 / 2 := by
    have := Real.log_lt_log (by positivity) hz
    rw [Real.log_pow] at this
    rw [div_ofReal_re, log_re, div_lt_iff₀ l]
    push_cast at this
    linarith
  obtain ⟨m, ⟨b, h1, h2⟩, b', h1', h2'⟩ := ((h.2 _ hs).and (h'.2 _ hs)).exists
  have := ord_uniq (ord_congr h1 (E _)) h1'
  rwa [ord_uniq (ord_congr h2 (E _)) h2', add_right_inj, cpow_eq_exp hp, mul_div_cancel₀ _ (ofReal_ne_zero.2 l.ne'), exp_log h0] at this

end Refl

theorem Cmp.eul_add (a b : Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (a + b) x = eulerFactorPolynomial a x * eulerFactorPolynomial b x := by simp [eulerFactorPolynomial]

theorem Cmp.eul_sum {ι : Type} (T : Finset ι) (a : ι → Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (∑ i ∈ T, a i) x = ∏ i ∈ T, eulerFactorPolynomial (a i) x :=
  T.induction_on (by simp [eulerFactorPolynomial]) fun i T hi ih => by rw [Finset.sum_insert hi, Finset.prod_insert hi, eul_add, ih]

theorem Cmp.rat_places : ∃ e : Pl ℚ ≃ Nat.Primes, ∀ v, q v = (e v : ℕ) ∧ ∀ γ j, sm γ (e v) j = ps j (γ v) := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  refine ⟨e.symm, e.surjective.forall.2 fun p => ⟨by simp [q, (he p).1], fun γ j => ?_⟩⟩
  have : {v : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} := Set.ext <| e.surjective.forall.2 fun l => by
    rw [Set.mem_ofPred, ((he l).2 p).1, Nat.prime_dvd_prime_iff_eq l.2 p.2, Set.mem_singleton_iff, e.apply_eq_iff_eq, Nat.Primes.coe_nat_inj]
  rw [e.symm_apply_apply, sm, this, finsum_mem_singleton]
  simp [primeDegreeK, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]

open Cmp in
theorem s_cmp : St_cmp := by
  rintro rf api γ b wa ⟨A, B, L, T, hAB, hb, mL, h0, hL⟩ ev
  obtain ⟨e, he⟩ := rat_places
  refine e.surjective.forall.2 fun v j => ?_
  have := s_Ra_adelesLocallyCompact ℚ
  have hA := fun p z hz => hAB p z (Multiset.mem_add.2 (.inl hz))
  have hB := fun p z hz => hAB p z (Multiset.mem_add.2 (.inr hz))
  obtain ⟨Y, o, hY, ho, po⟩ := api.ex γ wa v
  obtain ⟨S₀, m, hm, hγ⟩ := wa
  obtain ⟨S, hv, hS⟩ : ∃ S : Finset (Pl ℚ), v ∈ S ∧ ∀ u ∉ S, Y.HasIsobaricSatakeParameters u (γ u) ∧ A (e u) = γ u + B (e u) := by
    have : ∀ᶠ u in cofinite, Y.HasIsobaricSatakeParameters u (γ u) ∧ A (e u) = γ u + B (e u) := hY.2.and <|
      ((e.injective.tendsto_cofinite.eventually ev).and S₀.eventually_cofinite_notMem).mono fun u ⟨h1, h2⟩ => vandermonde_moment_uniqueness.2 _ _ (fun h => by
        simp only [Multiset.mem_add, hγ u h2, Multiset.mem_bind] at h
        rcases h with h | ⟨c, hc, h⟩ | h
        exacts [(hA _ _ h).1 rfl, by simpa using (hm c hc).2 u h2 0 h, (hB _ _ h).1 rfl]) fun j hj => by
        simpa [FunctorialLifts₂.ps, sub_eq_iff_eq_add] using (hb _ ⟨j, hj⟩).symm.trans ((h1 _).trans ((he u).2 γ j))
    exact ⟨insert v (eventually_cofinite.1 this).toFinset, Finset.mem_insert_self .., fun u hu => by_contra fun h =>
      hu (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 h))⟩
  have mem := fun u hu => FunctorialLifts₂.members hY.1 (hS u hu).1
  choose F hF rF using fun i => rf (Y.f i) S (FunctorialLifts₂.sat (Y.f i)) (e v) v hv (o i)
    (fun u hu => ((mem u hu).1 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))).sat) (he v).1 (ho i)
  have hp := (e v).2
  have key : ∀ z ≠ 0, ‖z‖ ^ 2 < (e v : ℕ) → (∑ i, o i) z = ((A (e v)).count z : ℤ) - (B (e v)).count z := fun z hz hz' => by
    have := (Refl.zero hp mL h0).uniq hp ((Refl.prod S fun u => (Refl.euler hp (e u).2 fun z h => (hB (e u) z h).2).mul
      (Refl.euler hp (e u).2 fun z h => (hA (e u) z h).2).inv).mul (Refl.prod Finset.univ rF)) (fun s hs => ?_) hz hz'
    · simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply z S, Finset.sum_add_distrib, Finset.sum_neg_distrib, Nat.Primes.coe_nat_inj, e.apply_eq_iff_eq,
        Finset.sum_ite_eq', ite_eq_left hv, Pi.zero_apply] at this
      linarith
    · refine (e.hasProd_iff.2 (hL s (one_lt_two.trans hs))).unique ((S.hasProd _).mul_compl ?_)
      convert hasProd_prod (s := Finset.univ) fun i _ => hF i s hs
      rename_i u
      have : eulerFactorPolynomial (B (e u)) (((e u : ℕ) : ℂ) ^ (-s)) ≠ 0 := Multiset.prod_ne_zero fun h => by
        obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
        exact FiniteSetEulerFactors.factor_ne_zero _ (hB _ x hx).2 (two_pos.trans hs) h0
      rw [Finset.prod_inv_distrib, ← eul_sum, ← FunctorialLifts₂.sy_map_univ_eq_sum_sat, (mem u u.2).2, qs, (he u).1, ofReal_natCast, ← div_mul_cancel_right₀ this, ← eul_add, ← (hS u u.2).2]
      rfl
  have : A (e v) = lr γ v + B (e v) := Multiset.ext.2 fun z => Int.natCast_inj.1 <| by
    rw [Multiset.count_add, Nat.cast_add, po, (he v).1]
    split_ifs with h
    · rw [key z h.1 h.2, sub_add_cancel]
    · have : z ∉ A (e v) + B (e v) := fun hz => h ⟨(hAB _ z hz).1, (pow_le_one₀ (norm_nonneg z) (hAB _ z hz).2).trans_lt (by exact_mod_cast hp.one_lt)⟩
      rw [Multiset.mem_add, not_or] at this
      simp [Multiset.count_eq_zero.2 this.1, Multiset.count_eq_zero.2 this.2]
  rw [hb, (he v).2, this]
  simp [FunctorialLifts₂.ps]

end GeneralLinearForms.Local
