import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.Hecke
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Fourier

namespace ArtinSoluble.C.Zeta.Flip.KuhnCycle
open NumberField Function HeckeSeries₂ MixedLevelCochains
variable {K : Type} [Field K] [NumberField K] {V : Set (Pl K)} {φ : K × UnitsAt V → ℂ} {n : ℕ} {Φ : Fin (n + 1) → K →+* ℂ}

theorem exists_period (h : IsTest V ∅ 0 φ) : ∃ c : K, c ≠ 0 ∧ ∀ x, one V c ≤ periods fun y => φ (x, y) :=
  let ⟨M, M0, _, k, _⟩ := h
  ⟨M, Nat.cast_ne_zero.2 M0.ne', fun x z hz y => k _ _ _ _ (by simp [Near]) (one_eq.1 (QuotientGroup.mk_mul_of_mem y hz))⟩

theorem fin_period (h : IsTest V ∅ 0 φ) (x) : (periods fun y => φ (x, y)).FiniteIndex :=
  let ⟨_, a, b⟩ := exists_period h
  have := MixedLevelCochains.finiteIndex V a
  Subgroup.finiteIndex_of_le (b x)

variable (fin : V.Finite)
include fin

theorem exists_ne {v} (hv : v ∈ V) : ∃ b : K, b ≠ 0 ∧ ∀ c : K, v.valuation K b ≤ v.valuation K c → ∃ t, DividesAt V c t ∧ psi V t ≠ 1 := by
  classical
  obtain ⟨b, hb⟩ := exists_psi_ne v
  have b0 : b ≠ 0 := fun e => hb (psi_eq_one (by simp [e]))
  refine ⟨b, b0, fun c hc => ?_⟩
  obtain ⟨M, M0, hM⟩ := MixedLevelCochains.exists_nat (c := c) fun e => by simp [e, b0] at hc
  obtain ⟨t, h, k⟩ := approx (Set.finite_singleton v) (c := M) (by simpa) fun _ => b
  replace h : v.valuation K (t - b) ≤ v.valuation K M := h ⟨v, rfl⟩
  refine ⟨t, fun w hw => ?_, ?_⟩
  · obtain rfl | e := eq_or_ne w v
    · simpa using Valuation.map_add_le _ (h.trans (hM V w hw)) hc
    · exact (k w e).trans (hM V w hw)
  lift V to Finset (Pl K) using fin
  rwa [psi_prod, Finset.prod_eq_single_of_mem v hv fun w _ e => psi_eq_one (by simpa using (k w e).trans (val_nat _ _)),
    ← sub_add_cancel t b, psi_add (Set.finite_singleton v), psi_eq_one (by simpa using h.trans (val_nat _ _)), one_mul]

theorem supp_at (h : IsTest V ∅ 0 φ) (v) (hv : v ∈ V) : ∃ D : ℕ, D ≠ 0 ∧ ∀ x, transform V φ x ≠ 0 → v.valuation K (D * x) ≤ 1 := by
  obtain ⟨c, c0, per⟩ := exists_period h
  obtain ⟨b, b0, hb⟩ := exists_ne fin hv
  obtain ⟨P, P0, hP⟩ : ∃ P : ℕ, P ≠ 0 ∧ ∀ v ∈ V, v.valuation K P < min 1 (v.valuation K c) := by
    choose m a b using fun v : Pl K => exists_nat_small v (γ := min 1 (v.valuation K c)) (by simpa)
    exact ⟨_, (fin.toFinset.prod_pos fun v _ => a v).ne', fun v hv => (val_dvd v (Finset.dvd_prod_of_mem m (by simpa))).trans_lt (b v)⟩
  obtain ⟨D, D0, hD⟩ := MixedLevelCochains.exists_nat (inv_ne_zero b0)
  refine ⟨D * P, by positivity, fun x hx => ?_⟩
  obtain l | l := le_total (v.valuation K (P * x)) (v.valuation K b)
  · simpa [b0, mul_assoc] using mul_le_mul' (hD V v hv) l
  have x0 : x ≠ 0 := fun e => by simp [e, b0] at l
  obtain ⟨t, d, ne⟩ := (mul_left_surjective₀ x0).exists.1 (hb _ l)
  rw [mul_comm, dividesAt_mul_left_iff x0] at d
  replace d := fun v hv => lt_min_iff.1 ((d v hv).trans_lt (hP v hv))
  choose σ hσ using fun y : UnitsAt V => inv_surjective.exists.1 (exists_add ⟨v, hv⟩ y⁻¹ fun v hv => (d v hv).1)
  simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val] at hσ
  obtain ⟨N, N0, hN⟩ := MixedLevelCochains.exists_nat (inv_ne_zero (mul_ne_zero x0 c0))
  have := MixedLevelCochains.finiteIndex V (c := c * N) (by simp [c0, N0])
  have le : one V (c * N) ≤ periods fun y => φ (x, y) * psi V (x / y.1) := fun y hy =>
    periods_inf_le_periods_mul_psi fin (c := c * N) (by rw [← mul_inv_cancel₀ (mul_ne_zero x0 c0), ← mul_assoc]; exact DividesAt.rfl.mul (hN V))
      ⟨per x ((DividesAt.rfl.dividesAt_mul_right (.nat N)).trans hy), hy⟩
  refine (ne ((mul_eq_right₀ (right_ne_zero_of_mul hx)).1 (mean_change le le σ (fun a b e => ?_) _ fun y => ?_).symm)).elim
  · rwa [one_eq, ← dividesAt_inv_sub_inv_iff, hσ, hσ, add_sub_add_right_eq_sub, dividesAt_inv_sub_inv_iff, ← one_eq] at e
  have e : (σ y : _ ⧸ one V c) = y := by rw [one_eq, ← dividesAt_inv_sub_inv_iff, hσ, add_sub_cancel_left]; exact fun v hv => (d v hv).2.le
  rw [← apply_out (per x) (σ y), e, apply_out (per x), div_eq_mul_inv, hσ, mul_add, psi_add fin, div_eq_mul_inv]; ring

theorem kill (ne : V.Nonempty) (h : IsTest V ∅ 0 φ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → K), ∀ x, ∑ i, transform V φ (x + a i) = 0 := by
  obtain ⟨M, M0, -, per, -⟩ := id h
  obtain ⟨t, d, n1⟩ : ∃ t : K, DividesAt Vᶜ M t ∧ psi V t ≠ 1 := by
    obtain ⟨b, -, hb⟩ := exists_ne fin ne.some_mem
    obtain ⟨b, -, hb⟩ := hb _ le_rfl
    obtain ⟨t, a, k⟩ := approx fin (c := M) (by simpa using M0.ne') fun _ => b
    exact ⟨t, k, by rwa [← sub_add_cancel t b, psi_add fin, psi_eq_one fun v hv => (a ⟨v, hv⟩).trans (val_nat _ _), one_mul]⟩
  have t0 : t ≠ 0 := fun e => n1 (psi_eq_one (by simp [e]))
  obtain ⟨N, N0, hN⟩ := MixedLevelCochains.exists_nat (inv_ne_zero t0)
  let I := 𝓞 K ⧸ Ideal.span {(N : 𝓞 K)}
  have : Fintype I := @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa))
  have z : ∀ y : UnitsAt V, ∑ i : I, psi V (t * i.out / y.1) = 0 := fun y => by
    have cg : ∀ {a b}, DividesAt V t⁻¹ (a - b) → psi V (t * a / y.1) = psi V (t * b / y.1) := fun {a b} k => by
      rw [show t * a / y.1 = t * (a - b) * (y.1 : K)⁻¹ + t * b / y.1 by ring, psi_add fin,
        psi_eq_one fun v hv => ((DividesAt.rfl.mul k).dividesAt_mul_right (.inv y) v hv).trans (by simp [t0]), one_mul]
    obtain ⟨r, hr⟩ := MixedLevelCochains.exists_int (inv_ne_zero t0) (.unit y)
    refine eq_zero_of_mul_eq_self_left n1 ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (.addLeft (Ideal.Quotient.mk _ r)) _ _ fun i => ?_
    obtain ⟨q, hq⟩ : (N : 𝓞 K) ∣ (Equiv.addLeft (Ideal.Quotient.mk _ r) i).out - (r + i.out) := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]; simp
    symm
    refine (cg (b := r + i.out) ((congrArg (fun x : 𝓞 K => DividesAt V t⁻¹ x) hq).mpr ((hN V).dividesAt_mul_right (.int q.2)))).trans ?_
    rw [mul_add, add_div, psi_add fin, cg hr]
    simp
  refine ⟨I, this, ⟨0⟩, fun i => t * i.out, fun x => ?_⟩
  have e : ∀ (r : 𝓞 K) y, φ (x + t * r, y) = φ (x, y) := fun r y =>
    per _ _ _ _ (by rw [Near, add_sub_cancel_left]; exact d.dividesAt_mul_right (.int r.2)) (by simp [Near])
  have := fourier_finset_sum fin .univ (fun i : I => finiteIndex_periods_mul_psi fin (fin_period h x) (t * i.out)) x
  rw [fourier_eq_zero_of_forall_eq_zero fun y => by rw [← Finset.mul_sum, z, mul_zero]] at this
  simp only [transform, e, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (by simpa only [ft, add_comm x, add_div, psi_add fin, mul_assoc] using this.symm)

theorem adm (hΦ : Bijective (Sum.elim Φ fun i => ComplexEmbedding.conjugate (Φ i))) (ne : V.Nonempty) (h : IsTest V ∅ 0 φ)
    (z : transform V φ 0 = 0) : Adm (em Φ) (transform V φ) := by
  refine ⟨fun x e => by rwa [show x = 0 by simpa using congrFun e 0], ?_, kill fin ne h⟩
  obtain ⟨D, D0, hD⟩ : ∃ D : ℕ, D ≠ 0 ∧ ∀ x, transform V φ x ≠ 0 → IsIntegral ℤ (D * x) := by
    choose! D a b using supp_at fin h
    obtain ⟨M, M0, k, -⟩ := h
    exact ⟨M * ∏ v ∈ fin.toFinset, D v, mul_ne_zero M0.ne' (Finset.prod_ne_zero_iff.2 (by simpa)), fun x hx => DividesAt.isInt (V := V)
      (fun v hv => ((DividesAt.dvd ((Finset.dvd_prod_of_mem D (fin.mem_toFinset.2 hv)).mul_left M)).mul .rfl v hv).trans (by simpa using b v hv x hx))
      (.trans (x := M * x) (by_contra fun n => right_ne_zero_of_mul hx (fourier_eq_zero_of_forall_eq_zero fun y => by_contra fun e => n (by simpa [Near, DividesAt] using k x y e)))
        ((DividesAt.dvd (dvd_mul_right _ _)).mul .rfl))⟩
  let j := ((em Φ).comp (algebraMap (𝓞 K) K).toAddMonoidHom).toIntLinearMap
  have : DiscreteTopology (LinearMap.range j) := DiscreteTopology.of_forall_le_norm one_pos (by
    rintro ⟨_, x, rfl⟩ e
    by_contra! l
    have : ∀ w : InfinitePlace K, w x < 1 := (mk_surj hΦ).forall.2 fun σ => (norm_le_pi_norm (j x) σ).trans_lt l
    exact (this (.mk (Φ 0))).not_ge (InfinitePlace.one_le_of_lt_one (by rintro rfl; simp at e) fun w _ => this w))
  obtain ⟨B, hB⟩ := (MixedLevelCochains.finite_range h).isBounded.exists_norm_le
  refine ⟨Module.finrank ℤ (LinearMap.range j) + 1, fun r hr => ?_⟩
  have s := (ZLattice.summable_norm_rpow (LinearMap.range j) r (by push_cast at hr; linarith)).comp_injective (i := j.rangeRestrict)
    fun a b e => RingOfIntegers.ext ((Φ 0).injective (congrArg (·.1 0) e))
  refine (Injective.summable_iff (g := fun x : 𝓞 K => (x / D : K)) (fun a b => by simp [D0]) fun x hx => ?_).1
    (((s.div_const (D ^ r)).mul_left (‖(vol V : ℂ)‖ * B)).of_nonneg_of_le (fun _ => by dsimp; positivity) fun x => ?_)
  · rw [show transform V φ x = 0 from by_contra fun n => hx ⟨⟨_, hD x n⟩, mul_div_cancel_left₀ x (by simpa)⟩]; simp
  have : em Φ (x / D) = (D : ℂ)⁻¹ • j x := by ext; simp [j, div_eq_inv_mul]
  simp only [comp, this, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  rw [Real.div_rpow (norm_nonneg _) D.cast_nonneg]
  exact mul_le_mul_of_nonneg_right (norm_mul_le_of_le le_rfl (norm_fourier_le fin (fin_period h _) fun y => hB _ ⟨_, rfl⟩)) (by positivity)

theorem adm_mul (hΦ : Bijective (Sum.elim Φ fun i => ComplexEmbedding.conjugate (Φ i))) (ne : V.Nonempty) (h : IsTest V ∅ 0 φ)
    (z : transform V φ 0 = 0) {c : K → ℂ} {N} (N0 : 0 < N) (hc : ∀ x x', Near Vᶜ N x x' → c x = c x') :
    Adm (em Φ) fun x => c x * transform V φ x := by
  have e : ∀ x, c x * transform V φ x = transform V (fun z => c z.1 * φ z) x := fun x => by
    simp only [transform, mul_assoc, mean_const_mul]; ring
  obtain ⟨M, M0, a, b, -⟩ := h
  simp only [e]
  have d := fun V : Set (Pl K) => DividesAt.dvd (V := V) (dvd_mul_right M N)
  exact adm fin hΦ ne ⟨M * N, by positivity, fun x y n => DividesAt.trans (a x y (right_ne_zero_of_mul n)) (by simpa using (d Vᶜ).mul (.rfl (c := x))),
    fun x x' y y' p q => congrArg₂ _ (hc _ _ ((DividesAt.dvd (dvd_mul_left _ _)).trans p)) (b _ _ _ _ ((d _).trans p) ((d _).trans q)), by simp⟩
    (by rw [← e, z, mul_zero])

end ArtinSoluble.C.Zeta.Flip.KuhnCycle
