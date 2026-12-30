import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble.CA IsLocalRing Filter PowerSeries
variable {R R' O σ : Type} [CommRing R] [CommRing R'] {J : Ideal R} {f g : R⟦X⟧} {a b : R}

def Near (J : Ideal R) (f : R⟦X⟧) (a : R) : Prop := ∃ P : Polynomial (R ⧸ J), f.map (Ideal.Quotient.mk J) = P ∧ Ideal.Quotient.mk J a = P.eval (-1)

def psum (m : ℕ) (f : R⟦X⟧) : R := ∑ l ∈ .range m, (-1) ^ l * f.coeff l

theorem psum_map (φ : R →+* R') (m) : psum m (f.map φ) = φ (psum m f) := by simp [psum]

theorem Near.add : Near J f a → Near J g b → Near J (f + g) (a + b) := fun ⟨P, h, k⟩ ⟨Q, h', k'⟩ => ⟨P + Q, by simp [h, h', k, k']⟩
theorem Near.mul : Near J f a → Near J g b → Near J (f * g) (a * b) := fun ⟨P, h, k⟩ ⟨Q, h', k'⟩ => ⟨P * Q, by simp [h, h', k, k']⟩
theorem near_C : Near J (C a) a := ⟨.C (Ideal.Quotient.mk J a), by simp⟩
theorem Near.unique : Near J f a → Near J f b → a - b ∈ J := fun ⟨P, h, k⟩ ⟨Q, h', k'⟩ => by
  rw [← Ideal.Quotient.eq, k, k', Polynomial.coe_inj.1 (h.symm.trans h')]

theorem Near.coeff : Near J f a → ∀ᶠ l in atTop, f.coeff l ∈ J := fun ⟨P, h, _⟩ => (eventually_gt_atTop P.natDegree).mono fun l k => by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, h, P.coeff_coe, P.coeff_eq_zero_of_natDegree_lt k]

theorem near_psum (h : ∀ᶠ l in atTop, f.coeff l ∈ J) : ∀ᶠ m in atTop, Near J f (psum m f) :=
  (eventually_forall_ge_atTop.2 h).mono fun m h => ⟨trunc m (f.map (Ideal.Quotient.mk J)), by
    ext l; rw [Polynomial.coeff_coe, coeff_trunc]; simpa [Ideal.Quotient.eq_zero_iff_mem] using h l, by
    rw [Polynomial.eval, eval₂_trunc_eq_sum_range]; simp [psum, mul_comm]⟩

theorem near_of_psum (h : ∀ᶠ m in atTop, psum m f - a ∈ J) : Near J f a := by
  obtain ⟨m, e, k⟩ := (h.and (near_psum (f := f) (J := J) ((h.and ((tendsto_add_atTop_nat 1).eventually h)).mono fun l k =>
    (J.unit_mul_mem_iff_mem (isUnit_one.neg.pow l)).1 (by simpa [psum, Finset.sum_range_succ] using sub_mem k.2 k.1)))).exists
  rwa [Near, ← Ideal.Quotient.eq.2 e]

theorem ser_dense [CommRing O] [IsCNL O] (e : ℕ) (r : Ser O σ) : ∃ y ∈ Algebra.adjoin O (.range (Ser.X O)), r - y ∈ Ideal.span (.range (Ser.X O)) ^ e := by
  induction e generalizing r with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ e ih =>
    choose y h k using ih
    obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 (Ser.sub_const_mem r)
    refine ⟨algebraMap _ _ (Ser.const O r) + ∑ i ∈ c.support, y (c i) * Ser.X O i,
      add_mem (algebraMap_mem _ _) (sum_mem fun i _ => mul_mem (h _) (Algebra.subset_adjoin ⟨i, rfl⟩)), ?_⟩
    rw [← sub_sub, ← hc, Finsupp.sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← sub_mul]; exact Ideal.mul_mem_mul (k _) (Ideal.subset_span ⟨i, rfl⟩)

theorem near_ser [CommRing O] [IsCNL O] [Algebra O R] (u : Ser O σ →ₐ[O] R⟦X⟧) (v : Ser O σ →ₐ[O] R) (hu : ∀ i l, (u (Ser.X O i)).coeff l ∈ J)
    (hv : ∀ i, v (Ser.X O i) ∈ J) {e : ℕ} (h : ∀ i, Near (J ^ e) (u (Ser.X O i)) (v (Ser.X O i))) (r) : Near (J ^ e) (u r) (v r) := by
  obtain ⟨y, hy, m⟩ := ser_dense e r
  rw [← sub_add_cancel r y, map_add, map_add]
  generalize r - y = z at m
  refine .add ⟨0, ext fun l => ?_, ?_⟩ ?_
  · have k : u z ∈ RingHom.ker (PowerSeries.map (Ideal.Quotient.mk J)) ^ e := Ideal.le_comap_pow u e (Ideal.pow_right_mono (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact ext fun l => Ideal.Quotient.eq_zero_iff_mem.2 (hu i l))) e m)
    rw [Polynomial.coe_zero, coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    generalize u z = f at k
    clear m h
    induction e generalizing f l with
    | zero => simp
    | succ e ih =>
      refine Submodule.mul_induction_on k (fun a ha b hb => ?_) fun _ _ => add_mem
      rw [coeff_mul]
      exact sum_mem fun i _ => Ideal.mul_mem_mul (ih _ _ ha) (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg (coeff i.2) (RingHom.mem_ker.1 hb)))
  · rw [Polynomial.eval_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.le_comap_pow v e (Ideal.pow_right_mono (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hv i)) e m)
  induction hy using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact h i
  | algebraMap c => rw [u.commutes, v.commutes, PowerSeries.algebraMap_apply]; exact near_C
  | add _ _ _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul _ _ _ _ a b => rw [map_mul, map_mul]; exact a.mul b

variable (R) in
def conv [IsLocalRing R] : Subalgebra R R⟦X⟧ where
  carrier := {f | ∀ e : ℕ, ∀ᶠ l in atTop, f.coeff l ∈ maximalIdeal R ^ e}
  add_mem' a b e := ((a e).and (b e)).mono fun _ h => add_mem h.1 h.2
  mul_mem' a b e := ((near_psum (a e)).exists.choose_spec.mul (near_psum (b e)).exists.choose_spec).coeff
  algebraMap_mem' _ _ := near_C.coeff

theorem coe_mem_conv [IsLocalRing R] (P : Polynomial R) : ↑P ∈ conv R := fun _ =>
  (eventually_gt_atTop P.natDegree).mono fun l k => by simp [P.coeff_eq_zero_of_natDegree_lt k]

theorem eq_zero_of_pow [IsLocalRing R] [IsNoetherianRing R] (h : ∀ e : ℕ, a ∈ maximalIdeal R ^ e) : a = 0 :=
  ((maximalIdeal R).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top').le (Ideal.mem_iInf.2 h)

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem mem_conv (g0 : g ≠ 0) (h : ∀ k : ℕ, g * f ^ k ∈ conv R) : f ∈ conv R := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have mem {a : R} {e : ℕ} : a ∈ maximalIdeal R ^ e ↔ π ^ e ∣ a := by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have π0 : C π ≠ 0 := (map_ne_zero_iff _ C_injective).2 hπ.ne_zero
  have rπ : residue R π = 0 := (residue_eq_zero_iff _).2 hπ.not_isUnit
  have dvd {c : R⟦X⟧} (z : c.map (residue R) = 0) : C π ∣ c := by
    choose d hd using fun l => (mem (e := 1) (a := c.coeff l)).1 (by simpa using congrArg (coeff l) z)
    exact ⟨.mk d, by ext; simp [hd]⟩
  let I (c : R⟦X⟧) := ∀ k : ℕ, c * f ^ k ∈ conv R
  have sat {c} (e : ℕ) (h : I (C π ^ e * c)) : I c := fun k j => (h k (e + j)).mono fun l h => by
    rwa [mem, mul_assoc, ← map_pow, coeff_C_mul, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero), ← mem] at h
  have pol {c} (h : I c) : ∃ P : Polynomial (ResidueField R), c.map (residue R) = P :=
    (near_psum (f := c) (J := maximalIdeal R) (by simpa only [pow_zero, mul_one, pow_one] using h 0 1)).exists.choose_spec.imp fun _ => And.left
  have add {c d} (h : I c) (h' : I d) : I (c + d) := fun k => by rw [add_mul]; exact add_mem (h k) (h' k)
  have mul {c} (P : Polynomial R) (h : I c) : I (P * c) := fun k => by rw [mul_assoc]; exact mul_mem (coe_mem_conv P) (h k)
  have up (Q : Polynomial (ResidueField R)) : ∃ P : Polynomial R, (P : R⟦X⟧).map (residue R) = Q :=
    (Polynomial.map_surjective _ residue_surjective Q).imp fun P e => by ext; simp [← e]
  let N : Ideal (Polynomial (ResidueField R)) :=
    { carrier := {P | ∃ c, I c ∧ c.map (residue R) = P}
      add_mem' := by rintro _ _ ⟨_, a, b⟩ ⟨_, c, d⟩; exact ⟨_, add a c, by simp [b, d]⟩
      zero_mem' := ⟨0, by simp [I]⟩
      smul_mem' := by rintro Q _ ⟨_, a, b⟩; obtain ⟨P, e⟩ := up Q; exact ⟨_, mul P a, by simp [e, b]⟩ }
  obtain ⟨c, hc, ec⟩ := Submodule.IsPrincipal.generator_mem N
  have gen {d} (h : I d) : ∃ P : Polynomial R, d.map (residue R) = c.map (residue R) * (P : R⟦X⟧).map (residue R) := by
    obtain ⟨Q, e⟩ := pol h
    obtain ⟨Q, rfl⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd N).1 ⟨d, h, e⟩
    exact (up Q).imp fun P k => by rw [e, k, ec, Polynomial.coe_mul]
  have c0 : c.map (residue R) ≠ 0 := fun z => by
    obtain ⟨e, d, nd, rfl⟩ := WfDvdMonoid.max_power_factor' (x := C π) g0 fun u => hπ.not_isUnit (by simpa using u.map constantCoeff)
    exact nd (dvd (by simpa [z] using gen (sat e h)))
  intro e
  obtain ⟨u, hu, d, -, k⟩ : ∃ u ∈ conv R, ∃ d, I (c * d) ∧ f = u + C (π ^ e) * d := by
    induction e with
    | zero => exact ⟨0, zero_mem _, f, fun k => by rw [mul_assoc, ← pow_succ']; exact hc _, by simp⟩
    | succ e ih =>
      obtain ⟨u, hu, d, hd, k⟩ := ih
      obtain ⟨P, hP⟩ := gen hd
      obtain ⟨d', k'⟩ := dvd (c := d - P) (by rwa [map_sub, sub_eq_zero, ← mul_right_inj' c0, ← map_mul])
      refine ⟨u + C (π ^ e) * P, add_mem hu (mul_mem (algebraMap_mem _ (π ^ e)) (coe_mem_conv P)), d', sat 1 ?_, by rw [pow_succ, map_mul]; linear_combination k + C (π ^ e) * k'⟩
      rw [show C π ^ 1 * (c * d') = c * d + ↑(-P) * c by rw [Polynomial.coe_neg]; linear_combination -c * k']
      exact add hd (mul _ hc)
  exact (hu e).mono fun l m => by rw [k, map_add, coeff_C_mul]; exact add_mem m (mem.2 (dvd_mul_right _ _))

theorem psum_frac {u : R' →+* R⟦X⟧} {v : R' →+* R} (h : ∀ r (e : ℕ), Near (maximalIdeal R ^ e) (u r) (v r)) (int : u.IsIntegralElem f) {x y}
    (y0 : v y ≠ 0) (eu : u y * f = u x) (ev : v y * a = v x) (e : ℕ) : ∀ᶠ m in atTop, psum m f - a ∈ maximalIdeal R ^ e := by
  have cv (r) : u r ∈ conv R := fun e => (h r e).coeff
  obtain ⟨P, mon, z⟩ := int
  have hf : f ∈ conv R := mem_conv (g := u y ^ P.natDegree) (pow_ne_zero _ fun z => y0 (eq_zero_of_pow fun e => by
      simpa using (h y e).unique (b := 0) ⟨0, by simp [z]⟩)) fun k => by
    rw [← Polynomial.eval₂_X_pow u f, ← Polynomial.eval₂_modByMonic_eq_self_of_root z,
      Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ mon)), Finset.mul_sum]
    refine sum_mem fun i hi => ?_
    rw [mul_left_comm, ← pow_sub_mul_pow (u y) (Finset.mem_range_succ_iff.1 hi), mul_assoc, ← mul_pow, eu]
    exact mul_mem (cv _) (mul_mem (pow_mem (cv _) _) (pow_mem (cv _) _))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible y0 hπ
  filter_upwards [near_psum (hf (k + e))] with m n
  have := (eu ▸ (h y _).mul n).unique (h x _)
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this ⊢
  rw [← ev, ← mul_sub, pow_add] at this
  exact (mul_dvd_mul_iff_left y0).1 ((mul_dvd_mul_right hk.dvd _).trans this)

end ArtinAllFields.EF.MC.TupleFiniteness
