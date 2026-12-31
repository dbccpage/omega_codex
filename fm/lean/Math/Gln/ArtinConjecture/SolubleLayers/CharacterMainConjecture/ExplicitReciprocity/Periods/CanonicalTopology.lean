import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
noncomputable section
open Filter Topology PadicHodge PadicHodge.G
namespace ArtinSoluble.C.Rec.ReciprocityPeriods
variable {p : ℕ} [hp : Fact p.Prime] {k m k' m' : ℕ} {x y : BdRPlus p}

def U (k m : ℕ) : AddSubgroup (BdRPlus p) where
  carrier := {x | ∃ r d, x = p ^ m * aD p r + xiBdRPlus p ^ k * d}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨r, d, rfl⟩ ⟨s, e, rfl⟩; exact ⟨r + s, d + e, by rw [map_add]; ring⟩
  neg_mem' := by rintro _ ⟨r, d, rfl⟩; exact ⟨-r, -d, by rw [map_neg]; ring⟩

theorem U_mono (h : k ≤ k') (h' : m ≤ m') (hx : x ∈ U k' m') : x ∈ U k m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h'
  obtain ⟨r, d, rfl⟩ := hx
  exact ⟨p ^ b * r, xiBdRPlus p ^ a * d, by rw [map_mul, map_pow, map_natCast]; ring⟩

theorem U_mul (hx : x ∈ U k m) (hy : y ∈ U k m') : x * y ∈ U k (m + m') := by
  obtain ⟨r, d, rfl⟩ := hx
  obtain ⟨s, e, h⟩ := hy
  exact ⟨r * s, d * y + p ^ m * aD p r * e, by rw [map_mul, h]; ring⟩

theorem aD_mem_U_zero (r : Ainf p) : aD p r ∈ U k 0 := ⟨r, 0, by simp⟩
theorem pow_mem_U : (p : BdRPlus p) ^ m ∈ U k m := ⟨1, 0, by simp⟩
theorem mul_aD_mem_U (hx : x ∈ U k m) (r : Ainf p) : x * aD p r ∈ U k m := U_mul (m' := 0) hx (aD_mem_U_zero r)

theorem U_cancel (h : p ^ m' * x ∈ U k (m + m')) : x ∈ U k m := by
  obtain ⟨r, d, h⟩ := h
  obtain ⟨d, rfl⟩ := ((G.isUnit_p_bdRPlus (p := p)).pow m').dvd (a := d)
  exact ⟨r, d, (G.isUnit_p_bdRPlus.pow m').mul_left_cancel (h.trans (by ring))⟩

variable (p) in
theorem isBasis : RingSubgroupsBasis fun i : ℕ × ℕ => U (p := p) i.1 i.2 := .of_comm _
  (fun i j => ⟨i ⊔ j, fun _ h => ⟨U_mono le_sup_left le_sup_left h, U_mono le_sup_right le_sup_right h⟩⟩)
  (fun i => ⟨i, Set.mul_subset_iff.2 fun _ a _ b => U_mono le_rfl le_self_add (U_mul a b)⟩) fun x i => by
    obtain ⟨c, r, d, h⟩ := D_bdd x i.1
    refine ⟨(i.1, i.2 + c), fun y hy => U_cancel (m' := c) ?_⟩
    rw [← mul_assoc, mul_comm]
    exact U_mul (m' := 0) hy ⟨r, d, by rw [h]; ring⟩

scoped instance top : TopologicalSpace (BdRPlus p) := (isBasis p).topology
scoped instance nonarch : NonarchimedeanRing (BdRPlus p) := (isBasis p).nonarchimedean
scoped instance unif : UniformSpace (BdRPlus p) := IsTopologicalAddGroup.rightUniformSpace _
scoped instance unifGroup : IsUniformAddGroup (BdRPlus p) := isUniformAddGroup_of_addCommGroup

theorem basis : (𝓝 (0 : BdRPlus p)).HasBasis (fun _ : ℕ × ℕ => True) fun i => U (p := p) i.1 i.2 := (isBasis p).hasBasis_nhds_zero

theorem tendsto_zero {α : Type} {l : Filter α} {u : α → BdRPlus p} : Tendsto u l (𝓝 0) ↔ ∀ k m, ∀ᶠ a in l, u a ∈ U k m := by
  simp [basis.tendsto_right_iff]

theorem tendsto_mul_aD_zero {α : Type} {l : Filter α} {u : α → BdRPlus p} (h : Tendsto u l (𝓝 0)) (r : α → Ainf p) :
    Tendsto (fun a => u a * aD p (r a)) l (𝓝 0) :=
  tendsto_zero.2 fun k m => (tendsto_zero.1 h k m).mono fun _ h => mul_aD_mem_U h _

theorem tendsto_p : Tendsto (fun n : ℕ => (p : BdRPlus p) ^ n) atTop (𝓝 0) :=
  tendsto_zero.2 fun _ m => (eventually_ge_atTop m).mono fun _ h => U_mono le_rfl h pow_mem_U

theorem norm_theta_le_of_mem_U (h : x ∈ U (k + 1) m) : ‖thD p x‖ ≤ ‖(p : ℂ_[p])‖ ^ m := by
  obtain ⟨r, d, rfl⟩ := h
  rw [map_add, map_mul, map_mul, map_pow, map_pow, thetaBdR_xi, thetaBdR_ainfToBdRPlus]
  simpa using mul_le_of_le_one_right (a := ‖(p : ℂ_[p])‖ ^ m) (by positivity) (nOC (θ p r))

theorem dvd_of_mem (h : ∀ m, x ∈ U k m) : xiBdRPlus p ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
  obtain ⟨y, rfl⟩ := (thetaBdR_eq_zero_iff_xi_dvd x).1 (norm_le_zero_iff.1 (le_of_le_max (p := p) (fun m => le_max_of_le_right (norm_theta_le_of_mem_U (h m))) le_rfl))
  rw [pow_succ']
  refine mul_dvd_mul_left _ (ih fun m => ?_)
  obtain ⟨r, d, e⟩ := h m
  obtain ⟨s, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := r) ((G.isUnit_p_bdRPlus.pow m).dvd_mul_left.1 ⟨y - xiBdRPlus p ^ k * d, by linear_combination -e⟩)
  exact ⟨s, d, mul_left_cancel₀ xB_ne_zero (by rw [e, map_mul, xiBdRPlus]; ring)⟩

theorem isClosed_dvd (k : ℕ) : IsClosed {x : BdRPlus p | xiBdRPlus p ^ k ∣ x} := isClosed_of_closure_subset fun _ h => dvd_of_mem fun m =>
  closure_minimal (s := {x : BdRPlus p | xiBdRPlus p ^ k ∣ x}) (t := U (p := p) k m) (fun _ ⟨d, e⟩ => ⟨0, d, by simp [e]⟩)
    ((isBasis p).openAddSubgroup (k, m)).isClosed h

scoped instance t2 : T2Space (BdRPlus p) := IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => by
  by_contra! h
  exact hx (haus_dvd (xiBdRPlus p) fun k => dvd_of_mem fun m => h _ (basis.mem_of_mem (i := (k, m)) trivial))

scoped instance complete : CompleteSpace (BdRPlus p) := by
  have b := (basis (p := p)).uniformity_of_nhds_zero
  have := b.isCountablyGenerated
  refine UniformSpace.complete_of_convergent_controlled_sequences _ (fun n => b.mem_of_mem (i := (n, n)) trivial) fun u h => ?_
  have : ∀ n, ∃ r d, u (n + 1) - u n = p ^ n * aD p r + xiBdRPlus p ^ n * d := fun n => h n n (n + 1) le_rfl n.le_succ
  choose r d e using this
  obtain ⟨R, hR⟩ := prec_dvd (p : Ainf p) (fun n => ∑ i ∈ .range n, p ^ i * r i) (by simp [Finset.sum_range_succ])
  obtain ⟨D, hD⟩ := prec_dvd (xiBdRPlus p) (fun n => ∑ i ∈ .range n, xiBdRPlus p ^ i * d i) (by simp [Finset.sum_range_succ])
  refine ⟨u 0 + aD p R + D, tendsto_sub_nhds_zero_iff.1 (tendsto_zero.2 fun k m => ?_)⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop m] with n hk hm
  obtain ⟨a, ha⟩ := hR n
  obtain ⟨c, hc⟩ := hD n
  have s := Finset.sum_range_sub u n
  have ha := congrArg (aD p) ha
  simp only [e, Finset.sum_add_distrib, map_sub, map_sum, map_mul, map_pow, map_natCast] at s ha
  exact U_mono hk hm ⟨-a, -c, by rw [map_neg]; linear_combination -s - ha - hc⟩

theorem continuous_theta_deRham : Continuous (thD p) := continuous_of_tendsto_nhds_zero _ <|
  (basis.tendsto_iff Metric.nhds_basis_ball).2 fun _ h =>
    let ⟨m, hm⟩ := exists_pow_lt_of_lt_one h (norm_p_lt (p := p))
    ⟨(1, m), trivial, fun _ hx => mem_ball_zero_iff.2 ((norm_theta_le_of_mem_U hx).trans_lt hm)⟩

theorem continuous_deRhamMap : Continuous (qD p) := continuous_of_tendsto_nhds_zero _ <| tendsto_zero.2 fun k m => by
  have p0 : (p : ℚ_[p]) ^ m ≠ 0 := NeZero.ne _
  filter_upwards [Metric.closedBall_mem_nhds 0 (norm_pos_iff.2 p0)] with a ha
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[p], p ^ m * (b : ℚ_[p]) = a :=
    ⟨⟨a / p ^ m, by rw [norm_div]; exact div_le_one_of_le₀ (mem_closedBall_zero_iff.1 ha) (norm_nonneg _)⟩, mul_div_cancel₀ _ p0⟩
  rw [map_mul, map_pow, map_natCast, qD_eq_aD_algebraMap]
  exact mul_aD_mem_U pow_mem_U _

scoped instance contSMul : ContinuousSMul ℚ_[p] (BdRPlus p) := continuousSMul_of_algebraMap _ _ continuous_deRhamMap

theorem extend {A H : Type} [CommRing A] [SeminormedRing H] (i : A →+* H) (e : A →+* BdRPlus p) (d : DenseRange i)
    (h : ∀ k m, ∃ ε > 0, ∀ a, ‖i a‖ ≤ ε → e a ∈ U k m) : ∃ g : H →+* BdRPlus p, Continuous g ∧ ∀ a, g (i a) = e a := by
  let _ := SeminormedRing.induced A H i
  have u := (AddMonoidHomClass.isometry_of_norm i fun _ => rfl).isUniformInducing
  have v : UniformContinuous e := uniformContinuous_of_tendsto_zero <| tendsto_zero.2 fun k m =>
    Metric.nhds_basis_closedBall.eventually_iff.2 ((h k m).imp fun ε h => ⟨h.1, fun a l => h.2 a (mem_closedBall_zero_iff (E := A).1 l)⟩)
  exact ⟨IsDenseInducing.extendRingHom u d v, (uniformContinuous_uniformly_extend u d v).continuous, uniformly_extend_of_ind u d v⟩

theorem pow_mul_teichmuller_mem_U {y : Fl p} (h : nF y ≤ ‖(p : ℂ_[p])‖ ^ m) (k : ℕ) : p ^ k * aD p (tm y) ∈ U k m := by
  obtain ⟨z, rfl⟩ := (pb_pow_dvd_iff_nF_le m y).2 h
  rw [tiltTeichmuller_mul, tiltTeichmuller_pow, map_mul, map_pow, ← mul_assoc, show aD p (tm (pb p)) = p - xiBdRPlus p by simp [xiBdRPlus, xi]]
  refine mul_aD_mem_U ?_ _
  clear h
  induction m generalizing k with
  | zero => simpa using aD_mem_U_zero (k := k) ((p : Ainf p) ^ k)
  | succ m ih =>
  obtain _ | k := k
  · exact ⟨0, (p - xiBdRPlus p) ^ (m + 1), by simp⟩
  obtain ⟨r, d, e⟩ := ih (k + 1)
  obtain ⟨r', d', e'⟩ := ih k
  exact ⟨r - xi p * r', p * (d - d'), by rw [map_sub, map_mul]; unfold xiBdRPlus at *; linear_combination p * e - p * aD p (xi p) * e'⟩

theorem eq_teichmuller_of_tendsto {b : ℕ → BdRPlus p} {y : Fl p} (hb : ∀ n, b (n + 1) ^ p = b n) (hy : ∀ n, thD p (b n) = (rt n y).untilt)
    (h : Tendsto (fun n => p ^ n * b n) atTop (𝓝 0)) : b 0 = aD p (tm y) := by
  let t := fun n => aD p (tm (rt n y))
  suffices ∀ k n, xiBdRPlus p ^ (k + 1) ∣ b n - t n from
    sub_eq_zero.1 (haus_dvd (xiBdRPlus p) fun k => (pow_dvd_pow _ k.le_succ).trans (by simpa only [t, tiltRoot_zero] using this k 0))
  have it : ∀ {b : ℕ → BdRPlus p}, (∀ n, b (n + 1) ^ p = b n) → ∀ n N, b (N + n) ^ p ^ N = b n := fun hb n N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ', pow_mul, add_right_comm, hb, ih]
  intro k
  induction k with
  | zero => intro n; rw [pow_one, ← thetaBdR_eq_zero_iff_xi_dvd, map_sub, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, hy, sub_self]
  | succ k ih =>
  intro n
  have l := (h.sub (tendsto_mul_aD_zero tendsto_p fun n => tm (rt n y))).comp (tendsto_add_atTop_nat n)
  rw [sub_zero] at l
  have l := (tendsto_mul_aD_zero l fun N => tm (rt (N + n) y) ^ (p ^ N - 1)).const_sub (p ^ n * (b n - t n))
  rw [sub_zero] at l
  refine (G.isUnit_p_bdRPlus.pow n).dvd_mul_left.1 ((isClosed_dvd _).mem_of_tendsto l (.of_forall fun N => ?_))
  obtain ⟨c, e⟩ := (pow_dvd_pow_of_dvd (ih (N + n)) 2).trans (sq_dvd_add_pow_sub_sub _ (t (N + n)) (p ^ N))
  rw [add_sub_cancel, it hb, it (b := t) (fun n => by simp only [t, ← map_pow (aD p), ← tiltTeichmuller_pow, tiltRoot_succ_pow]), Nat.cast_pow] at e
  exact ⟨p ^ n * xiBdRPlus p ^ k * c, by simp only [Function.comp_apply, map_pow (aD p), t] at e ⊢; linear_combination p ^ n * e⟩

theorem fD_digit_eq_teichmuller {a : PadicAlgCl p} {f : ℕ} (hf : 0 < f) (h : a ^ p ^ f = a) : ∃ y : Fl p, y ^ p ^ f = y ∧ fD p a = aD p (tm y) := by
  have q : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp.out.one_lt
  have a1 : ‖a‖ ≤ 1 := not_lt.1 fun l => (lt_self_pow₀ l q).ne (by rw [← norm_pow, h])
  obtain ⟨o, ho⟩ : ∃ o : PadicComplexIntegers₃ p, (o : ℂ_[p]) = algebraMap _ _ a :=
    ⟨⟨algebraMap (PadicAlgCl p) ℂ_[p] a, by rw [mem_padicComplexInt_iff_norm_le_one₃, norm_algebraMap']; exact a1⟩, rfl⟩
  have e : o ^ p ^ f = o := Subtype.ext (by rw [SubmonoidClass.coe_pow, ho, ← map_pow, h])
  obtain ⟨y, hy⟩ := ex_seq (fun n => o ^ (p ^ (f - 1)) ^ n) fun n => by
    rw [← pow_mul o, pow_succ, mul_assoc, ← pow_succ, Nat.sub_add_cancel hf, pow_mul', e]
  have fy : y ^ p ^ f = y := tilt_ext_untilt_rt fun n => by rw [map_pow (rt n), map_pow PreTilt.untilt, hy, pow_right_comm o, e]
  have int : ∀ {R : Type} [CommRing R] [Algebra ℚ_[p] R] (x : R), x ^ p ^ f = x → IsIntegral ℚ_[p] x := fun x h =>
    ⟨Polynomial.X ^ p ^ f - Polynomial.X, Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast q), by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, h, sub_self]⟩
  refine ⟨y, fy, int_inj (isIntegral_algClosureToBdRPlus a) (int _ ?_) ?_⟩
  · rw [← map_pow (aD p), ← tiltTeichmuller_pow, fy]
  · rw [thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, ← tiltRoot_zero y, hy, pow_zero, pow_one, ho, PadicComplex.coe_eq]

end ArtinSoluble.C.Rec.ReciprocityPeriods
