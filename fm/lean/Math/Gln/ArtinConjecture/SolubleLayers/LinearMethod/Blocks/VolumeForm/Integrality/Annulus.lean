import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.PrincipalUnitPowers
open Filter Topology Function Bornology UniformSpace
namespace ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
variable {A R S : Type} [CommRing A] [NormedCommRing R] [NormedCommRing S]

theorem exists_tate (O : Subring A) (T : Aˣ) (hT : T.1 ∈ O) (ab : ∀ x, ∃ n : ℤ, (T ^ n).1 * x ∈ O) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    ∃ (U : Type) (_ : NormedCommRing U) (i : A →+* U), IsUltrametricDist U ∧ CompleteSpace U ∧ DenseRange i ∧
      (∀ (n : ℤ) {x o}, o ∈ O → x = (T ^ n).1 * o → ‖i x‖ ≤ r ^ n) ∧ ∀ {x a}, ‖i x‖ < a → ∃ n : ℤ, (∃ o ∈ O, x = (T ^ n).1 * o) ∧ r ^ n < a := by
  obtain ⟨N, N0, le, lt⟩ : ∃ N : A → ℝ, (∀ x, 0 ≤ N x) ∧ (∀ (n : ℤ) {x o}, o ∈ O → x = ↑(T ^ n) * o → N x ≤ r ^ n) ∧
      ∀ {x a}, N x < a → ∃ n : ℤ, (∃ o ∈ O, x = ↑(T ^ n) * o) ∧ r ^ n < a := by
    let s (x : A) : Set ℝ := (r ^ ·) '' {n : ℤ | ∃ o ∈ O, x = ↑(T ^ n) * o}
    have h (x) : ∀ a ∈ s x, 0 ≤ a := Set.forall_mem_image.2 fun _ _ => by positivity
    refine ⟨fun x => sInf (s x), fun x => Real.sInf_nonneg (h x), fun n x o a e => csInf_le ⟨0, h x⟩ ⟨n, ⟨o, a, e⟩, rfl⟩, fun {x a} k => ?_⟩
    obtain ⟨n, hn⟩ := ab x
    exact Set.exists_mem_image.1 (exists_lt_of_csInf_lt (s := s x) ⟨_, -n, ⟨_, hn, by simp⟩, rfl⟩ k)
  have down {m n : ℤ} (h : m ≤ n) {o} (ho : o ∈ O) : ∃ o' ∈ O, ↑(T ^ n) * o = ↑(T ^ m) * o' := by
    obtain ⟨k, rfl⟩ := Int.le.dest h
    exact ⟨_, mul_mem (pow_mem hT k) ho, by simp [zpow_add, mul_assoc]⟩
  have mul (x y) : N (x * y) ≤ N x * N y := le_mul_of_forall_lt₀ fun a ha b hb => by
    obtain ⟨⟨m, ⟨x, hx, rfl⟩, hm⟩, n, ⟨y, hy, rfl⟩, hn⟩ := And.intro (lt ha) (lt hb)
    refine (le (m + n) (mul_mem hx hy) (by rw [zpow_add, Units.val_mul]; ring)).trans ?_
    rw [zpow_add₀ r0.ne']; exact (mul_lt_mul'' hm hn (by positivity) (by positivity)).le
  have add (x y) : N (x + y) ≤ max (N x) (N y) := le_of_forall_gt fun a h => by
    obtain ⟨⟨m, ⟨x, hx, rfl⟩, hm⟩, n, ⟨y, hy, rfl⟩, hn⟩ := (max_lt_iff.1 h).imp lt lt
    obtain ⟨⟨x, hx, e⟩, y, hy, e'⟩ := And.intro (down (min_le_left m n) hx) (down (min_le_right m n) hy)
    exact (le (min m n) (add_mem hx hy) (by rw [e, e', mul_add])).trans_lt (min_rec' (r ^ · < a) hm hn)
  have neg (x) : N (-x) ≤ N x := by
    simpa using (mul (-1) x).trans (mul_le_of_le_one_left (N0 x) (by simpa using le 0 (neg_mem O.one_mem) rfl))
  let ν : RingSeminorm A :=
    { toFun := N
      map_zero' := (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1) fun n => le n O.zero_mem (by simp)).antisymm (N0 0)
      add_le' := fun x y => (add x y).trans (max_le_add_of_nonneg (N0 x) (N0 y))
      neg' := fun x => (neg x).antisymm (by simpa using neg (-x))
      mul_le' := mul }
  have ex (B : Type) [SeminormedCommRing B] : ∃ (U : Type) (_ : NormedCommRing U) (i : B →+* U), CompleteSpace U ∧ DenseRange i ∧ ∀ x, ‖i x‖ = ‖x‖ :=
    ⟨Completion B, inferInstance, Completion.coeRingHom, inferInstance, Completion.denseRange_coe, Completion.norm_coe⟩
  obtain ⟨U, _, i, cp, d, e⟩ : ∃ (U : Type) (_ : NormedCommRing U) (i : A →+* U), CompleteSpace U ∧ DenseRange i ∧ ∀ x, ‖i x‖ = N x :=
    @ex A { ‹CommRing A›, ν.toAddGroupSeminorm.toSeminormedAddCommGroup with norm_mul_le := mul }
  simp only [← e, map_add] at add le lt
  exact ⟨U, ‹_›, i, .isUltrametricDist_of_forall_norm_add_le_max_norm (d.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) add), cp, d, le, lt⟩

structure Conv (f : A →+* R) (t : Rˣ) (P : ℕ → ℤ →₀ A) (u : R) : Prop where
  lim : Tendsto (fun n => (P n).sum fun j a => (t ^ j).1 * f a) atTop (𝓝 u)
  tail : Tendsto (fun x : ℕ × ℤ => (t ^ x.2).1 * f (P x.1 x.2)) (atTop ×ˢ Filter.cofinite) (𝓝 0)

variable {f : A →+* R} {t : Rˣ} {P : ℕ → ℤ →₀ A} {u : R}

theorem Conv.map (h : Conv f t P u) {F : R →+* S} (c : Continuous F) {g : A →+* S} {s : Sˣ} (e : ∀ a, F (f a) = g a) (k : F t = s) :
    Conv g s P (F u) := by
  replace k (j : ℤ) : F (t ^ j).1 = (s ^ j).1 := by rw [← show t.map F.toMonoidHom = s from Units.ext k, ← map_zpow]; rfl
  exact ⟨by simpa only [comp_def, map_finsuppSum, map_mul, e, k] using (c.tendsto _).comp h.1,
    by simpa only [comp_def, map_zero, map_mul, e, k] using (c.tendsto _).comp h.2⟩

theorem Conv.plus [IsUltrametricDist R] (h : Conv f t P u) (k : ∀ j < 0, Tendsto (fun n => f (P n j)) atTop (𝓝 0)) {T : A} (e : f T = t) :
    Tendsto (fun n => f ((P n).sum fun j a => if j < 0 then 0 else T ^ j.toNat * a)) atTop (𝓝 u) := by
  refine h.1.congr_dist (NormedAddGroup.tendsto_nhds_zero.2 fun ε' hε => ?_)
  obtain ⟨ε, ε0, lt⟩ := exists_between hε
  obtain ⟨a, ha, b, hb, tl⟩ := eventually_prod_iff.1 (NormedAddGroup.tendsto_nhds_zero.1 h.2 ε ε0)
  filter_upwards [ha, (eventually_cofinite.1 hb).eventually_all.2 fun j _ => eventually_imp_distrib_left.2 fun l =>
    ((k j l).const_mul (t ^ j).1).norm.eventually_le_const (u := ε) (by simpa)] with n h1 h2
  rw [dist_eq_norm, norm_norm, map_finsuppSum, ← Finsupp.sum_sub]
  refine lt.trans_le' (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ε0.le fun j _ => ?_)
  beta_reduce
  split_ifs with l
  · rw [map_zero, sub_zero]; exact (em (b j)).elim (fun h => (tl h1 h).le) (h2 j · l)
  · lift j to ℕ using not_lt.1 l
    simp [e, ε0.le]

variable (A) in
theorem exists_laurent : ∃ (L : Type) (_ : CommRing L) (C : A →+* L) (T : Lˣ) (co : L →+ ℤ →₀ A),
    (∀ (j : ℤ) a, co ((T ^ j).1 * C a) = .single j a) ∧ (∀ x, ((co x).sum fun j a => (T ^ j).1 * C a) = x) ∧
    ∀ {B : Type} [CommRing B] (f : A →+* B) (t : Bˣ), ∃ F : L →+* B, (∀ a, F (C a) = f a) ∧ F T = t ∧ F T⁻¹.1 = t⁻¹.1 := by
  let T := (AddMonoidAlgebra.of A ℤ).toHomUnits (.ofAdd 1)
  have e (j : ℤ) (a) : (T ^ j).1 * LaurentPolynomial.C a = .single j a := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, LaurentPolynomial.single_eq_C_mul_T, mul_comm]; rfl
  exact ⟨LaurentPolynomial A, inferInstance, LaurentPolynomial.C, T, .mk' (·.coeff) fun _ _ => rfl, fun j a => by rw [e]; rfl,
    fun x => by simp only [e]; exact AddMonoidAlgebra.sum_coeff_single x, fun f t => ⟨LaurentPolynomial.eval₂ f t, by simp,
      by simpa using congrArg (LaurentPolynomial.eval₂ f t) (e 1 1), by simpa using congrArg (LaurentPolynomial.eval₂ f t) (e (-1) 1)⟩⟩

theorem exists_annulus (X : Set A) (k : ℕ) : ∃ (U : Type) (_ : NormedCommRing U) (i : A →+* U) (T : Uˣ), IsUltrametricDist U ∧ CompleteSpace U ∧
    (∀ a, ‖i a‖ ≤ 1) ∧ (∀ x, ‖T.1 * x‖ = 1 / 2 * ‖x‖) ∧ (∀ a ∈ X, ‖T⁻¹.1 ^ k * i a‖ ≤ 1) ∧ (∀ u, ∃ P, Conv i T P u) ∧
    ∀ {R : Type} [NormedCommRing R] [CompleteSpace R] (f : A →+* R) (t : Rˣ) (O : Subring R), IsBounded (O : Set R) → IsTopologicallyNilpotent t.1 →
      t.1 ∈ O → (∀ a, f a ∈ O) → (∀ a ∈ X, t⁻¹.1 ^ k * f a ∈ O) → ∃ F : U →+* R, Continuous F ∧ (∀ a, F (i a) = f a) ∧ F T = t := by
  obtain ⟨L, _, C, T, co, c1, c2, up⟩ := exists_laurent A
  let Y := insert T.1 (Set.range C ∪ (T⁻¹.1 ^ k * C ·) '' X)
  have sub := Subring.subset_closure (s := Y)
  have r0 := one_half_pos (α := ℝ)
  have r1 := one_half_lt_one (α := ℝ)
  generalize (1 / 2 : ℝ) = r at r0 r1
  obtain ⟨U, _, i, _, _, d, le, lt⟩ := exists_tate (.closure Y) T (sub (.inl rfl)) (fun x => by
    obtain ⟨n, hn⟩ := (co x).support.bddBelow
    refine ⟨-n, ?_⟩
    rw [← c2 x, Finsupp.mul_sum]
    refine sum_mem fun j h => ?_
    obtain ⟨j, rfl⟩ := Int.le.dest (hn h)
    simpa [zpow_add, mul_assoc] using Subring.mul_mem _ (Subring.pow_mem _ (sub (.inl rfl)) j) (sub (.inr (.inl ⟨co x (n + j), rfl⟩)))) r0 r1
  have one (x) (h : x ∈ Y) : ‖i x‖ ≤ 1 := by simpa using le 0 (sub h) rfl
  have sc (n : ℤ) (x) : ‖i (T ^ n).1 * x‖ ≤ r ^ n * ‖x‖ := norm_mul_le_of_le (le n (one_mem _) (mul_one _).symm) le_rfl
  refine ⟨U, ‹_›, i.comp C, T.map i, ‹_›, ‹_›, fun a => one _ (.inr (.inl ⟨a, rfl⟩)), fun x => le_antisymm (by simpa using sc 1 x)
    ((le_inv_mul_iff₀ r0).1 (by simpa [← mul_assoc, ← map_mul] using sc (-1) (i T * x))),
    fun a h => by simpa using one _ (.inr (.inr ⟨a, h, rfl⟩)), fun u => ?_, fun f t O bd nil h1 h2 h3 => ?_⟩
  · have mon (o) (h : o ∈ Submonoid.closure Y) : ∃ (j : ℤ) (a : A), o = (T ^ j).1 * C a := by
      induction h using Submonoid.closure_induction with
      | mem _ h => obtain rfl | ⟨a, rfl⟩ | ⟨a, -, rfl⟩ := h; exacts [⟨1, 1, by simp⟩, ⟨0, a, by simp⟩, ⟨-k, a, by rw [zpow_neg, zpow_natCast]; rfl⟩]
      | one => exact ⟨0, 1, by simp⟩
      | mul _ _ _ _ h1 h2 => obtain ⟨⟨j, a, rfl⟩, l, b, rfl⟩ := And.intro h1 h2; exact ⟨j + l, a * b, by simp [zpow_add]; ring⟩
    have bound (x) (j : ℤ) : ‖i ((T ^ j).1 * C (co x j))‖ ≤ ‖i x‖ := le_of_forall_gt fun a h => by
      obtain ⟨n, ⟨o, ho, rfl⟩, hn⟩ := lt h
      refine (le n ?_ (Units.mul_inv_cancel_left _ _).symm).trans_lt hn
      clear h
      rw [Subring.mem_closure_iff] at ho
      induction ho using AddSubgroup.closure_induction with
      | zero => simp
      | neg _ _ a => simpa using a
      | add _ _ _ _ a b => simpa [mul_add] using add_mem a b
      | mem o h =>
        obtain ⟨l, b, rfl⟩ := mon o h
        rw [← mul_assoc (T ^ n).1, ← Units.val_mul, ← zpow_add, c1, Finsupp.single_apply]
        split_ifs with e
        exacts [by simpa [← e, zpow_add, mul_assoc] using Subring.mem_closure_iff.2 (AddSubgroup.subset_closure h), by simp]
    obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 (d u)
    choose x hx using hy
    have e (j : ℤ) (a) : (T.map (i : L →* U) ^ j).1 * i.comp C a = i ((T ^ j).1 * C a) := by rw [← map_zpow, map_mul]; rfl
    refine ⟨fun n => co (x n), by simpa only [e, ← map_finsuppSum, c2, hx], NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq ε hε
    filter_upwards [(eventually_ge_atTop N).prod_mk (co (x N)).support.eventually_cofinite_notMem] with n h
    rw [e]
    exact (hN _ h.1).trans_le' (by simpa [hx, dist_eq_norm, Finsupp.notMem_support_iff.1 h.2] using bound (x n.1 - x N) n.2)
  · obtain ⟨g, g1, g2, g3⟩ := up f t
    have hO : Subring.closure Y ≤ O.comap g := Subring.closure_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩ | ⟨a, h, rfl⟩) <;> simp only [SetLike.mem_coe, Subring.mem_comap, map_mul, map_pow, g1, g2, g3]
      exacts [h1, h2 a, h3 a h])
    have key (ε) (hε : 0 < ε) : ∃ a > 0, ∀ x, ‖i x‖ < a → ‖g x‖ < ε := by
      obtain ⟨B, b⟩ := bd.exists_norm_le
      obtain ⟨n, hn⟩ := eventually_atTop.1 (((Tendsto.norm nil).mul_const B).eventually_lt_const (u := ε) (by simpa))
      refine ⟨r ^ (n : ℤ), by positivity, fun x h => ?_⟩
      obtain ⟨m, ⟨x, hx, rfl⟩, hm⟩ := lt h
      rw [zpow_lt_zpow_iff_right_of_lt_one₀ r0 r1] at hm
      lift m to ℕ using by omega
      simpa [g2] using (norm_mul_le_of_le le_rfl (b _ (hO hx))).trans_lt (hn m (by omega))
    let _ := SeminormedCommRing.induced L U i
    have ui := (AddMonoidHomClass.isometry_of_norm i fun _ => rfl).isUniformInducing
    have uc : UniformContinuous g := uniformContinuous_of_tendsto_zero (Metric.tendsto_nhds_nhds.2 (by simp only [dist_zero_right]; exact key))
    have e := uniformly_extend_of_ind ui d uc
    exact ⟨IsDenseInducing.extendRingHom ui d uc, (uniformContinuous_uniformly_extend ui d uc).continuous, fun a => (e _).trans (g1 a), (e _).trans g2⟩

end ArtinSoluble.L.Blk.BlockVolumeForm.VolumeFormIntegrality
