import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L
namespace Bdry
variable {α R : Type} [CommRing R] {I : Ideal R} {T : R} {c : ℕ} {k l : ℤ}

def OrdGe (c : ℕ) (k : ℤ) (x : Bdry I T) : Prop := Over c 0 (((isUnit_T I T).unit⁻¹ ^ k).val * x)

section
variable {x y : Bdry I T}
theorem ordGe_nat {j : ℕ} : OrdGe c j x ↔ Over c 0 (inv I T ^ j * x) := by rw [OrdGe, zpow_natCast]; rfl
theorem ordGe_neg {m : ℕ} : OrdGe c (-m) x ↔ Over c m x := by
  rw [OrdGe, ← over_inv_pow_mul_iff m, inv_zpow', neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
    mul_left_comm, ← mul_assoc, pow_mul_inv_pow, one_mul, add_zero]
theorem OrdGe.mul (h : OrdGe c k x) (h' : OrdGe c l y) : OrdGe c (k + l) (x * y) := by
  rw [OrdGe, zpow_add, Units.val_mul, mul_mul_mul_comm]; exact Over.mul h h'
theorem OrdGe.anti (h : OrdGe c k x) (e : l ≤ k) : OrdGe c l x := by
  obtain ⟨j, rfl⟩ := Int.le.dest e
  rw [OrdGe, add_comm, zpow_add, Units.val_mul, mul_assoc] at h
  simpa only [pow_zero, one_mul, OrdGe] using (ordGe_nat.1 h).anti j.zero_le

theorem OrderZero.eventually_over [Regular I T] (h : OrderZero x) (hx : IsOver x) : ∀ᶠ c in atTop, Over c 0 x := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, m, h⟩ := hx.sub (isOver_algebraMap u.1)
  exact (eventually_ge_atTop (c + m)).mono fun _ e => by simpa using ((h.of_mem hu).mono e le_rfl).add (over_algebraMap u.1)
end

variable (I T c) in
def banachSubalgebra : Subalgebra R (Bdry I T) where
  carrier := {x | ∃ m, Over c m x}
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩
  add_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨_, (h.mono le_rfl (le_max_left m n)).add (k.mono le_rfl (le_max_right m n))⟩
  algebraMap_mem' a := ⟨0, over_algebraMap a⟩

variable (I T c) in
def BoundedBanachRing : Type := banachSubalgebra I T c

namespace BoundedBanachRing
instance commRing : CommRing (BoundedBanachRing I T c) := inferInstanceAs (CommRing (banachSubalgebra I T c))

variable (I T c) in
def of : R →+* BoundedBanachRing I T c := algebraMap R (banachSubalgebra I T c)
def out : BoundedBanachRing I T c →+* Bdry I T := (banachSubalgebra I T c).val.toRingHom

@[simp] theorem out_of (a : R) : out (of I T c a) = algebraMap R _ a := rfl
theorem out_injective : Function.Injective (out : BoundedBanachRing I T c → _) := Subtype.val_injective
theorem exists_over (x : BoundedBanachRing I T c) : ∃ m, Over c m (out x) := x.2
theorem exists_out {m : ℕ} {x : Bdry I T} (h : Over c m x) : ∃ y : BoundedBanachRing I T c, out y = x := ⟨⟨x, m, h⟩, rfl⟩

variable [Regular I T] [IsNoetherianRing R] [IsAdicComplete (Ideal.span {T}) R] {x : BoundedBanachRing I T c}

variable (I T c) in
theorem exists_norm : ∃ N : RingNorm (BoundedBanachRing I T c), IsNonarchimedean N ∧ (∀ x ≠ 0, ∃ k : ℤ, N x = 2⁻¹ ^ k) ∧
    ∀ x (k : ℤ), N x ≤ 2⁻¹ ^ k ↔ OrdGe c k (out x) := by
  have H (x : BoundedBanachRing I T c) : ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ (x ≠ 0 → ∃ k : ℤ, r = 2⁻¹ ^ k) ∧
      ∀ k : ℤ, r ≤ 2⁻¹ ^ k ↔ OrdGe c k (out x) := by
    by_cases h : x = 0
    · exact ⟨0, le_rfl, by simp [h], absurd h, fun k => iff_of_true (by positivity) (by simp [h, OrdGe, over_zero])⟩
    obtain ⟨j, hj⟩ := not_forall.1 (mt (eq_zero_of_forall_over (c := c)) ((map_ne_zero_iff out out_injective).2 h))
    obtain ⟨k, hk, e⟩ := Int.exists_greatest_of_bdd (P := (OrdGe c · (out x)))
      ⟨j, fun k h => le_of_not_ge fun e => hj (ordGe_nat.1 (h.anti e))⟩ ⟨_, ordGe_neg.2 x.exists_over.choose_spec⟩
    exact ⟨2⁻¹ ^ k, by positivity, iff_of_false (by positivity) h, fun _ => ⟨k, rfl⟩, fun l =>
      (zpow_le_zpow_iff_right_of_lt_one₀ (by norm_num) two_inv_lt_one).trans ⟨hk.anti, e l⟩⟩
  choose N h0 hz hv hle using H
  have z := (hz 0).2 rfl
  have ha : IsNonarchimedean N := fun x y => by
    wlog e : N x ≤ N y generalizing x y
    · rw [add_comm, max_comm]; exact this _ _ (le_of_not_ge e)
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨k, hk⟩ := hv y hy
    rw [max_eq_right e, hk, hle, map_add, OrdGe, mul_add]
    exact Over.add ((hle x k).1 (hk ▸ e)) ((hle y k).1 hk.le)
  have hn x : N (-x) ≤ N x := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨k, hk⟩ := hv x hx
    rw [hk, hle, map_neg, OrdGe, mul_neg]; exact Over.neg ((hle x k).1 hk.le)
  refine ⟨⟨⟨⟨N, z, fun x y => (ha x y).trans (max_le_add_of_nonneg (h0 x) (h0 y)), fun x => (hn x).antisymm (by simpa using hn (-x))⟩,
    fun x y => show N (x * y) ≤ N x * N y from ?_⟩, fun x => (hz x).1⟩, ha, hv, hle⟩
  by_cases h : x * y = 0
  · rw [h, z]; exact mul_nonneg (h0 x) (h0 y)
  obtain ⟨k, hk⟩ := hv x (left_ne_zero_of_mul h)
  obtain ⟨l, hl⟩ := hv y (right_ne_zero_of_mul h)
  rw [hk, hl, ← zpow_add₀ (by norm_num), hle, map_mul]
  exact ((hle x k).1 hk.le).mul ((hle y l).1 hl.le)

instance instNormedCommRing : NormedCommRing (BoundedBanachRing I T c) := { (exists_norm I T c).choose.toNormedRing with mul_comm := mul_comm }
instance : IsUltrametricDist (BoundedBanachRing I T c) := .isUltrametricDist_of_isNonarchimedean_norm (exists_norm I T c).choose_spec.1

theorem exists_norm_eq (h : x ≠ 0) : ∃ k : ℤ, ‖x‖ = 2⁻¹ ^ k := (exists_norm I T c).choose_spec.2.1 x h
theorem norm_le_iff : ‖x‖ ≤ 2⁻¹ ^ k ↔ OrdGe c k (out x) := (exists_norm I T c).choose_spec.2.2 x k
theorem norm_le_pow {j : ℕ} : ‖x‖ ≤ 2⁻¹ ^ j ↔ Over c 0 (inv I T ^ j * out x) := by rw [← zpow_natCast, norm_le_iff, ordGe_nat]
theorem norm_le_two_pow {m : ℕ} : ‖x‖ ≤ 2 ^ m ↔ Over c m (out x) := by rw [← ordGe_neg, ← norm_le_iff]; simp
theorem norm_of_le (a : R) : ‖of I T c a‖ ≤ 1 := (norm_le_two_pow.2 (over_algebraMap a)).trans_eq (pow_zero _)
theorem norm_of_mem {a : R} (h : a ∈ I) : ‖of I T c a‖ ≤ 2⁻¹ ^ c := by
  rw [norm_le_pow, mul_comm]; exact over_term (k := 1) (by simpa) (by simp)
theorem norm_T_le : ‖of I T c T‖ ≤ 2⁻¹ := by rw [← pow_one 2⁻¹, norm_le_pow, mul_comm]; simpa using over_one

theorem norm_of_mem_sup {a b : R} {r : ℝ} (h : a ∈ Ideal.span {b} ⊔ I) (hb : ‖of I T c b‖ ≤ r) (hc : 2⁻¹ ^ c ≤ r) : ‖of I T c a‖ ≤ r := by
  obtain ⟨u, v, hv, rfl⟩ := Ideal.mem_span_singleton_sup.1 h
  exact Pow.add_le ((norm_mul_le_of_le (norm_of_le u) hb).trans_eq (one_mul r)) ((norm_of_mem hv).trans hc) (by rw [map_add, map_mul])

variable (I T c) in
theorem exists_unit_T : ∃ u : (BoundedBanachRing I T c)ˣ, u.1 = of I T c T ∧ ‖(↑u⁻¹ : BoundedBanachRing I T c)‖ ≤ 2 := by
  obtain ⟨v, hv⟩ := exists_out (over_inv (I := I) (T := T) (c := c))
  exact ⟨.mkOfMulEqOne (of I T c T) v (out_injective (by simp [hv])), rfl,
    ((norm_le_two_pow (x := v)).2 (hv ▸ over_inv)).trans_eq (pow_one 2)⟩

instance [Nontrivial (Bdry I T)] : NormOneClass (BoundedBanachRing I T c) :=
  have := (out : BoundedBanachRing I T c →+* _).domain_nontrivial
  ⟨le_antisymm (by simpa using norm_of_le (I := I) (T := T) (c := c) 1) (one_le_norm_one _)⟩

theorem tendsto_iff {l : Filter α} {y : α → BoundedBanachRing I T c} : Tendsto y l (𝓝 x) ↔ Tends c (fun i => out (y i)) l (out x) := by
  rw [(Metric.nhds_basis_closedBall_pow (r := 2⁻¹) (by norm_num) two_inv_lt_one).tendsto_right_iff]
  simp only [Metric.mem_closedBall, dist_eq_norm, norm_le_pow, map_sub, true_imp_iff, Tends]

instance instCompleteSpace : CompleteSpace (BoundedBanachRing I T c) := Metric.complete_of_cauchySeq_tendsto fun u hu => by
  have h (j : ℕ) : ∃ n, ∀ᶠ i in atTop, Over c 0 (inv I T ^ j * (out (u i) - out (u n))) :=
    (Metric.cauchySeq_iff'.1 hu (2⁻¹ ^ j) (by positivity)).imp fun n h => (eventually_ge_atTop n).mono fun i e => by
      rw [← map_sub, ← norm_le_pow, ← dist_eq_norm]; exact (h i e).le
  obtain ⟨y, hy⟩ := exists_tends fun j => ⟨_, (h j).choose_spec⟩
  obtain ⟨i, hi⟩ := (hy 0).exists
  obtain ⟨m, hm⟩ := (u i).exists_over
  obtain ⟨y, rfl⟩ := exists_out (c := c) (m := m) (x := y) (by simpa using hm.sub (hi.mono le_rfl m.zero_le))
  exact ⟨y, tendsto_iff.2 hy⟩

theorem null_iff {y : α → BoundedBanachRing I T c} : Null c (fun i => out (y i)) ↔ Tendsto y cofinite (𝓝 0) := by
  refine ⟨fun h => tendsto_iff.2 (by simpa [Tends] using h.null), fun h => ⟨?_, by simpa [Tends] using tendsto_iff.1 h⟩⟩
  obtain ⟨B, hB⟩ := h.norm.bddAbove_range_of_cofinite
  exact (pow_unbounded_of_one_lt B one_lt_two).imp fun m h i => norm_le_two_pow.1 ((hB ⟨i, rfl⟩).trans h.le)

variable {C A : Type} [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] {e : R → A} {t : C}

def point (h : Conv I T c e t) : BoundedBanachRing I T c →+* A where
  toFun x := val e t (out x)
  map_zero' := h.val_zero
  map_one' := h.val_one
  map_add' x y := h.val_add x.exists_over.choose_spec y.exists_over.choose_spec
  map_mul' x y := h.val_mul x.exists_over.choose_spec y.exists_over.choose_spec

theorem point_apply (h : Conv I T c e t) (x) : point h x = val e t (out x) := rfl
theorem point_of (h : Conv I T c e t) (a : R) : point h (of I T c a) = e a := h.val_algebraMap a
theorem continuous_point (h : Conv I T c e t) : Continuous (point h) :=
  continuous_iff_continuousAt.2 fun x => h.tendsto x.exists_over.choose_spec (tendsto_iff.1 tendsto_id)

theorem norm_point [NormMulClass A] [NormOneClass A] [IsUltrametricDist A] (h : Conv I T c e t) :
    ∃ s : ℝ, 0 < s ∧ 2⁻¹ ^ s = ‖t‖ ∧ ∀ x, ‖point h x‖ ≤ ‖x‖ ^ s := by
  have e := Real.rpow_logb (b := 2⁻¹) (by norm_num) (by norm_num) h.pos
  refine ⟨_, Real.logb_pos_of_base_lt_one (by norm_num) two_inv_lt_one h.pos h.norm_lt, e, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero]; positivity
  obtain ⟨k, hk⟩ := exists_norm_eq hx
  have o := norm_le_iff.1 hk.le
  rw [hk, ← Real.rpow_zpow_comm (by norm_num), e, point_apply]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · have := h.norm_le (ordGe_nat.1 o)
    rwa [h.val_inv_pow_mul x.exists_over.choose_spec, norm_smul, norm_inv, norm_pow, pow_zero, inv_one,
      inv_mul_le_one₀ (pow_pos h.pos _)] at this
  · simpa using h.norm_le (ordGe_neg.1 o)

end BoundedBanachRing
end Bdry

namespace Edge
open Iwasawa Bdry
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} (Λ : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] (E : Edge p G)

theorem of_sub_one_mem_of_le {d g : G} (hd : d ∈ E.D) (hg : g ∈ E.D) (e : ℕ)
    (h : ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ e * ‖(E.ℓ d).toAdd‖) :
    Iwasawa.of Λ g - 1 ∈ Ideal.span {(Iwasawa.of Λ d - 1) ^ p ^ e} ⊔ E.I Λ := by
  have h1 : augIdeal Λ (insert (d ^ p ^ e) {d | d ∈ E.D ∧ E.ℓ d = 1}) ≤ Ideal.span {(Iwasawa.of Λ d - 1) ^ p ^ e} ⊔ E.I Λ := by
    refine augIdeal_le.2 ?_
    rintro g (rfl | hg)
    · obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (Iwasawa.of Λ d - 1) 1 e
      rw [sub_add_cancel] at hr
      exact Ideal.mem_span_singleton_sup.2 ⟨1, _, Ideal.mul_mem_right ((Iwasawa.of Λ d - 1) * r) _ (E.natCast_mem_I (Λ := Λ)),
        by rw [map_pow, hr]; ring⟩
    · exact Ideal.mem_sup_right (E.of_sub_one_mem_I Λ hg.1 hg.2)
  rw [← augIdeal_topologicalClosure (p := p)] at h1
  exact h1 (of_sub_one_mem_augIdeal (E.mem_of_norm_le (pow_mem hd (p ^ e)) hg (by simpa using h) (Subgroup.isClosed_topologicalClosure _)
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl)))
    fun x a b => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨a, b⟩))))

theorem banach_exists_multiplicative_pseudoUniformiser (hD : E.D = ⊤) {d : G} (hd : E.ℓ d ≠ 1) (e : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ᶠ c in atTop, t < 1 ∧
    ∃ U : (BoundedBanachRing (E.I Λ) (E.T Λ) c)ˣ, U.1 = BoundedBanachRing.of _ _ c (Iwasawa.of Λ d) - 1 ∧ ‖U.1‖ ≤ t ∧ ‖U⁻¹.1‖ ≤ t⁻¹ ∧
      ‖(p : BoundedBanachRing (E.I Λ) (E.T Λ) c)‖ ≤ t ^ e ∧
      ∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ e * ‖(E.ℓ d).toAdd‖ → ‖BoundedBanachRing.of (E.I Λ) (E.T Λ) c (Iwasawa.of Λ g) - 1‖ ≤ t ^ e := by
  have m g : g ∈ E.D := hD ▸ trivial
  obtain ⟨k, u, hu, eq⟩ := E.exists_order hD (x := algebraMap _ (E.𝔸 Λ) (Iwasawa.of Λ d - 1)) fun h => by
    rw [algebraMap_mem_ideal, ← red_eq_zero] at h
    have : Iwasawa.of (ResidueField Λ) (d : G ⧸ E.D₀) = 1 := by simpa [red, sub_eq_zero] using! h
    exact hd ((QuotientGroup.eq_one_iff d).1 ((map_eq_one_iff _ (of_injective (p := p))).1 this)).2
  have h1 c (k : ℤ) : Over c (-k).toNat (↑((isUnit_T (E.I Λ) (E.T Λ)).unit ^ k) : E.𝔸 Λ) := by
    rw [unit_T_zpow]; exact (over_inv_pow _).smul _
  have h2 : u.IsOver := by
    simpa only [eq, zpow_neg, Units.inv_mul_cancel_left] using (h1 0 (-k)).isOver.mul (isOver_algebraMap (Iwasawa.of Λ d - 1))
  obtain ⟨v, hv⟩ := hu.isUnit.exists_right_inv
  have t0 : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  refine ⟨_, t0, ?_⟩
  filter_upwards [hu.eventually_over h2, (OrderZero.of_mul (by rw [mul_comm, hv]; exact orderZero_one) hu).eventually_over
    (h2.of_mul_eq_one hv), eventually_ne_atTop 0, (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      two_inv_lt_one).eventually_le_const (pow_pos t0 e)] with c a b c0 hc
  obtain ⟨w, hw⟩ := BoundedBanachRing.exists_out ((h1 c (-k)).mul b)
  have e1 : BoundedBanachRing.of _ _ c (Iwasawa.of Λ d - 1) * w = 1 := BoundedBanachRing.out_injective <| by
    rw [map_mul, BoundedBanachRing.out_of, eq, hw, mul_mul_mul_comm, hv]; simp
  have n1 : ‖BoundedBanachRing.of (E.I Λ) (E.T Λ) c (Iwasawa.of Λ d - 1)‖ ≤ 2⁻¹ ^ k := by
    rwa [BoundedBanachRing.norm_le_iff, BoundedBanachRing.out_of, eq, OrdGe, inv_zpow, Units.inv_mul_cancel_left]
  have n2 : ‖w‖ ≤ (2⁻¹ ^ k)⁻¹ := by rwa [← zpow_neg, BoundedBanachRing.norm_le_iff, hw, OrdGe, inv_zpow, Units.inv_mul_cancel_left]
  generalize (2⁻¹ : ℝ) ^ k = t at t0 hc n1 n2
  have t1 : t < 1 := by
    have := norm_mul_le_of_le (BoundedBanachRing.norm_of_mem_sup (E.of_sub_one_mem_sup Λ (m d)) BoundedBanachRing.norm_T_le
      (pow_le_of_le_one (by norm_num) two_inv_lt_one.le c0)) n2
    rw [e1, norm_one, le_mul_inv_iff₀ t0] at this
    linarith
  refine ⟨t1, .mkOfMulEqOne _ _ e1, by simp, n1, n2, ?_, fun g h => ?_⟩
  · simpa using (BoundedBanachRing.norm_of_mem (T := E.T Λ) (E.natCast_mem_I (Λ := Λ))).trans hc
  rw [← map_one (BoundedBanachRing.of (E.I Λ) (E.T Λ) c), ← map_sub]
  refine BoundedBanachRing.norm_of_mem_sup (E.of_sub_one_mem_of_le Λ (m d) (m g) e h) ?_ hc
  rw [map_pow]
  exact ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) n1 _)).trans
    (pow_le_pow_of_le_one t0.le t1.le (Nat.lt_pow_self hp.out.one_lt).le)

end Edge
end ArtinSoluble.L
