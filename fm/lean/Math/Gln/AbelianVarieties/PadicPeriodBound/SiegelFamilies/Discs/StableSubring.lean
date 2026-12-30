import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties

open Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.C
variable {q n g : ℕ} [Fact q.Prime] {κ : Type} {Y : Amb q n g κ}

def ub (h : ‖(1 : Y.A)‖ = 1) : Subring Y.A where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := h.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem nml {a b : Y.A} (h : ‖a‖ ≤ 1) : ‖a * b‖ ≤ ‖b‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem ambient_norm_add_le_of_both_le {a b : Y.A} {ρ} (h : ‖a‖ ≤ ρ) (k : ‖b‖ ≤ ρ) : ‖a + b‖ ≤ ρ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem nq (k : ℕ) (x : Y.A) : ‖(q : Y.A) ^ k * x‖ = (q : ℝ)⁻¹ ^ k * ‖x‖ := by
  rw [← map_natCast (algebraMap ℚ_[q] Y.A), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
theorem q0 : 0 < (q : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : q.Prime).pos)
theorem q1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
theorem inv_mem {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) {w w' : Y.A} (hw : w ∈ V) (n : ‖1 - w‖ < 1) (e : w' * w = 1) : w' ∈ V := by
  refine c.mem_of_tendsto (b := atTop) (f := fun k => ∑ i ∈ Finset.range k, (1 - w) ^ i) ?_
    (.of_forall fun k => sum_mem fun i _ => pow_mem (sub_mem (one_mem _) hw) i)
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one n).const_sub 1).const_mul w'
  simp only [← mul_neg_geom_sum, sub_sub_cancel, ← mul_assoc, e, one_mul, sub_zero, mul_one] at this
  exact this

theorem sat_pow {V : Subring Y.A} (hV : Y.Sat V) (m : ℕ) {x : Y.A} (h1 : ‖x‖ ≤ 1) (hx : q ^ m * x ∈ V) : x ∈ V := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    refine ih (hV.2.2 _ ((nml (hV.2.1 _ (pow_mem (natCast_mem V q) m))).trans h1) ?_)
    rwa [← mul_assoc, ← pow_succ']
theorem sat_nat {V : Subring Y.A} (hV : Y.Sat V) {N : ℕ} (hN : N ≠ 0) {x : Y.A} (h1 : ‖x‖ ≤ 1) (hx : N * x ∈ V) : x ∈ V := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN q (Fact.out : q.Prime).ne_one
  have mx : m * x ∈ V := sat_pow hV k ((nml (hV.2.1 _ (natCast_mem V m))).trans h1) (by simpa [mul_assoc] using hx)
  obtain ⟨b, a, e⟩ := Nat.isCoprime_iff_coprime.2 (((Fact.out : q.Prime).coprime_iff_not_dvd).2 hm)
  have e' : (1 : Y.A) - q * b = a * m := by
    have := congrArg (Int.cast : ℤ → Y.A) e
    push_cast at this
    linear_combination -this
  have n : ‖(q : Y.A) * b‖ < 1 := by
    have := nq 1 (b : Y.A)
    simp only [pow_one] at this
    exact this.trans_lt (mul_lt_one_of_nonneg_of_lt_one_left q0.le q1 (hV.2.1 _ (intCast_mem V b)))
  refine hV.1.mem_of_tendsto (by simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one n).const_sub 1).mul_const x) (.of_forall fun k => ?_)
  rw [← mul_neg_geom_sum, e', mul_right_comm, mul_assoc (a : Y.A)]
  exact mul_mem (mul_mem (intCast_mem V a) mx) (sum_mem fun i _ => pow_mem (mul_mem (natCast_mem V q) (intCast_mem V b)) i)
theorem sat_sum {V : Subring Y.A} (hV : Y.Sat V) {α : Type} {f : α → Y.A} {x} (h : HasSum f x) (hf : ∀ a, ∃ N : ℕ, N ≠ 0 ∧ N * f a ∈ V)
    (h1 : ‖x‖ ≤ 1) : x ∈ V := by
  classical
  choose N N0 hN using hf
  refine hV.1.mem_of_tendsto h ((Metric.tendsto_nhds.1 h 1 one_pos).mono fun T hT => ?_)
  refine sat_nat hV (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ T) => N0 a) ?_ ?_
  · rw [← sub_add_cancel (∑ a ∈ T, f a) x]
    exact ambient_norm_add_le_of_both_le (dist_eq_norm (∑ a ∈ T, f a) x ▸ hT.le) h1
  · rw [Finset.mul_sum]
    refine sum_mem fun a ha => ?_
    rw [← Finset.prod_erase_mul _ _ ha, Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem V _) (hN a)
theorem dp_rat {V : Subring Y.A} {r} {t : Fin r → Y.A} (ht : ∀ s, t s ∈ V) (a) {y} (hy : y ∈ V) : ∃ N : ℕ, N ≠ 0 ∧ N * (Y.dp t a * y) ∈ V := by
  have N0 : ∏ s, (a s).factorial ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => (a s).factorial_ne_zero
  refine ⟨_, N0, ?_⟩
  rw [← mul_assoc, Amb.dp, ← map_natCast (algebraMap ℚ_[q] Y.A), ← Algebra.smul_def, smul_inv_smul₀ (by exact_mod_cast N0)]
  exact mul_mem (prod_mem fun s _ => pow_mem (ht s) _) hy

def kp (V : Subring Y.A) (D : Derivation ℤ Y.A Y.A) : Subring Y.A where
  carrier := V ∩ D ⁻¹' V
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [Set.mem_preimage, D.leibniz]; exact add_mem (mul_mem a.1 b.2) (mul_mem b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, by rw [Set.mem_preimage, map_add]; exact add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, by rw [Set.mem_preimage, map_neg]; exact neg_mem a.2⟩
theorem isClosed_derivation_stable_part {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) {D : Derivation ℤ Y.A Y.A} (hD : Continuous D) : IsClosed (kp V D : Set Y.A) :=
  c.inter (c.preimage hD)
def kz (D : Derivation ℤ Y.A Y.A) : Subring Y.A where
  carrier := {x | D x = 0}
  mul_mem' a b := by simp_all
  one_mem' := by simp
  add_mem' a b := by simp_all
  zero_mem' := by simp
  neg_mem' a := by simp_all

variable (Y) in
def iq : Y.A := algebraMap ℚ_[q] Y.A (q : ℚ_[q])⁻¹
theorem primeInv_mul_prime : iq Y * q = 1 := by
  rw [iq, ← map_natCast (algebraMap ℚ_[q] Y.A), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast (Fact.out : q.Prime).ne_zero), map_one]
theorem d_q (D : Derivation ℤ Y.A Y.A) (N : ℕ) (x) : D (q ^ N * x) = q ^ N * D x := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
theorem derivation_primeInv_mul (D : Derivation ℤ Y.A Y.A) (x) : D (iq Y * x) = iq Y * D x := by
  have := d_q D 1 (iq Y * x)
  rw [pow_one, ← mul_assoc, mul_comm _ (iq Y), primeInv_mul_prime, one_mul] at this
  rw [this, ← mul_assoc, primeInv_mul_prime, one_mul]
theorem niq {x : Y.A} (h : ‖x‖ ≤ (q : ℝ)⁻¹) : ‖iq Y * x‖ ≤ 1 := by
  have := nq 1 (iq Y * x)
  rw [pow_one, pow_one, ← mul_assoc, mul_comm _ (iq Y), primeInv_mul_prime, one_mul] at this
  exact le_of_mul_le_mul_left (by rwa [← this, mul_one]) q0
variable (Y) in
def δ (k : Fin g) : Derivation ℤ Y.A Y.A := (-iq Y) • Y.X.d (wi k)
theorem δ_eq (k x) : δ Y k x = -(iq Y * Y.X.d (wi k) x) := by simp [δ]
theorem d_eq (k x) : Y.X.d (wi k) x = -(q * δ Y k x) := by rw [δ_eq, mul_neg, neg_neg, ← mul_assoc, mul_comm _ (iq Y), primeInv_mul_prime, one_mul]
variable (Y) in
def P (s : Set κ) : Subring Y.A :=
  (Subring.closure {x | ∃ S : Subring Y.A, S ≤ Y.X.G s ∧ (∀ k, ∀ x ∈ S, δ Y k x ∈ S) ∧ x ∈ S}).topologicalClosure
theorem P_cl (s) : IsClosed (P Y s : Set Y.A) := Subring.isClosed_topologicalClosure _
theorem le_P {s} {S : Subring Y.A} (h : S ≤ Y.X.G s) (h' : ∀ k, ∀ x ∈ S, δ Y k x ∈ S) : S ≤ P Y s :=
  fun _ hx => Subring.le_topologicalClosure _ (Subring.subset_closure ⟨S, h, h', hx⟩)

variable [Fintype κ] (h : Y.Ok)
include h
theorem baseRing_le_chartRing₃ (s) : Y.X.L ≤ Y.X.B s := fun _ hx => (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem uB {s i} (hi : i ∈ s) (j) : Y.X.u i j ∈ Y.X.B s := (h.gen s).1 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩))
theorem chartRing_le_extendedChartRing₂ (s) : Y.X.B s ≤ Y.X.G s := fun _ hx => (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inl hx))
theorem pG {s i} (hi : i ∈ s) (k) : Y.X.ph i k ∈ Y.X.G s := (h.gen s).2 ▸ Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨i, hi, k, rfl⟩))
theorem B_le {s} {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) (hL : Y.X.L ≤ V) (hu : ∀ i ∈ s, ∀ j, Y.X.u i j ∈ V) : Y.X.B s ≤ V :=
  (h.gen s).1 ▸ Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (by rintro _ (a | ⟨i, hi, j, rfl⟩); exacts [hL a, hu i hi j])) c
theorem G_le {s} {V : Subring Y.A} (c : IsClosed (V : Set Y.A)) (hB : Y.X.B s ≤ V) (hp : ∀ i ∈ s, ∀ k, Y.X.ph i k ∈ V) : Y.X.G s ≤ V :=
  (h.gen s).2 ▸ Subring.topologicalClosure_minimal _ (Subring.closure_le.2 (by rintro _ (a | ⟨i, hi, j, rfl⟩); exacts [hB a, hp i hi j])) c
theorem B_cl (s) : IsClosed (Y.X.B s : Set Y.A) := (h.gen s).1 ▸ Subring.isClosed_topologicalClosure _
theorem G_cl (s) : IsClosed (Y.X.G s : Set Y.A) := (h.gen s).2 ▸ Subring.isClosed_topologicalClosure _
theorem BB {s s'} (k : s ⊆ s') : Y.X.B s ≤ Y.X.B s' := B_le h (B_cl h _) (baseRing_le_chartRing₃ h _) fun _ hi => uB h (k hi)
theorem GG {s s'} (k : s ⊆ s') : Y.X.G s ≤ Y.X.G s' := G_le h (G_cl h _) ((BB h k).trans (chartRing_le_extendedChartRing₂ h _)) fun _ hi => pG h (k hi)
theorem cd (t) : Continuous (Y.X.d t) := AddMonoidHomClass.continuous_of_bound (Y.X.d t) 1 (by simpa using fun x => (h.bd x).1 t)
theorem cδ (k) : Continuous (δ Y k) := (((cd h (wi k)).const_mul _).neg).congr fun x => (δ_eq k x).symm
theorem dwB {s x} (hx : x ∈ Y.X.B s) (k) : Y.X.d (wi k) x = 0 :=
  B_le h (V := kz _) (isClosed_eq (cd h _) continuous_const) (h.rules.1.base.1 _) (fun i _ j => (h.rules.1.du i j k).1) hx
theorem dB {s x} (hx : x ∈ Y.X.B s) (t) : Y.X.d t x ∈ Y.X.B s := by
  refine Fin.addCases (fun k => ?_) (fun k => (dwB h hx k).symm ▸ zero_mem _) t
  exact (B_le h (isClosed_derivation_stable_part (B_cl h s) (cd h _)) (fun y hy => ⟨baseRing_le_chartRing₃ h s hy, by simp [h.rules.1.base.1 _ y hy]⟩)
    (fun i hi j => ⟨uB h hi j, BB h (Set.singleton_subset_iff.2 hi) (h.rules.1.du i j k).2.2⟩) hx).2
theorem derivation_primitive_mem_chartRing (i k t) : Y.X.d t (Y.X.ph i k) ∈ Y.X.B {i} :=
  Fin.addCases (fun l => (h.rules.1.dph i l k).2.2) (fun l => by
    rw [(h.rules.1.dph i l k).1]; split_ifs; exacts [neg_mem (one_mem _), zero_mem _]) t
theorem dG {s x} (hx : x ∈ Y.X.G s) (t) : Y.X.d t x ∈ Y.X.G s :=
  (G_le h (isClosed_derivation_stable_part (G_cl h s) (cd h _)) (fun _ hy => ⟨chartRing_le_extendedChartRing₂ h s hy, chartRing_le_extendedChartRing₂ h s (dB h hy t)⟩)
    (fun i hi k => ⟨pG h hi k, chartRing_le_extendedChartRing₂ h s (BB h (Set.singleton_subset_iff.2 hi) (derivation_primitive_mem_chartRing h i k t))⟩) hx).2
theorem δd (k t x) : δ Y k (Y.X.d t x) = Y.X.d t (δ Y k x) := by rw [δ_eq, δ_eq, map_neg, derivation_primeInv_mul, h.rules.1.com.1]
theorem δδ (k l x) : δ Y k (δ Y l x) = δ Y l (δ Y k x) := by rw [δ_eq l, map_neg, derivation_primeInv_mul, δd h, δ_eq l]
theorem δB {s x} (hx : x ∈ Y.X.B s) (k) : δ Y k x = 0 := by rw [δ_eq, dwB h hx, mul_zero, neg_zero]
theorem stableSubring_le_extendedChartRing (s) : P Y s ≤ Y.X.G s :=
  Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun _ ⟨_, a, _, b⟩ => a b) (G_cl h s)
theorem δP {s x} (hx : x ∈ P Y s) (k) : δ Y k x ∈ P Y s :=
  (Subring.topologicalClosure_minimal _ ((Subring.closure_le (t := kp (P Y s) (δ Y k))).2 (by
    rintro _ ⟨_, a, b, c⟩; exact ⟨le_P a b c, le_P a b (b k _ c)⟩)) (isClosed_derivation_stable_part (P_cl s) (cδ h k)) hx).2
theorem coind {s} (T : Set Y.A) (hT : ∀ x ∈ T, x ∈ Y.X.G s ∧ ∀ V : Subring Y.A, T ⊆ V → P Y s ≤ V → ∀ k, δ Y k x ∈ V) : T ⊆ P Y s := by
  have a : T ⊆ Subring.closure (T ∪ P Y s) := fun _ hx => Subring.subset_closure (.inl hx)
  have b : P Y s ≤ Subring.closure (T ∪ P Y s) := fun _ hx => Subring.subset_closure (.inr hx)
  refine a.trans (le_P (Subring.closure_le.2 (Set.union_subset (fun x hx => (hT x hx).1) (stableSubring_le_extendedChartRing h s))) fun k x hx => ?_)
  exact ((Subring.closure_le (t := kp _ (δ Y k))).2 (Set.union_subset (fun y hy => ⟨a hy, (hT y hy).2 _ a b k⟩) fun y hy => ⟨b hy, b (δP h hy k)⟩) hx).2
theorem P_of {s x} (hx : x ∈ Y.X.G s) (k : ∀ k, δ Y k x ∈ P Y s) : x ∈ P Y s :=
  coind h {x} (by rintro _ rfl; exact ⟨hx, fun V _ b l => b (k l)⟩) rfl
theorem chartRing_le_stableSubring (s) : Y.X.B s ≤ P Y s := le_P (chartRing_le_extendedChartRing₂ h s) fun k _ hx => (δB h hx k).symm ▸ zero_mem _
theorem PP {s s'} (k : s ⊆ s') : P Y s ≤ P Y s' := le_P ((stableSubring_le_extendedChartRing h s).trans (GG h k)) fun l _ hx => δP h hx l
theorem dP {s x} (hx : x ∈ P Y s) (t) : Y.X.d t x ∈ P Y s :=
  coind h (Y.X.d t '' P Y s) (by rintro _ ⟨y, hy, rfl⟩; exact ⟨dG h (stableSubring_le_extendedChartRing h s hy) t, fun V a _ l => a ⟨_, δP h hy l, (δd h l t y).symm⟩⟩) ⟨x, hx, rfl⟩

end MumfordTateTateForms.LG.LevelRing.C
