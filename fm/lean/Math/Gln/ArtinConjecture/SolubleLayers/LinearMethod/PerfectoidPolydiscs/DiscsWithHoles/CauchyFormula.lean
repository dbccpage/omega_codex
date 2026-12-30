import Mathlib
open Filter Topology Metric
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.Hole
variable {p : ℕ} [hp : Fact p.Prime] {a b c C z v : ℂ_[p]} {f g q : ℂ_[p] → ℂ_[p]} {M M' : ℝ} {D D' : Set ℂ_[p]} {α ι : Type}

theorem hasSum_le {t : ℕ → ℂ_[p]} (h : HasSum t v) (le : ∀ n, ‖t n‖ ≤ M) : ‖v‖ ≤ M := h.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le le

theorem norm_eq_of (h : ‖a‖ < ‖b‖) (e : c = a + b ∨ c = a - b ∨ c = b - a ∨ c = -a - b := by ring_nf; simp) : ‖c‖ = ‖b‖ := by
  have key (a b : ℂ_[p]) (h : ‖a‖ < ‖b‖) := (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)
  obtain rfl | rfl | rfl | rfl := e
  exacts [key a b h, by simpa [h, sub_eq_add_neg] using key a (-b), by simpa [h, neg_add_eq_sub] using key (-a) b,
    by simpa [h, sub_eq_add_neg] using key (-a) (-b)]

variable (p) in
def root (k : ℕ) : ℂ_[p] := (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p * k + 1)).choose
theorem root_spec (k : ℕ) : IsPrimitiveRoot (root p k) (p * k + 1) := (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p * k + 1)).choose_spec
theorem root_mem (k i : ℕ) : ‖a + c * root p k ^ i - a‖ = ‖c‖ := by simp [((root_spec (p := p) k).isOfFinOrder (by simp)).norm_eq_one]

def avg (a c : ℂ_[p]) (k : ℕ) : (ℂ_[p] → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  ((p * k + 1 : ℕ) : ℂ_[p])⁻¹ • ∑ i ∈ .range (p * k + 1), LinearMap.proj (φ := fun _ => ℂ_[p]) (a + c * root p k ^ i)

theorem avg_apply (k : ℕ) : avg a c k f = ((p * k + 1 : ℕ) : ℂ_[p])⁻¹ * ∑ i ∈ .range (p * k + 1), f (a + c * root p k ^ i) := by simp [avg]

attribute [irreducible] avg

theorem avg_le (h : ∀ z, ‖z - a‖ = ‖c‖ → ‖f z‖ ≤ M) (k : ℕ) : ‖avg a c k f‖ ≤ M := by
  rw [avg_apply, norm_mul, norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 (by simp), inv_one, one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (by simp) fun i _ => h _ (root_mem k i)

theorem avg_hasSum {g : ℕ → ℂ_[p] → ℂ_[p]} (h : ∀ z, ‖z - a‖ = ‖c‖ → HasSum (g · z) (f z)) (k : ℕ) : HasSum (fun n => avg a c k (g n)) (avg a c k f) := by
  simp only [avg_apply]; exact (hasSum_sum fun i _ => h _ (root_mem k i)).mul_left _

def mon (a c : ℂ_[p]) (n : ℤ) (z : ℂ_[p]) : ℂ_[p] := ((z - a) / c) ^ n
theorem norm_mon (c0 : c ≠ 0) (h : ‖z - a‖ = ‖c‖) (n) : ‖mon a c n z‖ = 1 := by simp [mon, h, c0]
theorem sub_ne (c0 : c ≠ 0) (h : ‖z - a‖ = ‖c‖) : z - a ≠ 0 := norm_ne_zero_iff.1 (by simpa [h])

theorem avg_mon (c0 : c ≠ 0) {n : ℤ} {k : ℕ} (h : n.natAbs ≤ k) : avg a c k (mon a c n) = if n = 0 then 1 else 0 := by
  have e (i : ℕ) : (root p k ^ i) ^ n = (root p k ^ n) ^ i := by simpa using zpow_comm (root p k) i n
  simp only [avg_apply, mon, add_sub_cancel_left, mul_div_cancel_left₀ _ c0, e]
  split_ifs with n0
  · simp [n0, -Nat.cast_add]
  rw [geom_sum_eq fun e => n0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((root_spec k).zpow_eq_one_iff_dvd n).1 e)
    (Nat.lt_succ_of_le (h.trans (Nat.le_mul_of_pos_left k hp.out.pos)))), ← e, (root_spec k).1]; simp

abbrev HasMean (a c : ℂ_[p]) (f : ℂ_[p] → ℂ_[p]) (v : ℂ_[p]) : Prop := Tendsto (avg a c · f) atTop (𝓝 v)

theorem HasMean.of_eq (h : HasMean a c f v) (e : ∀ z, ‖z - a‖ = ‖c‖ → f z = g z) : HasMean a c g v :=
  Tendsto.congr (fun k => by simp only [avg_apply, e _ (root_mem k _)]) h

theorem HasMean.le (h : HasMean a c f v) (b : ∀ z, ‖z - a‖ = ‖c‖ → ‖f z‖ ≤ M) : ‖v‖ ≤ M := le_of_tendsto' h.norm (avg_le b)

theorem mean_mon (c0 : c ≠ 0) (n : ℤ) : HasMean a c (mon a c n) (if n = 0 then 1 else 0) := tendsto_atTop_of_eventually_const fun _ => avg_mon c0

def ser (A : ℕ → ℂ_[p]) (z : ℂ_[p]) : ℂ_[p] := ∑' n, z ^ n * A n

theorem hasSum_ser {A : ℕ → ℂ_[p]} (h : ∀ n, ‖A n‖ ≤ M) (lt : ‖z‖ < 1) : HasSum (fun n => z ^ n * A n) (ser A z) :=
  (((summable_geometric_of_lt_one (norm_nonneg z) lt).mul_right M).of_norm_bounded fun n => norm_mul_le_of_le (norm_pow z n).le (h n)).hasSum

theorem mean_ser (c0 : c ≠ 0) {e : ℕ → ℤ} {A : ℕ → ℂ_[p]} (b : ∀ z, ‖z - a‖ = ‖c‖ → ‖f z‖ ≤ M) (h : ∀ n, HasMean a c (mon a c (e n) * f) (A n))
    (lt : ‖v‖ < 1) (d : ℤ) (he : ∀ n, e n = d * n + e 0) : HasMean a c (fun z => (1 - v * mon a c d z)⁻¹ * (mon a c (e 0) z * f z)) (ser A v) := by
  refine (tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one (norm_nonneg v) lt).mul_right M) (fun n => (h n).const_mul (v ^ n))
    (.of_forall fun k n => norm_mul_le_of_le (norm_pow v n).le (avg_le (fun z m => by simp [norm_mon c0 m, b z m]) k))).congr fun k => ?_
  simp only [← smul_eq_mul (v ^ _), ← map_smul]
  refine HasSum.tsum_eq (avg_hasSum (fun z m => ?_) k)
  refine ((hasSum_geometric_of_norm_lt_one (ξ := v * mon a c d z) (by simpa [norm_mon c0 m])).mul_right (mon a c (e 0) z * f z)).congr_fun fun n => ?_
  simp [he n, mon, zpow_add₀ (div_ne_zero (sub_ne c0 m) c0), zpow_mul, mul_pow, mul_assoc]

def ker (a b z : ℂ_[p]) : ℂ_[p] := (z - a) / (z - b)

theorem mean_in {A : ℤ → ℂ_[p]} (bd : ∀ z, ‖z - a‖ = ‖c‖ → ‖f z‖ ≤ M) (h : ∀ n, HasMean a c (mon a c n * f) (A n)) (lt : ‖b - a‖ < ‖c‖) :
    HasMean a c (ker a b * f) (ser (fun n => A (-n)) ((b - a) / c)) := by
  have c0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt lt)
  refine (mean_ser c0 bd (fun n => h (-n)) (by rwa [norm_div, div_lt_one (by simpa)]) (-1) (by simp)).of_eq fun z m => ?_
  simp [mon, ker, div_mul_div_cancel₀ c0, one_sub_div (sub_ne c0 m)]

theorem mean_out (c0 : c ≠ 0) {A : ℤ → ℂ_[p]} (bd : ∀ z, ‖z - a‖ = ‖c‖ → ‖f z‖ ≤ M) (h : ∀ n, HasMean a c (mon a c n * f) (A n)) (lt : ‖c‖ < ‖b - a‖) :
    HasMean a c (ker a b * f) (-(c / (b - a)) * ser (fun n => A (n + 1)) (c / (b - a))) := by
  have b0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt lt)
  refine HasMean.of_eq (((mean_ser c0 bd (fun n => h (n + 1)) (by rwa [norm_div, div_lt_one (by simpa)]) 1 (by simp)).const_mul _).congr
    fun k => ((avg a c k).map_smul _ _).symm) fun z m => ?_
  simp [mon, ker, div_mul_div_cancel₀' c0, one_sub_div b0]
  rw [← neg_sub z b]; field_simp

def windingNumber (a c b : ℂ_[p]) : ℂ_[p] := if ‖b - a‖ < ‖c‖ then 1 else 0

theorem mean_ker (c0 : c ≠ 0) (h : ‖b - a‖ ≠ ‖c‖) : HasMean a c (ker a b) (windingNumber a c b) := by
  have (n : ℤ) : HasMean a c (mon a c n * 1) (if n = 0 then 1 else 0) := by rw [mul_one]; exact mean_mon c0 n
  obtain h | h := h.lt_or_gt
  · simpa [ser, windingNumber, h] using mean_in (M := 1) (by simp) this h
  · simpa [ser, windingNumber, h.not_gt, Nat.cast_add_one_ne_zero] using mean_out (M := 1) c0 (by simp) this h

theorem ker_le (h : ‖b - a‖ ≠ ‖c‖) (z) (m : ‖z - a‖ = ‖c‖) : ‖ker a b z‖ ≤ 1 := by
  rw [ker, norm_div, ← sub_add_sub_cancel z a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [m, norm_sub_rev]; exact h.symm)]
  exact div_le_one_of_le₀ (le_max_left ..) (by positivity)

inductive IsAnalyticElement₂ (D : Set ℂ_[p]) : (ℂ_[p] → ℂ_[p]) → Prop
  | pole {b : ℂ_[p]} : b ∉ closure D → IsAnalyticElement₂ D fun z => (z - b)⁻¹
  | smul {f : ℂ_[p] → ℂ_[p]} (c : ℂ_[p]) : IsAnalyticElement₂ D f → IsAnalyticElement₂ D (c • f)
  | add {f g : ℂ_[p] → ℂ_[p]} : IsAnalyticElement₂ D f → IsAnalyticElement₂ D g → IsAnalyticElement₂ D (f + g)
  | lim' {f : ℂ_[p] → ℂ_[p]} (g : ℝ → ℂ_[p] → ℂ_[p]) : (∀ ε > 0, IsAnalyticElement₂ D (g ε)) → (∀ ε > 0, ∀ z ∈ D, ‖f z - g ε z‖ ≤ ε) → IsAnalyticElement₂ D f

theorem far (h : b ∉ closure D) : ∃ δ > 0, ∀ z ∈ D, δ ≤ ‖z - b‖ := by simpa [Metric.mem_closure_iff, dist_eq_norm'] using h
theorem far_ne (h : b ∉ closure D) (m : z ∈ D) : z - b ≠ 0 := fun e => h (subset_closure (sub_eq_zero.1 e ▸ m))

theorem IsAnalyticElement₂.lim (M : ℝ) (h : ∀ ε > 0, ∃ g, IsAnalyticElement₂ D g ∧ ∀ z ∈ D, ‖f z - g z‖ ≤ M * ε) : IsAnalyticElement₂ D f := by
  choose! g a b using h
  choose! δ d0 le using fun (ε : ℝ) (h : ε > 0) => exists_pos_mul_lt h M
  exact .lim' (g ∘ δ) (fun ε e => a _ (d0 ε e)) fun ε e z m => (b _ (d0 ε e) z m).trans (le ε e).le

theorem IsAnalyticElement₂.of_eq (h : IsAnalyticElement₂ D f) (e : ∀ z ∈ D, f z = g z) : IsAnalyticElement₂ D g := .lim 1 fun ε e0 => ⟨f, h, fun z m => by simp [e z m, e0.le]⟩

theorem IsAnalyticElement₂.bdd (h : IsAnalyticElement₂ D f) : ∃ M, ∀ z ∈ D, ‖f z‖ ≤ M := by
  induction h with
  | pole h => obtain ⟨δ, d0, h⟩ := far h; exact ⟨_, fun z m => (norm_inv _).trans_le (inv_anti₀ d0 (h z m))⟩
  | smul c _ a => exact ⟨_, fun z m => norm_mul_le_of_le le_rfl (a.choose_spec z m)⟩
  | add _ _ a b => exact ⟨_, fun z m => norm_add_le_of_le (a.choose_spec z m) (b.choose_spec z m)⟩
  | lim' g _ b a => exact ⟨_, fun z m => (norm_le_insert' _ _).trans (add_le_add ((a 1 one_pos).choose_spec z m) (b 1 one_pos z m))⟩

theorem IsAnalyticElement₂.mul_of (h : IsAnalyticElement₂ D f) (le : D' ⊆ D) (bd : ∃ M, ∀ z ∈ D', ‖q z‖ ≤ M) (k : ∀ b ∉ closure D, IsAnalyticElement₂ D' (q * fun z => (z - b)⁻¹)) : IsAnalyticElement₂ D' (q * f) := by
  obtain ⟨M, bd⟩ := bd
  induction h with
  | pole h => exact k _ h
  | smul c _ a => simpa using a.smul c
  | add _ _ a b => rw [mul_add]; exact a.add b
  | lim' g _ b a => exact .lim M fun ε e => ⟨_, a ε e, fun z m => by simpa only [mul_sub, Pi.mul_apply] using norm_mul_le_of_le (bd z m) (b ε e z (le m))⟩

theorem IsAnalyticElement₂.mono (h : IsAnalyticElement₂ D f) (le : D' ⊆ D) : IsAnalyticElement₂ D' f :=
  one_mul f ▸ h.mul_of le ⟨1, by simp⟩ fun b m => by rw [one_mul]; exact .pole fun k => m (closure_mono le k)

theorem IsAnalyticElement₂.mul (h : IsAnalyticElement₂ D f) (k : IsAnalyticElement₂ D g) : IsAnalyticElement₂ D (f * g) := k.mul_of le_rfl h.bdd fun a ha => by
  rw [mul_comm]
  obtain ⟨M, bd⟩ := (IsAnalyticElement₂.pole ha).bdd
  refine h.mul_of le_rfl ⟨M, bd⟩ fun b hb => ?_
  obtain ⟨δ, d0, le⟩ := far hb
  refine .lim (M / (δ * δ)) fun ε e0 => ?_
  obtain ⟨c, (ne : c ≠ a), (hc : c ∉ closure D), lt⟩ := (dense_compl_singleton a).inter_nhds_nonempty
    (inter_mem (isClosed_closure.compl_mem_nhds hb) (ball_mem_nhds b (lt_min d0 e0)))
  rw [mem_ball_iff_norm, lt_min_iff] at lt
  refine ⟨_, ((IsAnalyticElement₂.pole hc).add ((IsAnalyticElement₂.pole ha).smul (-1))).smul (c - a)⁻¹, fun z m => ?_⟩
  have := far_ne ha m; have := far_ne hb m; have := far_ne hc m; have := sub_ne_zero.2 ne
  rw [div_mul_eq_mul_div, mul_div_assoc, norm_sub_rev]
  refine (congrArg _ ?_).trans_le (norm_mul_le_of_le (a₂ := (c - b) / ((z - b) * (z - c))) (bd z m) ?_)
  · simp; field_simp; ring
  rw [norm_div, norm_mul, norm_eq_of (c := z - c) (lt.1.trans_le (le z m))]
  gcongr; exacts [lt.2.le, le z m, le z m]

section
variable (hD : Bornology.IsBounded D)
include hD

theorem IsAnalyticElement₂.const (c : ℂ_[p]) : IsAnalyticElement₂ D fun _ => c := by
  obtain ⟨M, M0, h⟩ := hD.closure.exists_pos_norm_le
  refine .lim (‖c‖ * M) fun ε e0 => ?_
  obtain ⟨b, lt⟩ := NormedField.exists_lt_norm ℂ_[p] (max M ε⁻¹)
  rw [max_lt_iff] at lt
  have hb := mt (h b) lt.1.not_ge
  refine ⟨_, (IsAnalyticElement₂.pole hb).smul (-b * c), fun z m => ?_⟩
  have := far_ne hb m
  specialize h z (subset_closure m)
  refine (congrArg _ (by simp; field_simp; ring)).trans_le (norm_mul_le_of_le (a₂ := (z - b)⁻¹) (norm_mul_le_of_le le_rfl h) ?_)
  rw [norm_inv, norm_eq_of (c := z - b) (h.trans_lt lt.1)]; exact inv_le_of_inv_le₀ e0 lt.2.le

theorem IsAnalyticElement₂.poly (P : Polynomial ℂ_[p]) : IsAnalyticElement₂ D P.eval := by
  induction P using Polynomial.induction_on with
  | C a => simpa using IsAnalyticElement₂.const hD a
  | add _ _ a b => exact (a.add b).of_eq (by simp)
  | monomial n a h =>
    refine (h.mul_of (q := id) le_rfl hD.exists_norm_le fun b hb => ((IsAnalyticElement₂.const hD 1).add ((IsAnalyticElement₂.pole hb).smul b)).of_eq fun z m => ?_).of_eq
      fun z _ => by simp; ring
    have := far_ne hb m; simp; field_simp; ring

theorem IsAnalyticElement₂.frac (cl : IsClosed D) (P Q : Polynomial ℂ_[p]) (h : ∀ z ∈ D, Q.eval z ≠ 0) : IsAnalyticElement₂ D fun z => P.eval z / Q.eval z :=
  ((IsAnalyticElement₂.poly hD P).mul ((Multiset.prod_induction (IsAnalyticElement₂ D) (Q.roots.map fun b z => (z - b)⁻¹) (fun _ _ => .mul) (.const hD 1)
    (Multiset.forall_mem_map_iff.2 fun b m => .pole fun k => h b (cl.closure_subset k) (Polynomial.isRoot_of_mem_roots m))).smul Q.leadingCoeff⁻¹)).of_eq
    fun z _ => by rw [(IsAlgClosed.splits Q).eval_eq_prod_roots]; simp [Pi.multiset_prod_apply]; ring
end

theorem IsAnalyticElement₂.mon (c0 : c ≠ 0) (n : ℤ) : IsAnalyticElement₂ (sphere a ‖c‖) (mon a c n) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact (IsAnalyticElement₂.poly isBounded_sphere (((.X - .C a) * .C c⁻¹) ^ n)).of_eq (by simp [Hole.mon, div_eq_mul_inv])
  · exact (IsAnalyticElement₂.frac isBounded_sphere isClosed_sphere 1 (((.X - .C a) * .C c⁻¹) ^ n) fun z m => by
      simp [c0, sub_ne c0 (mem_sphere_iff_norm.1 m)]).of_eq (by simp [Hole.mon, div_eq_mul_inv])

variable (D α) in
def contractiveFunctionalFamilies : AddSubgroup (α → (ℂ_[p] → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) where
  carrier := {T | ∀ (f : ℂ_[p] → ℂ_[p]) M, 0 ≤ M → (∀ z ∈ D, ‖f z‖ ≤ M) → ∀ k, ‖T k f‖ ≤ M}
  zero_mem' := by simp +contextual
  neg_mem' := by simp
  add_mem' a b f M M0 h k := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a f M M0 h k) (b f M M0 h k))

theorem avg_mem (k : α → ℕ) : (fun i => avg a c (k i)) ∈ contractiveFunctionalFamilies (sphere a ‖c‖) α := fun _ _ _ h _ => avg_le (by simpa using h) _

theorem tendsto_of_near {T} {l : Filter α} (hT : T ∈ contractiveFunctionalFamilies D α)
    (h : ∀ ε > 0, ∃ g : ℂ_[p] → ℂ_[p], Tendsto (T · g) l (𝓝 0) ∧ ∀ z ∈ D, ‖f z - g z‖ ≤ ε) : Tendsto (T · f) l (𝓝 0) := by
  simp only [nhds_basis_closedBall.tendsto_right_iff, mem_closedBall_zero_iff] at h ⊢
  intro ε e0
  obtain ⟨g, t, le⟩ := h ε e0
  exact (t ε e0).mono fun k h => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (hT (f - g) ε e0.le le k))

theorem IsAnalyticElement₂.vanish (h : IsAnalyticElement₂ D f) {T} {l : Filter α} (hT : T ∈ contractiveFunctionalFamilies D α) (k : ∀ b ∉ D, Tendsto (T · fun z => (z - b)⁻¹) l (𝓝 0)) :
    Tendsto (T · f) l (𝓝 0) := by
  induction h with
  | pole h => exact k _ (notMem_of_notMem_closure h)
  | smul c _ a => simpa using a.const_mul c
  | add _ _ a b => simpa using a.add b
  | lim' g _ b a => exact tendsto_of_near hT fun ε e => ⟨_, a ε e, b ε e⟩

def weightedAverage (a c : ℂ_[p]) (q : ℂ_[p] → ℂ_[p]) (h : ℂ_[p]) (k : ℕ) : (ℂ_[p] → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  avg a c k ∘ₗ .mulLeft _ q ∘ₗ .funLeft _ _ (· + h)
@[simp] theorem weightedAverage_apply (k) : weightedAverage a c q v k f = avg a c k (q * fun z => f (z + v)) := rfl

theorem weightedAverage_mem (le : ∀ z, ‖z - a‖ = ‖c‖ → z + v ∈ D) (h : ∀ z, ‖z - a‖ = ‖c‖ → ‖q z‖ ≤ 1) : weightedAverage a c q v ∈ contractiveFunctionalFamilies D ℕ :=
  fun f M _ b => avg_le (f := q * fun z => f (z + v)) fun z m => (norm_mul_le_of_le (h z m) (b _ (le z m))).trans_eq (one_mul M)

theorem mean_pole (c0 : c ≠ 0) (h : ‖b - a‖ ≠ ‖c‖) : HasMean a c (mon a c 1 * fun z => (z - b)⁻¹) (c⁻¹ * windingNumber a c b) :=
  .of_eq (((mean_ker c0 h).const_mul c⁻¹).congr fun k => ((avg a c k).map_smul _ _).symm) fun z _ => by simp [mon, ker]; ring

theorem IsAnalyticElement₂.shift (h : IsAnalyticElement₂ (sphere a ‖c‖) f) (lt : ‖v‖ < ‖c‖) :
    Tendsto (fun k : ℕ × ℕ => weightedAverage a c (Hole.mon a c 1) v k.1 f - weightedAverage a c (Hole.mon a c 1) 0 k.2 f) (atTop ×ˢ atTop) (𝓝 0) := by
  have c0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt lt)
  have mem {v} (lt : ‖v‖ < ‖c‖) (k : ℕ × ℕ → ℕ) : weightedAverage a c (Hole.mon a c 1) v ∘ k ∈ contractiveFunctionalFamilies (sphere a ‖c‖) _ := fun f M M0 b i =>
    weightedAverage_mem (fun z m => mem_sphere_iff_norm.2 ((norm_eq_of (lt.trans_eq m.symm)).trans m)) (fun z m => (norm_mon c0 m 1).le) f M M0 b _
  refine h.vanish (sub_mem (mem lt Prod.fst) (mem (v := 0) (by simpa) Prod.snd)) fun b hb => ?_
  rw [mem_sphere_iff_norm] at hb
  have : ‖b - v - a‖ ≠ ‖c‖ ∧ windingNumber a c (b - v) = windingNumber a c b := by
    obtain l | l := lt_or_gt_of_ne hb
    · have := (IsUltrametricDist.norm_add_le_max _ (-v)).trans_lt (max_lt l (by simpa))
      rw [← sub_eq_add_neg, sub_right_comm] at this; simp [windingNumber, l, this, this.ne]
    · simp [windingNumber, norm_eq_of (c := b - v - a) (lt.trans l), hb]
  simpa [this.2, sub_sub_eq_add_sub] using ((mean_pole c0 this.1).comp tendsto_fst).sub ((mean_pole c0 hb).comp tendsto_snd)

def shnirelmanCoeff (a c : ℂ_[p]) (f : ℂ_[p] → ℂ_[p]) (n : ℤ) : ℂ_[p] := limUnder atTop (avg a c · (mon a c n * f))

theorem IsAnalyticElement₂.mean (h : IsAnalyticElement₂ (sphere a ‖c‖) f) (c0 : c ≠ 0) (n : ℤ) : HasMean a c (Hole.mon a c n * f) (shnirelmanCoeff a c f n) := by
  refine tendsto_nhds_limUnder ((cauchySeq_tendsto_of_complete (u := (avg a c · (Hole.mon a c 1 * (Hole.mon a c (n - 1) * f)))) ?_).imp
    fun v h => HasMean.of_eq h fun z m => by simp [Hole.mon, ← mul_assoc, ← zpow_one_add₀ (div_ne_zero (sub_ne c0 m) c0)])
  simpa only [cauchySeq_iff_tendsto_dist_atTop_0, dist_eq_norm, weightedAverage_apply, add_zero, norm_zero, prod_atTop_atTop_eq] using
    (((IsAnalyticElement₂.mon c0 (n - 1)).mul h).shift (v := 0) (by simpa)).norm

theorem IsAnalyticElement₂.norm_shnirelmanCoeff_le (h : IsAnalyticElement₂ (sphere a ‖c‖) f) (c0 : c ≠ 0) (b : ∀ z ∈ sphere a ‖c‖, ‖f z‖ ≤ M) (n : ℤ) : ‖shnirelmanCoeff a c f n‖ ≤ M :=
  (h.mean c0 n).le fun z m => by simp [norm_mon c0 m, b z, m]

variable {s : Finset ι} {e : ι → ℂ_[p]}

def discWithHoles₂ (a : ℂ_[p]) (R : ℝ) (s : Finset ι) (e : ι → ℂ_[p]) (r : ℝ) : Set ℂ_[p] := {z | ‖z - a‖ ≤ R ∧ ∀ j ∈ s, r ≤ ‖z - e j‖}

def Sep (a : ℂ_[p]) (R : ℝ) (s : Finset ι) (e : ι → ℂ_[p]) (r : ℝ) : Prop :=
  ∀ j ∈ s, r < R ∧ ‖e j - a‖ < R ∧ ∀ i ∈ s, i ≠ j → r < ‖e j - e i‖

theorem Sep.outer {R r : ℝ} (h : Sep a R s e r) (m : R ≤ ‖z - a‖) (j) (hj : j ∈ s) : r ≤ ‖z - e j‖ :=
  ((h j hj).1.le.trans m).trans (norm_eq_of ((h j hj).2.1.trans_le m)).ge

theorem Sep.inner {R r : ℝ} (h : Sep a R s e r) {j} (hj : j ∈ s) (m : ‖z - e j‖ ≤ r) : ‖z - a‖ < R ∧ ∀ i ∈ s, i ≠ j → r < ‖z - e i‖ :=
  ⟨by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (m.trans_lt (h j hj).1) (h j hj).2.1),
    fun i hi ne => ((h j hj).2.2 i hi ne).trans_le (norm_eq_of (m.trans_lt ((h j hj).2.2 i hi ne))).ge⟩

theorem IsAnalyticElement₂.expand (h : IsAnalyticElement₂ (discWithHoles₂ a ‖C‖ s e ‖c‖) f) (sp : Sep a ‖C‖ s e ‖c‖) (c0 : c ≠ 0) (z1 : ‖z - a‖ < ‖C‖) (z2 : ∀ j ∈ s, ‖c‖ < ‖z - e j‖) :
    f z = ser (fun n => shnirelmanCoeff a C f (-n)) ((z - a) / C) + ∑ j ∈ s, c / (z - e j) * ser (fun n => shnirelmanCoeff (e j) c f (n + 1)) (c / (z - e j)) := by
  have C0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt z1)
  have out (z) (m : ‖z - a‖ = ‖C‖) : z ∈ discWithHoles₂ a ‖C‖ s e ‖c‖ := ⟨m.le, sp.outer m.ge⟩
  have inn (j) (hj : j ∈ s) (z) (m : ‖z - e j‖ = ‖c‖) : z ∈ discWithHoles₂ a ‖C‖ s e ‖c‖ :=
    ⟨(sp.inner hj m.le).1.le, fun i hi => (em (i = j)).elim (fun e => e ▸ m.ge) fun ne => ((sp.inner hj m.le).2 i hi ne).le⟩
  have hz : z ∈ discWithHoles₂ a ‖C‖ s e ‖c‖ := ⟨z1.le, fun j m => (z2 j m).le⟩
  obtain ⟨M, bd⟩ := h.bdd
  have t := ((mean_in (fun z m => bd z (out z m)) ((h.mono fun z m => out z (by simpa using m)).mean C0) z1).sub (tendsto_finsetSum s fun j hj =>
    mean_out c0 (fun z m => bd z (inn j hj z m)) ((h.mono fun z m => inn j hj z (by simpa using m)).mean c0) (z2 j hj))).const_sub (f z)
  simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] at t
  refine sub_eq_zero.1 (tendsto_nhds_unique t ((h.vanish
    (T := (fun _ => LinearMap.proj z) - (weightedAverage a C (ker a z) 0 - ∑ j ∈ s, weightedAverage (e j) c (ker (e j) z) 0))
    (sub_mem (fun f M _ b _ => b z hz) (sub_mem (weightedAverage_mem (by simpa) (ker_le z1.ne))
      (sum_mem fun j hj => weightedAverage_mem (by simpa using inn j hj) (ker_le (z2 j hj).ne')))) fun b hb => ?_).congr (by simp)))
  have two {a c : ℂ_[p]} (c0 : c ≠ 0) (h1 : ‖z - a‖ ≠ ‖c‖) (h2 : ‖b - a‖ ≠ ‖c‖) :
      HasMean a c (ker a z * fun w => (w - b)⁻¹) ((z - b)⁻¹ * (windingNumber a c z - windingNumber a c b)) := by
    refine .of_eq (f := (z - b)⁻¹ • (ker a z - ker a b)) ((((mean_ker c0 h1).sub (mean_ker c0 h2)).const_mul _).congr (by simp)) fun w m => ?_
    have : z - b ≠ 0 := sub_ne_zero.2 fun e => hb (e ▸ hz)
    have : w - z ≠ 0 := sub_ne_zero.2 fun e => h1 (e ▸ m)
    have : w - b ≠ 0 := sub_ne_zero.2 fun e => h2 (e ▸ m)
    simp [ker]; field_simp; ring
  have w1 : ∑ j ∈ s, windingNumber (e j) c z = 0 := Finset.sum_eq_zero fun j m => if_neg (z2 j m).not_gt
  have w2 : ∑ j ∈ s, windingNumber (e j) c b = windingNumber a C b := by
    by_cases! k : ∀ j ∈ s, ‖c‖ ≤ ‖b - e j‖
    · exact (Finset.sum_eq_zero fun j m => if_neg (k j m).not_gt).trans (if_neg fun l => hb ⟨le_of_lt l, k⟩).symm
    obtain ⟨j, hj, l⟩ := k
    exact (Finset.sum_eq_single_of_mem j hj fun i hi ne => if_neg ((sp.inner hj l.le).2 i hi ne).not_gt).trans
      ((if_pos l).trans (if_pos (sp.inner hj l.le).1).symm)
  simpa [← Finset.mul_sum, w1, w2, show windingNumber a C z = 1 from if_pos z1, mul_sub] using
    ((two C0 z1.ne (mt (out b) hb)).sub (tendsto_finsetSum s fun j hj => two c0 (z2 j hj).ne' (mt (inn j hj b) hb))).const_sub (z - b)⁻¹

theorem IsAnalyticElement₂.uniform {θ : ℝ} (h : IsAnalyticElement₂ {z | ‖z - a‖ ≤ ‖C‖ ∧ ‖b‖ ≤ ‖z - a‖} f) (bd : ∀ z, ‖z - a‖ ≤ ‖C‖ → ‖b‖ ≤ ‖z - a‖ → ‖f z‖ ≤ M) (b0 : b ≠ 0)
    (l1 : ‖b‖ < ‖c‖) (l2 : ‖c‖ < ‖C‖) (t1 : ‖b / c‖ ≤ θ) (t2 : ‖c / C‖ ≤ θ) (t3 : θ < 1) (m : ℤ) (k : ℕ) :
    ‖shnirelmanCoeff a c f m - avg a c (k + m.natAbs) (Hole.mon a c m * f)‖ ≤ θ ^ k * M := by
  have c0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt l1)
  have t0 := (norm_nonneg _).trans t1
  have el {c : ℂ_[p]} (l1 : ‖b‖ ≤ ‖c‖) (l2 : ‖c‖ ≤ ‖C‖) : IsAnalyticElement₂ (sphere a ‖c‖) f := h.mono fun z m => by simp [mem_sphere_iff_norm.1 m, l1, l2]
  have le {c : ℂ_[p]} (l1 : ‖b‖ ≤ ‖c‖) (l2 : ‖c‖ ≤ ‖C‖) := (el l1 l2).norm_shnirelmanCoeff_le (norm_pos_iff.1 ((norm_pos_iff.2 b0).trans_le l1))
    fun z m => bd z ((mem_sphere_iff_norm.1 m).trans_le l2) (l1.trans (mem_sphere_iff_norm.1 m).ge)
  have A (n : ℕ) := le (l1.trans l2).le le_rfl (-n)
  have B (n : ℕ) := le le_rfl (l1.trans l2).le (n + 1)
  have M0 := (norm_nonneg _).trans (A 0)
  have key := avg_hasSum (a := a) (c := c) (f := Hole.mon a c m * f) (g := fun n => ((c / C) ^ n * shnirelmanCoeff a C f (-n)) • Hole.mon a c (m + n) +
      ((b / c) ^ (n + 1) * shnirelmanCoeff a b f (n + 1)) • Hole.mon a c (m - (n + 1 : ℕ))) fun z hz => by
    rw [Pi.mul_apply, (h.mono (by simp [discWithHoles₂])).expand (s := {()}) (e := fun _ => a) (c := b)
      (by simp [Sep, l1.trans l2, (norm_nonneg _).trans_lt l2]) b0 (hz.trans_lt l2) (by simpa [hz]), Finset.sum_singleton]
    refine (((hasSum_ser A (by simpa [hz] using t2.trans_lt t3)).add ((hasSum_ser B (by simpa [hz] using t1.trans_lt t3)).mul_left _)).mul_left _).congr_fun fun n => ?_
    have := sub_ne c0 hz
    simp only [Hole.mon, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add₀ (div_ne_zero this c0), zpow_sub₀ (div_ne_zero this c0),
      zpow_natCast, div_pow, pow_succ]; field_simp
  refine le_of_tendsto (((el l1.le l2.le).mean c0 m).sub_const _).norm ((eventually_ge_atTop (k + m.natAbs)).mono fun l hl =>
    hasSum_le ((key l).sub (key _)) fun n => ?_)
  obtain lt | ge := lt_or_ge n k
  · simp (disch := omega) only [map_add, map_smul, avg_mon c0, sub_self, norm_zero]; positivity
  refine sub_mem (avg_mem fun _ => l) (avg_mem fun _ => k + m.natAbs) _ _ (by positivity) (fun z hz => ?_) ()
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  simp only [Pi.smul_apply, norm_smul, norm_mon c0 (mem_sphere_iff_norm.1 hz), mul_one, norm_mul, norm_pow]
  grw [A, B, t1, t2, pow_le_pow_of_le_one t0 t3.le ge, pow_le_pow_of_le_one t0 t3.le (Nat.le_add_right_of_le ge), max_self]

theorem IsAnalyticElement₂.taylor (h : IsAnalyticElement₂ (closedBall a ‖c‖) f) (c0 : c ≠ 0) (bd : ∀ z ∈ closedBall a ‖c‖, ‖f z‖ ≤ M) :
    ∃ d, HasDerivAt f d a ∧ ∀ t ≠ 0, ‖t‖ < ‖c‖ → ‖t⁻¹ • (f (a + t) - f a) - d‖ ≤ M / ‖c‖ ^ 2 * ‖t‖ := by
  have B (n : ℕ) := (h.mono sphere_subset_closedBall).norm_shnirelmanCoeff_le c0 (fun z m => bd z (sphere_subset_closedBall m)) (-n)
  have ex (t : ℂ_[p]) (lt : ‖t‖ < ‖c‖) : ‖f (a + t) - (shnirelmanCoeff a c f 0 + t / c * shnirelmanCoeff a c f (-1))‖ ≤ ‖t / c‖ ^ 2 * M := by
    have l : ‖t / c‖ < 1 := by rwa [norm_div, div_lt_one (by simpa)]
    rw [(h.mono fun _ m => mem_closedBall_iff_norm.2 m.1).expand (a := a) (C := c) (s := ∅) (e := fun _ : Unit => a) (by simp [Sep]) c0 (by simpa) (by simp)]
    simpa [Finset.sum_range_succ] using hasSum_le ((hasSum_nat_add_iff' 2).2 (hasSum_ser B l)) fun n =>
      norm_mul_le_of_le ((norm_pow _ _).trans_le (pow_le_pow_of_le_one (norm_nonneg _) l.le (Nat.le_add_left 2 n))) (B _)
  have e : f a = shnirelmanCoeff a c f 0 := by simpa [c0, sub_eq_zero] using ex 0
  have key (t : ℂ_[p]) (t0 : t ≠ 0) (lt : ‖t‖ < ‖c‖) : ‖t⁻¹ • (f (a + t) - f a) - shnirelmanCoeff a c f (-1) / c‖ ≤ M / ‖c‖ ^ 2 * ‖t‖ :=
    ((congrArg _ (by rw [e, smul_eq_mul]; field_simp; ring)).trans_le (norm_mul_le_of_le (norm_inv t).le (ex t lt))).trans_eq (by rw [norm_div]; field_simp)
  refine ⟨_, hasDerivAt_iff_tendsto_slope_zero.2 (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun t => M / ‖c‖ ^ 2 * ‖t‖) ?_
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))))), key⟩
  exact eventually_nhdsWithin_iff.2 ((tendsto_norm_zero.eventually (gt_mem_nhds (norm_pos_iff.2 c0))).mono fun t l t0 => key t t0 l)

theorem IsAnalyticElement₂.residue (h : IsAnalyticElement₂ (sphere a ‖c‖) f) (c0 : c ≠ 0) (d : ∀ z, ‖z - a‖ = ‖c‖ → HasDerivAt f (g z) z) : HasMean a c (Hole.mon a c 1 * g) 0 := by
  obtain ⟨M, bd⟩ := h.bdd
  obtain ⟨b, b0, lt⟩ := NormedField.exists_norm_lt ℂ_[p] (norm_pos_iff.2 c0)
  refine tendsto_of_near (avg_mem id) fun ε e0 => ?_
  obtain ⟨t, (t0 : t ≠ 0), t1, t2⟩ := (dense_compl_singleton (0 : ℂ_[p])).inter_nhds_nonempty ((tendsto_norm_zero.eventually (gt_mem_nhds b0)).and
    ((tendsto_norm_zero.const_mul (M / ‖b‖ ^ 2)).eventually (ge_mem_nhds (a := ε) (by simpa))))
  refine ⟨t⁻¹ • ((Hole.mon a c 1 * fun z => f (z + t)) - Hole.mon a c 1 * f),
    by simpa using ((h.shift (t1.trans lt)).comp (tendsto_id.prodMk tendsto_id)).const_mul t⁻¹, fun z m => ?_⟩
  rw [mem_sphere_iff_norm] at m
  have le : closedBall z ‖b‖ ⊆ sphere a ‖c‖ := fun w k =>
    mem_sphere_iff_norm.2 ((norm_eq_of ((mem_closedBall_iff_norm.1 k).trans_lt (lt.trans_eq m.symm))).trans m)
  obtain ⟨v, dv, k⟩ := (h.mono le).taylor (norm_pos_iff.1 b0) fun w k => bd w (le k)
  exact ((congrArg _ (by simp [dv.unique (d z m)]; ring)).trans_le (norm_mul_le_of_le ((norm_neg _).trans (norm_mon c0 m 1)).le
    ((k t t0 t1).trans t2))).trans_eq (one_mul ε)

end ArtinSoluble.L.BerkovichSpaces.Hole
