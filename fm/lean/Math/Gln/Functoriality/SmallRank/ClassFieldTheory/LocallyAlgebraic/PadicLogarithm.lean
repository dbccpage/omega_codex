import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.FundamentalLemma
section
open Filter Topology
noncomputable section
namespace ClassFieldsTheory.LA
section
variable {F : Type} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
def kg (Φ : F → F) (a z : F) : F := limUnder atTop fun n => Φ^[n] z / a ^ n
structure IsAttractingFixedPoint (Φ : F → F) (a : F) : Prop where
  ne : a ≠ 0
  lt : ‖a‖ < 1
  est : ∀ z, ‖z‖ < 1 → ‖Φ z - a * z‖ ≤ ‖z‖ ^ 2
variable {Φ : F → F} {a z : F}
omit [CompleteSpace F] in
lemma norm_of_sub {x y : F} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
omit [CompleteSpace F] in
lemma IsAttractingFixedPoint.one (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) : ‖Φ z‖ = ‖a‖ * ‖z‖ := by
  have e := h.est z (hz.trans h.lt)
  rcases eq_or_ne z 0 with rfl | z0
  · simpa using e
  rw [← norm_mul]
  refine norm_of_sub (e.trans_lt ?_)
  rw [norm_mul, sq]; exact mul_lt_mul_of_pos_right hz (norm_pos_iff.2 z0)
omit [CompleteSpace F] in
lemma IsAttractingFixedPoint.it (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) (n : ℕ) : ‖Φ^[n] z‖ = ‖a‖ ^ n * ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h.one, ih, pow_succ]; · ring
    rw [ih]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.lt.le)).trans_lt hz
omit [CompleteSpace F] in
lemma IsAttractingFixedPoint.norm_iterate_le_pow_of_isAttractingFixedPoint (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) (n : ℕ) : ‖Φ^[n] z‖ ≤ ‖a‖ ^ n := by
  rw [h.it hz]; exact mul_le_of_le_one_right (by positivity) (hz.trans h.lt).le
omit [CompleteSpace F] in
lemma IsAttractingFixedPoint.step (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) (n : ℕ) :
    ‖Φ^[n + 1] z / a ^ (n + 1) - Φ^[n] z / a ^ n‖ ≤ ‖z‖ ^ 2 / ‖a‖ * ‖a‖ ^ n := by
  have a0 := norm_pos_iff.2 h.ne
  have := h.ne
  rw [show Φ^[n + 1] z / a ^ (n + 1) - Φ^[n] z / a ^ n = (Φ (Φ^[n] z) - a * Φ^[n] z) / a ^ (n + 1) by
    rw [Function.iterate_succ_apply']; field_simp; ring, norm_div, norm_pow, div_le_iff₀ (by positivity)]
  refine (h.est _ ?_).trans (le_of_eq ?_)
  · rw [h.it hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.lt.le)).trans_lt (hz.trans h.lt)
  · rw [h.it hz]; field_simp; ring
lemma IsAttractingFixedPoint.tend (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) : Tendsto (fun n => Φ^[n] z / a ^ n) atTop (𝓝 (kg Φ a z)) :=
  (cauchySeq_of_le_geometric ‖a‖ _ h.lt fun n => by
    rw [dist_comm, dist_eq_norm]; exact h.step hz n).tendsto_limUnder
lemma IsAttractingFixedPoint.sub (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) : ‖kg Φ a z - z‖ ≤ ‖z‖ ^ 2 / ‖a‖ := by
  refine le_of_tendsto' ((h.tend hz).sub_const z).norm fun n => ?_
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [← sub_add_sub_cancel _ (Φ^[n] z / a ^ n)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h.step hz n).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) h.lt.le))) ih)
lemma IsAttractingFixedPoint.norm (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) : ‖kg Φ a z‖ = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | z0
  · simpa using h.sub hz
  refine norm_of_sub ((h.sub hz).trans_lt ?_)
  rw [div_lt_iff₀ (norm_pos_iff.2 h.ne), sq]; exact mul_lt_mul_of_pos_left hz (norm_pos_iff.2 z0)
lemma IsAttractingFixedPoint.map (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) (g : F →+* F) (hg : ∀ x, ‖g x‖ = ‖x‖) (ha : g a = a)
    (e : ∀ x, g (Φ x) = Φ (g x)) : g (kg Φ a z) = kg Φ a (g z) := by
  refine tendsto_nhds_unique (((AddMonoidHomClass.isometry_of_norm g hg).continuous.tendsto _).comp (h.tend hz))
    ((h.tend ((hg z).trans_lt hz)).congr fun n => ?_)
  simp only [Function.comp, map_div₀, map_pow, ha, (Function.Semiconj.iterate_right e n) z]
lemma IsAttractingFixedPoint.lin (h : IsAttractingFixedPoint Φ a) (hz : ‖z‖ < ‖a‖) {w z' b : F} (hw : ‖w‖ < ‖a‖) (hz' : ‖z'‖ < ‖a‖)
    (e : ∀ n, ‖Φ^[n] w - (b * Φ^[n] z + Φ^[n] z')‖ ≤ (‖a‖ ^ n) ^ 2) : kg Φ a w = b * kg Φ a z + kg Φ a z' := by
  have a0 := norm_pos_iff.2 h.ne
  refine sub_eq_zero.1 (tendsto_nhds_unique ((h.tend hw).sub (((h.tend hz).const_mul b).add (h.tend hz')))
    (squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one a0.le h.lt)))
  rw [← mul_div_assoc, ← add_div, ← sub_div, norm_div, norm_pow, div_le_iff₀ (by positivity), ← sq]
  exact e n
omit [CompleteSpace F] in
lemma binom (hz : ‖z‖ < 1) (k : ℕ) : ‖(1 + z) ^ k - 1 - k * z‖ ≤ ‖z‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (1 + z) ^ (k + 1) - 1 - (k + 1 : ℕ) * z = ((1 + z) ^ k - 1 - k * z) * (1 + z) + k * z ^ 2 by
      push_cast; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _)
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hz.le))).trans ih
    · rw [norm_pow]; exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one F k)
end
variable {p : ℕ} [Fact p.Prime] {u v : ℂ_[p]}
lemma isAttractingFixedPoint_one_add_pow_sub_one : IsAttractingFixedPoint (fun z : ℂ_[p] => (1 + z) ^ p - 1) p := ⟨PadicHodge.p_ne_zero, PadicHodge.norm_p_lt, fun _ h => binom h p⟩
def Nr (u : ℂ_[p]) : Prop := ‖u - 1‖ < ‖(p : ℂ_[p])‖
def lg (u : ℂ_[p]) : ℂ_[p] := kg (fun z => (1 + z) ^ p - 1) p (u - 1)
lemma p_pos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 PadicHodge.p_ne_zero
lemma Nr.norm (h : Nr u) : ‖u‖ = 1 := by
  simpa using norm_of_sub (x := u) (y := 1) (by simpa using h.trans PadicHodge.norm_p_lt)
lemma Nr.ne (h : Nr u) : u ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm]; simp)
lemma nr_one : Nr (1 : ℂ_[p]) := by simpa [Nr] using p_pos
lemma Nr.mul (h : Nr u) (h' : Nr v) : Nr (u * v) := by
  rw [Nr, show u * v - 1 = (u - 1) * v + (v - 1) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, h'.norm, mul_one]) h')
lemma Nr.div_sub (h : Nr v) : ‖u / v - 1‖ = ‖u - v‖ := by
  rw [div_sub_one h.ne, norm_div, h.norm, div_one]
lemma Nr.inv (h : Nr u) : Nr u⁻¹ := by rw [Nr, ← one_div, h.div_sub, norm_sub_rev]; exact h
lemma Nr.σ (h : Nr u) (g) : Nr (PadicHodge.σC g u) := by
  rw [Nr, ← map_one (PadicHodge.σC g), ← map_sub, PadicHodge.norm_σC]; exact h
lemma norm_padicLog₃ (h : Nr u) : ‖lg u‖ = ‖u - 1‖ := isAttractingFixedPoint_one_add_pow_sub_one.norm h
lemma padicLog_one₄ : lg (1 : ℂ_[p]) = 0 := by simpa using norm_padicLog₃ (nr_one (p := p))
lemma padicLog_mul₃ (h : Nr u) (h' : Nr v) : lg (u * v) = lg u + lg v := by
  have e : ∀ (u : ℂ_[p]) n, (fun z => (1 + z) ^ p - 1)^[n] (u - 1) = u ^ p ^ n - 1 := fun u n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]; simp
  refine (isAttractingFixedPoint_one_add_pow_sub_one.lin h (b := 1) (h.mul h') h' fun n => ?_).trans (by rw [one_mul]; rfl)
  have a := isAttractingFixedPoint_one_add_pow_sub_one.norm_iterate_le_pow_of_isAttractingFixedPoint h n
  have b := isAttractingFixedPoint_one_add_pow_sub_one.norm_iterate_le_pow_of_isAttractingFixedPoint h' n
  rw [e] at a b
  rw [e, e, e, show (u * v) ^ p ^ n - 1 - (1 * (u ^ p ^ n - 1) + (v ^ p ^ n - 1)) =
    (u ^ p ^ n - 1) * (v ^ p ^ n - 1) by ring, norm_mul, sq]
  exact mul_le_mul a b (norm_nonneg _) (by positivity)
lemma padicLog_inv (h : Nr u) : lg u⁻¹ = -lg u := by
  rw [eq_neg_iff_add_eq_zero, ← padicLog_mul₃ h.inv h, inv_mul_cancel₀ h.ne, padicLog_one₄]
lemma norm_padicLog_sub_padicLog₂ (h : Nr u) (h' : Nr v) : ‖lg u - lg v‖ = ‖u - v‖ := by
  rw [sub_eq_add_neg, ← padicLog_inv h', ← padicLog_mul₃ h h'.inv, norm_padicLog₃ (h.mul h'.inv), ← div_eq_mul_inv, h'.div_sub]
lemma eq_of_padicLog_eq₂ (h : Nr u) (h' : Nr v) (e : lg u = lg v) : u = v := by
  have := norm_padicLog_sub_padicLog₂ h h'
  rwa [e, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
lemma sigmaC_lg_eq_lg_sigmaC (h : Nr u) (g) : PadicHodge.σC g (lg u) = lg (PadicHodge.σC g u) :=
  (isAttractingFixedPoint_one_add_pow_sub_one.map h _ (PadicHodge.norm_σC g) (map_natCast _ _) fun x => by simp).trans (by simp [lg])
lemma padicLog_zpow₃ (h : Nr u) (n : ℤ) : Nr (u ^ n) ∧ lg (u ^ n) = n * lg u := by
  induction n with
  | zero => simpa using ⟨nr_one, padicLog_one₄⟩
  | succ n ih => rw [zpow_add_one₀ h.ne, padicLog_mul₃ ih.1 h, ih.2]; exact ⟨ih.1.mul h, by push_cast; ring⟩
  | pred n ih =>
    rw [zpow_sub_one₀ h.ne, padicLog_mul₃ ih.1 h.inv, ih.2, padicLog_inv h]; exact ⟨ih.1.mul h.inv, by push_cast; ring⟩
lemma padicLog_prod₄ {I : Type} (s : Finset I) (f : I → ℂ_[p]) (h : ∀ i ∈ s, Nr (f i)) :
    Nr (∏ i ∈ s, f i) ∧ lg (∏ i ∈ s, f i) = ∑ i ∈ s, lg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨nr_one, padicLog_one₄⟩
  | insert a s ha ih =>
    have := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have b := h a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicLog_mul₃ b this.1, this.2]
    exact ⟨b.mul this.1, rfl⟩
lemma exists_padicLog_eq₂ {y : ℂ_[p]} (hy : ‖y‖ < ‖(p : ℂ_[p])‖) : ∃ u, Nr u ∧ lg u = y := by
  let B := Metric.closedBall (1 : ℂ_[p]) ‖y‖
  have nr : ∀ u ∈ B, Nr u := fun u h => (mem_closedBall_iff_norm.1 h).trans_lt hy
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have iso : Isometry fun u : B => lg u.1 := Isometry.of_dist_eq fun a b => by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, norm_padicLog_sub_padicLog₂ (nr _ a.2) (nr _ b.2)]
  have st : ∀ n : ℕ, ∃ u ∈ B, ‖y - lg u‖ ≤ ‖y‖ * (‖y‖ / ‖(p : ℂ_[p])‖) ^ n := fun n => by
    induction n with
    | zero => exact ⟨1, Metric.mem_closedBall_self (norm_nonneg _), by simp [padicLog_one₄]⟩
    | succ n ih =>
      obtain ⟨u, h1, h2⟩ := ih
      have h3 : ‖y - lg u‖ ≤ ‖y‖ := h2.trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by positivity) ((div_le_one p_pos).2 hy.le)))
      have h4 : Nr (1 + (y - lg u)) := by simpa [Nr] using h3.trans_lt hy
      refine ⟨u * (1 + (y - lg u)), mem_closedBall_iff_norm.2 ?_, ?_⟩
      · rw [show u * (1 + (y - lg u)) - 1 = (u - 1) + u * (y - lg u) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_iff_norm.1 h1)
          (by rwa [norm_mul, (nr u h1).norm, one_mul]))
      · have := isAttractingFixedPoint_one_add_pow_sub_one.sub h4
        rw [padicLog_mul₃ (nr u h1) h4, ← sub_sub, norm_sub_rev]
        rw [add_sub_cancel_left] at this
        refine (le_of_eq_of_le (by rw [lg, add_sub_cancel_left]) this).trans ?_
        rw [sq, pow_succ, ← mul_assoc, mul_div_assoc]
        exact mul_le_mul h2 (div_le_div_of_nonneg_right h3 p_pos.le) (by positivity) (by positivity)
  choose u h1 h2 using st
  have : y ∈ Set.range fun u : B => lg u.1 := iso.isClosedEmbedding.isClosed_range.mem_of_tendsto
    (f := fun n => lg (u n)) (b := atTop) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_sub_rev _ _).trans_le (h2 n)) (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one p_pos).2 hy)).const_mul ‖y‖)))
    (.of_forall fun n => ⟨⟨_, h1 n⟩, rfl⟩)
  obtain ⟨v, hv⟩ := this
  exact ⟨v, nr _ v.2, hv⟩
end ClassFieldsTheory.LA
end
end
section
open Filter Topology PowerSeries ClassFieldsTheory.LT
noncomputable section
namespace ClassFieldsTheory.LA
variable {F : Type} [NormedField F] [IsUltrametricDist F] {ρ : ℝ} {a b : F}
lemma norm_add_le_of_norm_le₄ {x y : F} (h : ‖x‖ ≤ ρ) (h' : ‖y‖ ≤ ρ) : ‖x + y‖ ≤ ρ :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
omit [IsUltrametricDist F] in
lemma nmul {x y : F} (h : ‖x‖ ≤ ρ) (h' : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ρ := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) h').trans h
omit [IsUltrametricDist F] in
lemma npow (h : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
lemma pow_sub2 (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1) - (n + 1 : ℕ) * (a - b) * b ^ n‖ ≤ ‖(a - b) ^ 2‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1 + 1) - b ^ (n + 1 + 1) - (n + 1 + 1 : ℕ) * (a - b) * b ^ (n + 1) =
      (a ^ (n + 1) - b ^ (n + 1) - (n + 1 : ℕ) * (a - b) * b ^ n) * a + (a - b) ^ 2 * (n + 1 : ℕ) * b ^ n by
        push_cast; ring]
    exact norm_add_le_of_norm_le₄ (nmul ih ha) (nmul (nmul le_rfl (IsUltrametricDist.norm_natCast_le_one F _)) (npow hb n))
lemma pow_sub1 (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + (a - b) * b ^ n by ring]
    exact norm_add_le_of_norm_le₄ (nmul ih ha) (nmul le_rfl (npow hb n))
lemma frob_add {p : ℕ} (hp : p.Prime) (h : ‖(p : F)‖ ≤ ρ) (i : ℕ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a + b) ^ p ^ i - (a ^ p ^ i + b ^ p ^ i)‖ ≤ ρ := by
  let S : Subring F :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := nmul
      one_mem' := by simp
      add_mem' := norm_add_le_of_norm_le₄
      zero_mem' := by simp
      neg_mem' := fun h => by simpa using h }
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (⟨a, ha⟩ : S) ⟨b, hb⟩ i
  have := congrArg Subtype.val hr
  push_cast at this
  rw [this, add_sub_cancel_left]
  exact nmul (nmul (nmul h ha) hb) r.2
def fz (π : F) (q : ℕ) (z : F) : F := π * z + z ^ q
variable {π : F} {q : ℕ}
lemma fz_le (h1 : ‖π‖ ≤ ρ) (h2 : 2 ≤ q) (h : ‖a‖ ≤ ρ) (h3 : ρ ≤ 1) : ‖fz π q a‖ ≤ ρ * ‖a‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [fz, show π * a + a ^ (k + 2) = (π + a * a ^ k) * a by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le_of_norm_le₄ h1 (nmul h (npow (h.trans h3) k))) (norm_nonneg _)
lemma norm_lubinTateMap_iterate_le (h1 : ‖π‖ ≤ ρ) (h2 : 2 ≤ q) (h : ‖a‖ ≤ ρ) (h3 : ρ ≤ 1) (n) : ‖(fz π q)^[n] a‖ ≤ ρ ^ n * ‖a‖ := by
  have r0 := (norm_nonneg _).trans h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (fz_le h1 h2 (ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r0 h3)).trans h)) h3).trans
      (mul_le_mul_of_nonneg_left ih r0)
lemma norm_lubinTateMap_iterate_le_one (h1 : ‖π‖ ≤ 1) (h2 : 2 ≤ q) (h : ‖a‖ ≤ 1) (n) : ‖(fz π q)^[n] a‖ ≤ 1 :=
  (norm_lubinTateMap_iterate_le h1 h2 h le_rfl n).trans (by simpa)
lemma fz_con (h1 : ‖π‖ ≤ ρ) (h2 : 2 ≤ q) (hq : ‖(q : F)‖ ≤ ρ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ ≤ ρ) :
    ‖fz π q a - fz π q b‖ ≤ ρ * ‖a - b‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans h2)
  have e : ∀ x : F, ‖x‖ ≤ ρ → ‖x * (a - b)‖ ≤ ρ * ‖a - b‖ := fun x hx => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [show fz π (k + 1) a - fz π (k + 1) b = π * (a - b) + ((k + 1 : ℕ) * (a - b) * b ^ k +
    (a ^ (k + 1) - b ^ (k + 1) - (k + 1 : ℕ) * (a - b) * b ^ k)) by simp only [fz]; ring]
  exact norm_add_le_of_norm_le₄ (e _ h1) (norm_add_le_of_norm_le₄ (nmul (e _ hq) (npow hb k)) ((pow_sub2 ha hb k).trans (sq (a - b) ▸ e _ h)))
lemma norm_lubinTateMap_iterate_sub_le (h0 : ρ < 1) (h1 : ‖π‖ ≤ ρ) (h2 : 2 ≤ q) (hq : ‖(q : F)‖ ≤ ρ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a - b‖ ≤ ρ) (n) : ‖(fz π q)^[n] a - (fz π q)^[n] b‖ ≤ ρ * ρ ^ n := by
  have r0 := (norm_nonneg _).trans h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, ← mul_assoc, mul_comm]
    exact (fz_con h1 h2 hq (norm_lubinTateMap_iterate_le_one (h1.trans h0.le) h2 ha n) (norm_lubinTateMap_iterate_le_one (h1.trans h0.le) h2 hb n)
      (ih.trans (mul_le_of_le_one_right r0 (pow_le_one₀ r0 h0.le)))).trans (mul_le_mul_of_nonneg_left ih r0)
omit [IsUltrametricDist F] in
lemma fz_down {u : ℕ → F} (h : ∀ m, fz π q (u (m + 1)) = u m) (n m) : (fz π q)^[n] (u (m + n)) = u m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, h, ih]
lemma seq_uniq (h0 : ρ < 1) (h1 : ‖π‖ ≤ ρ) (h2 : 2 ≤ q) (hq : ‖(q : F)‖ ≤ ρ) {u v : ℕ → F} (ha : ∀ m, ‖u m‖ ≤ 1)
    (hb : ∀ m, ‖v m‖ ≤ 1) (hu : ∀ m, fz π q (u (m + 1)) = u m) (hv : ∀ m, fz π q (v (m + 1)) = v m)
    (h : ∀ m, ‖u m - v m‖ ≤ ρ) (m) : u m = v m := by
  have r0 := (norm_nonneg _).trans h1
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0 h0).const_mul ρ) fun n => ?_))
  rw [← fz_down hu n, ← fz_down hv n]; exact norm_lubinTateMap_iterate_sub_le h0 h1 h2 hq (ha _) (hb _) (h _) n
variable [CompleteSpace F]
lemma seq_ex (h0 : ρ < 1) (h1 : ‖π‖ ≤ ρ) (h2 : 2 ≤ q) (hq : ‖(q : F)‖ ≤ ρ) {s : ℕ → F} (ha : ∀ m, ‖s m‖ ≤ 1)
    (h : ∀ m, ‖fz π q (s (m + 1)) - s m‖ ≤ ρ) :
    ∃ u : ℕ → F, (∀ m, fz π q (u (m + 1)) = u m) ∧ ∀ m, ‖u m - s m‖ ≤ ρ := by
  have r0 := (norm_nonneg _).trans h1
  have st : ∀ m n, ‖(fz π q)^[n + 1] (s (m + (n + 1))) - (fz π q)^[n] (s (m + n))‖ ≤ ρ * ρ ^ n := fun m n =>
    norm_lubinTateMap_iterate_sub_le h0 h1 h2 hq (norm_lubinTateMap_iterate_le_one (h1.trans h0.le) h2 (ha _) 1) (ha _) (h _) n
  choose u hu using fun m => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric
    (f := fun n => (fz π q)^[n] (s (m + n))) ρ ρ h0 fun n => by rw [dist_comm, dist_eq_norm]; exact st m n)
  refine ⟨u, fun m => tendsto_nhds_unique (((show Continuous (fz π q) by unfold fz; fun_prop).tendsto _).comp
    (hu (m + 1))) (((hu m).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_), fun m =>
      le_of_tendsto' ((hu m).sub_const _).norm fun n => ?_⟩
  · simp only [Function.comp, Function.iterate_succ_apply', add_assoc, add_comm 1 n]
  · induction n with
    | zero => simpa
    | succ n ih =>
      rw [← sub_add_sub_cancel _ ((fz π q)^[n] (s (m + n)))]
      exact norm_add_le_of_norm_le₄ ((st m n).trans (mul_le_of_le_one_right r0 (pow_le_one₀ r0 h0.le))) ih
variable {R : Type} [CommRing R] {ι ι' : R →+* F} (hι : ∀ r, ‖ι r‖ ≤ 1) (hι' : ∀ r, ‖ι' r‖ ≤ 1)
lemma cong_E {M : ℕ} (h0 : 0 < ρ) (hM : ∀ a b : F, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖(a + b) ^ M - (a ^ M + b ^ M)‖ ≤ ρ)
    (hr : ∀ r, ‖ι' r - ι r ^ M‖ ≤ ρ) {t u : F} (ht : ‖t‖ < 1) (hu : ‖u‖ < 1) (h : ‖u - t ^ M‖ ≤ ρ) (c : R⟦X⟧) :
    ‖E hι' hu c - E hι ht c ^ M‖ ≤ ρ := by
  have : ∀ n (c : R⟦X⟧), ‖E hι' hu c - E hι ht c ^ M‖ ≤ max ρ (‖u‖ ^ n) := fun n => by
    induction n with
    | zero => exact fun c => le_max_of_le_right (by
        rw [sub_eq_add_neg, pow_zero]; exact norm_add_le_of_norm_le₄ (E_le _ _ _) (by simpa using npow (E_le hι ht c) M))
    | succ n ih =>
      intro c
      obtain ⟨d, hd⟩ := X_dvd_iff.2 (show constantCoeff (c - C (constantCoeff c)) = 0 by simp)
      rw [sub_eq_iff_eq_add'.1 hd]
      simp only [map_add, map_mul, E_C, E_X]
      generalize constantCoeff c = r
      rw [show ι' r + u * E hι' hu d - (ι r + t * E hι ht d) ^ M = (ι' r - ι r ^ M) +
        -((ι r + t * E hι ht d) ^ M - (ι r ^ M + (t * E hι ht d) ^ M)) + (u - t ^ M) * E hι ht d ^ M +
        u * (E hι' hu d - E hι ht d ^ M) by ring]
      refine norm_add_le_of_norm_le₄ (le_max_of_le_left (norm_add_le_of_norm_le₄ (norm_add_le_of_norm_le₄ (hr r) (by
        rw [norm_neg]; exact hM _ _ (hι _) (nmul ht.le (E_le _ _ _)))) (nmul h (npow (E_le _ _ _) _)))) ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (ih d) (norm_nonneg _)).trans ?_
      rw [mul_max_of_nonneg _ _ (norm_nonneg _), pow_succ']
      exact max_le_max (mul_le_of_le_one_left h0.le hu.le) le_rfl
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 hu
  exact (this n c).trans (max_le le_rfl hn.le)
theorem per_or_tow {π : R} (L : LR π q) {M : ℕ} (M0 : M ≠ 0) (h0 : ρ < 1) (n0 : ι' π ≠ 0) (h1 : ‖ι π‖ ≤ ρ)
    (h1' : ‖ι' π‖ ≤ ρ) (hM : ∀ a b : F, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖(a + b) ^ M - (a ^ M + b ^ M)‖ ≤ ρ)
    (hr : ∀ r, ‖ι' r - ι r ^ M‖ ≤ ρ) {t : ℕ → F} (T : Tow (ι π) q t) (ht : ∀ n, ‖t n‖ < 1) {J : Type}
    (g : J → F →+* F) (hg : ∀ γ x, ‖g γ x‖ = ‖x‖) (e : ∀ γ r, g γ (ι' r) = ι' r) (a : J → R) (c : J → R⟦X⟧)
    (hc : ∀ γ, Br π q (a γ) (c γ)) (act : ∀ γ n, g γ (t n) = E hι (ht n) (c γ)) :
    (∃ z, z ≠ 0 ∧ ∀ γ, g γ z = ι' (a γ) * z) ∨
      ∃ s, Tow (ι' π) q s ∧ ∀ n, ∃ h : ‖s n‖ < 1, ∀ γ, g γ (s n) = E hι' h (c γ) := by
  have h2 := L.two
  have p0 := norm_pos_iff.2 n0
  have r0 := p0.trans_le h1'
  have hq : ‖(q : F)‖ ≤ ρ := by
    obtain ⟨k, hk⟩ := L.bin 1 one_pos h2
    rw [Nat.choose_one_right] at hk
    rw [← map_natCast ι', hk, map_mul]; exact nmul h1' (hι' _)
  have tM : ∀ n, ‖t n ^ M‖ < 1 := fun n => by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (ht n) M0
  obtain ⟨u, u1, u2⟩ := seq_ex (s := fun n => t n ^ M) h0 h1' h2 hq (fun n => (tM n).le) fun m => by
    rw [fz, ← pow_mul, mul_comm M, pow_mul, add_sub_assoc]
    refine norm_add_le_of_norm_le₄ (nmul h1' (tM _).le) ((pow_sub1 (npow (ht _).le _) (ht _).le _).trans ?_)
    rw [← T.2.2 m, sub_add_cancel_right, norm_neg]; exact nmul h1 (ht _).le
  have u3 : ∀ n, ‖u n‖ < 1 := fun n => by
    rw [← sub_add_cancel (u n) (t n ^ M)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((u2 n).trans_lt h0) (tM n))
  have gf : ∀ γ x, g γ (fz (ι' π) q x) = fz (ι' π) q (g γ x) := fun γ x => by simp [fz, e]
  have flt : ∀ z : F, ‖z‖ < 1 → ∀ n, ‖(fz (ι' π) q)^[n] z‖ ≤ max ρ ‖z‖ ^ n * ‖z‖ := fun z h n =>
    norm_lubinTateMap_iterate_le (h1'.trans (le_max_left _ _)) h2 (le_max_right _ _) (max_le h0.le h.le) n
  have flt' : ∀ {z : F}, ‖z‖ < 1 → ∀ n, ‖(fz (ι' π) q)^[n] z‖ < 1 := fun {z} h n =>
    (flt z h n).trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (max_le h0.le h.le))).trans_lt h)
  have Ef : ∀ γ {z : F} (h : ‖z‖ < 1) n, E hι' (flt' h n) (c γ) = (fz (ι' π) q)^[n] (E hι' h (c γ)) :=
    fun γ z h n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply' _ _ (E _ _ _), ← ih]
        exact (hc γ).ev_f hι' h2 _ _ (Function.iterate_succ_apply' (fz (ι' π) q) _ _).symm
  have G0 : ∀ γ n, g γ (u n) = E hι' (u3 n) (c γ) := fun γ =>
    seq_uniq h0 h1' h2 hq (fun m => (hg _ _).trans_le (u3 m).le) (fun m => E_le _ _ _) (fun m => by rw [← gf, u1])
      (fun m => ((hc γ).ev_f hι' h2 _ _ (u1 m)).symm) fun m => by
        rw [← sub_add_sub_cancel _ (g γ (t m ^ M))]
        refine norm_add_le_of_norm_le₄ (by rw [← map_sub, hg]; exact u2 m) ?_
        rw [norm_sub_rev, map_pow, act]
        exact cong_E hι hι' r0 hM hr _ _ (u2 m) _
  have G : ∀ γ n k, g γ ((fz (ι' π) q)^[k] (u n)) = E hι' (flt' (u3 n) k) (c γ) := fun γ n k => by
    rw [Ef γ (u3 n), ← G0]; exact Function.Semiconj.iterate_right (gf γ) k _
  obtain ⟨m, hm⟩ : ∃ m, u m ≠ 0 := by
    by_contra! hz
    obtain ⟨θ, θ1, θ2, hθ⟩ : ∃ θ : ℝ, ρ ≤ θ ∧ θ < 1 ∧ ρ < θ ^ M :=
      (((eventually_ge_nhds h0).and ((continuous_pow M).continuousAt.eventually
        (lt_mem_nhds (by simpa using h0)))).filter_mono (nhdsWithin_le_nhds (s := Set.Iio 1))).and
        self_mem_nhdsWithin |>.exists.imp fun _ h => ⟨h.1.1, h.2, h.1.2⟩
    have b : ∀ n, ‖t n‖ ≤ θ := fun n => (lt_of_pow_lt_pow_left₀ M (r0.le.trans θ1) ((by
      simpa [hz] using u2 n : ‖t n‖ ^ M ≤ ρ).trans_lt hθ)).le
    refine T.2.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r0.le.trans θ1) θ2)
      fun n => ?_))
    rw [← fz_down T.2.2 n 1]
    exact (norm_lubinTateMap_iterate_le (h1.trans θ1) h2 (b _) θ2.le n).trans
      (mul_le_of_le_one_right (pow_nonneg (r0.le.trans θ1) _) (ht _).le)
  by_cases hk : ∃ k, (fz (ι' π) q)^[k] (u m) = 0
  · classical
    obtain ⟨k, e1⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero ((Nat.find_eq_zero hk).not.2 hm))
    refine .inr ⟨fun n => (fz (ι' π) q)^[k + 1] (u (m + n)), ⟨e1 ▸ Nat.find_spec hk, ?_, fun n => ?_⟩,
      fun n => ⟨_, fun γ => G γ _ _⟩⟩
    · beta_reduce
      rw [Function.iterate_succ_apply, u1]; exact Nat.find_min hk (by omega)
    · refine (Function.iterate_succ_apply' (fz (ι' π) q) _ _).symm.trans ?_
      rw [Function.iterate_succ_apply, ← add_assoc, u1]
  · obtain ⟨k, e1⟩ := exists_pow_lt_of_lt_one p0 (max_lt h0 (u3 m))
    have z1 := (flt _ (u3 m) k).trans_lt ((mul_le_of_le_one_right (by positivity) (u3 m).le).trans_lt e1)
    have K : IsAttractingFixedPoint (fz (ι' π) q) (ι' π) := ⟨n0, h1'.trans_lt h0, fun z hz => by
      rw [fz, add_sub_cancel_left, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hz.le h2⟩
    have z0 : ‖(0 : F)‖ < ‖ι' π‖ := by simpa
    have k0 : kg (fz (ι' π) q) (ι' π) 0 = 0 := by simpa using K.norm z0
    refine .inl ⟨kg _ (ι' π) _, norm_ne_zero_iff.1 (K.norm z1 ▸ norm_ne_zero_iff.2 fun h => hk ⟨k, h⟩), fun γ => ?_⟩
    rw [K.map z1 _ (hg γ) (e γ _) (gf γ), K.lin z1 (b := ι' (a γ)) ((hg _ _).trans_lt z1) z0, k0, add_zero]
    intro n
    have i0 : (fz (ι' π) q)^[n] 0 = 0 := by simpa using K.it z0 n
    obtain ⟨d, hd⟩ := (hc γ).dvd2
    rw [G, ← Ef, i0, add_zero, sub_eq_iff_eq_add.1 hd]
    simp only [map_add, map_mul, map_pow, E_C, E_X, add_sub_cancel_right]
    exact nmul (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_iterate_le_pow_of_isAttractingFixedPoint z1 n) 2) (E_le _ _ _)
end ClassFieldsTheory.LA
end
end
