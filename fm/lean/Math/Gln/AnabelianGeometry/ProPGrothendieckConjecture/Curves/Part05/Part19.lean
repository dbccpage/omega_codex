import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F]
def integralOverSetSubring (s : Set F) : Subring F := (integralClosure (Subring.closure s) F).toSubring
theorem d3_val {s : Set F} {a : F} : a ∈ integralOverSetSubring s ↔ ∀ W : ValuationSubring F, s ⊆ W → a ∈ W := by
  rw [integralOverSetSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact Subtype.forall
theorem d3_in {s : Set F} {a : F} (h : a ∈ s) : a ∈ integralOverSetSubring s := d3_val.2 fun _ e => e h
theorem d3_mono {s t : Set F} (h : s ⊆ t) {a : F} (m : a ∈ integralOverSetSubring s) : a ∈ integralOverSetSubring t := d3_val.2 fun W e => d3_val.1 m W (h.trans e)
theorem d3_pow {s : Set F} {y a : F} (h : a ∈ integralOverSetSubring (insert y⁻¹ s)) : ∀ᶠ N in Filter.atTop, y ^ N * a ∈ integralOverSetSubring (insert y s) := by
  have y1 : y ∈ Subring.closure (insert y s) := Subring.subset_closure (Set.mem_insert _ _)
  have k : ∀ c ∈ Subring.closure (insert y⁻¹ s), ∃ N, ∀ n ≥ N, y ^ n * c ∈ Subring.closure (insert y s) := fun c hc => by
    induction hc using Subring.closure_induction with
    | mem c hc =>
      refine ⟨1, fun n hn => ?_⟩
      rcases hc with rfl | hc
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [pow_succ, mul_assoc]
        refine mul_mem (pow_mem y1 _) ?_
        by_cases e : y = 0
        · simp [e]
        · simp [e]
      · exact mul_mem (pow_mem y1 _) (Subring.subset_closure (Set.mem_insert_of_mem _ hc))
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, fun n _ => by simpa using pow_mem y1 n⟩
    | add a b _ _ i j =>
      obtain ⟨N, i⟩ := i
      obtain ⟨M, j⟩ := j
      exact ⟨N + M, fun n hn => mul_add (y ^ n) a b ▸ add_mem (i n (by omega)) (j n (by omega))⟩
    | neg a _ i => exact i.imp fun N i n hn => mul_neg (y ^ n) a ▸ neg_mem (i n hn)
    | mul a b _ _ i j =>
      obtain ⟨N, i⟩ := i
      obtain ⟨M, j⟩ := j
      refine ⟨N + M, fun n hn => ?_⟩
      have := mul_mem (i N le_rfl) (j (n - N) (by omega))
      rwa [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by omega)] at this
  obtain ⟨P, m, e⟩ := h
  choose N hN using fun i => k _ (P.coeff i).2
  refine (Filter.eventually_ge_atTop ((Finset.range P.natDegree).sup N)).mono fun n hn => ?_
  have m' := m.map (algebraMap _ F)
  have hp : (↑((P.map (algebraMap _ F)).scaleRoots (y ^ n)).coeffs : Set F) ⊆ Subring.closure (insert y s) := fun c hc => by
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots, m.natDegree_map]
    rcases lt_trichotomy i P.natDegree with l | rfl | l
    · rw [coeff_map, mul_comm, ← pow_mul]
      exact hN i _ (((Finset.le_sup (Finset.mem_range.2 l)).trans hn).trans (Nat.le_mul_of_pos_right _ (by omega)))
    · simp [m.coeff_natDegree]
    · simp [coeff_eq_zero_of_natDegree_lt l]
  refine ⟨toSubring _ _ hp, (monic_toSubring _ _ hp).2 ((monic_scaleRoots_iff _).2 m'), ?_⟩
  rw [eval₂_eq_eval_map]
  refine (congrArg _ (map_toSubring _ _ hp)).trans ?_
  exact scaleRoots_eval₂_eq_zero (RingHom.id F) (s := y ^ n) (by rw [eval₂_id, ← eval₂_eq_eval_map, e])
theorem d3_prod (W : ValuationSubring F) {n : ℕ} (h : 0 < n) {u : F} {e : ℕ → F} (m : ∀ i, e i ∈ W) (a : ∏ i ∈ Finset.range n, (u - e i) ∈ W) : u ∈ W := by
  by_contra c
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 h
  have b (i) : u - e i ∉ W := fun h => c (by simpa using add_mem h (m i))
  have := mul_mem (prod_mem (t := Finset.range n) fun i _ => (W.mem_or_inv_mem _).resolve_left (b i)) a
  rw [Finset.prod_range_succ, Finset.prod_inv_distrib, inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun i _ (h : u - e i = 0) => b i (h ▸ zero_mem W))] at this
  exact b n this
end
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F}
variable (p v) in
def regularOnSpecialFibreChart (y : F) : Subring F := integralOverSetSubring (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1} ∪ {a | v a < 1}))
variable (L) in
def integralChartSubring (y : F) : Subring F := L.toSubring ⊓ integralOverSetSubring (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))
theorem mem_modelChart_iff_mem_integralChartSubring {y a : F} : a ∈ ModelChart L y ↔ a ∈ integralChartSubring L y := Iff.rfl
theorem d3_m {y a : F} (h : v a < 1) : a ∈ regularOnSpecialFibreChart p v y := d3_in (.inr (.inr h))
theorem d3_k {y : F} {c : Qb p} (h : ‖c‖ ≤ 1) : algebraMap _ F c ∈ regularOnSpecialFibreChart p v y := d3_in (.inr (.inl ⟨c, h, rfl⟩))
theorem mem_regularOnSpecialFibreChart_of_mem_modelChart {y a : F} (h : a ∈ ModelChart L y) : a ∈ regularOnSpecialFibreChart p v y := d3_mono (Set.insert_subset_insert Set.subset_union_left) h.2
theorem d3_pt {y a : F} {W} (w : IsSpecialFibrePoint₂ p v W) (m : y ∈ W) (h : a ∈ regularOnSpecialFibreChart p v y) : a ∈ W :=
  d3_val.1 h W (Set.insert_subset m (Set.union_subset (by rintro _ ⟨c, h, rfl⟩; exact w.2.2.1 c h) w.2.1))
theorem d3_loc {x y a : F} {W : ValuationSubring F} (x0 : x ≠ 0) (xL : x ∈ L) (h : a ∈ ModelLocalRing L x W) (m : y ∈ W) (e : y = x ∨ y = x⁻¹) : ∃ f ∈ ModelChart L y, W.valuation f = 1 ∧ f * a ∈ ModelChart L y := by
  obtain ⟨y', m', e', b, b1, b2, b3⟩ := h
  have : y' = y ∨ y' = y⁻¹ := by rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;> simp
  have yL : y ∈ L := by rcases e with rfl | rfl; exacts [xL, inv_mem xL]
  have y0 : y ≠ 0 := by rcases e with rfl | rfl; exacts [x0, inv_ne_zero x0]
  rcases this with rfl | rfl
  · exact ⟨b, b1, b2, mul_comm a b ▸ b3⟩
  obtain ⟨N, i, j⟩ := ((d3_pow b1.2).and (d3_pow b3.2)).exists
  have : W.valuation y = 1 := le_antisymm ((W.valuation_le_one_iff _).2 m) (by
    have := (W.valuation_le_one_iff _).2 m'
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff])] at this)
  exact ⟨_, ⟨mul_mem (pow_mem yL N) b1.1, i⟩, by simp [this, b2], by rw [mul_assoc, mul_comm b]; exact ⟨mul_mem (pow_mem yL N) b3.1, j⟩⟩
variable (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include hv hc
theorem d3_le {y a : F} (m : v y ≤ 1) (h : a ∈ regularOnSpecialFibreChart p v y) : v a ≤ 1 :=
  d3_val.1 h ⟨abvIntegerSubring hv, fun a => (le_total (v a) 1).imp_right fun h => show v a⁻¹ ≤ 1 from (map_inv₀ v a).trans_le (inv_le_one_of_one_le₀ h)⟩
    (Set.insert_subset m (Set.union_subset (by rintro _ ⟨c, h, rfl⟩; exact (hc c).trans_le h) fun a (h : v a < 1) => show v a ≤ 1 from h.le))
theorem d3_const {x w : F} (h : w ∈ regularOnSpecialFibreChart p v x) (h' : w ∈ regularOnSpecialFibreChart p v x⁻¹) : ∃ c : Qb p, v (w - algebraMap _ F c) < 1 := by
  have h0 : w ∈ regularOnSpecialFibreChart p v 0 := d3_val.2 fun W e => (W.mem_or_inv_mem x).elim (fun m => d3_val.1 h W (Set.insert_subset m ((Set.subset_insert _ _).trans e)))
    fun m => d3_val.1 h' W (Set.insert_subset m ((Set.subset_insert _ _).trans e))
  have w1 := d3_le hv hc (by simp) h0
  have k : ∀ a ∈ Subring.closure (insert 0 (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1} ∪ {a | v a < 1})), ∃ c : Qb p, v (a - algebraMap _ F c) < 1 := fun a ha => by
    have o (a) (ha : a ∈ Subring.closure (insert 0 (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1} ∪ {a | v a < 1}))) : v a ≤ 1 :=
      d3_le hv hc (y := 0) (by simp) (isIntegral_algebraMap (x := (⟨a, ha⟩ : Subring.closure _)))
    induction ha using Subring.closure_induction with
    | mem a ha =>
      rcases ha with rfl | ⟨c, -, rfl⟩ | ha
      exacts [⟨0, by simp⟩, ⟨c, by simp⟩, ⟨0, by simpa using ha⟩]
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | add a b _ _ i j =>
      obtain ⟨c, i⟩ := i
      obtain ⟨d, j⟩ := j
      exact ⟨c + d, by rw [map_add, add_sub_add_comm]; exact et_alt hv i j⟩
    | neg a _ i => exact i.elim fun c i => ⟨-c, by rwa [map_neg, neg_sub_neg, v.map_sub]⟩
    | mul a b ha hb i j =>
      obtain ⟨c, i⟩ := i
      obtain ⟨d, j⟩ := j
      refine ⟨c * d, ?_⟩
      convert et_alt hv (abv_mul_lt_of_lt_of_le_one i (o b hb)) (abv_mul_lt_of_lt_of_le_one j (et_int hv i (o a ha))) using 2
      rw [map_mul]; ring
  obtain ⟨P, m, e⟩ := h0
  choose c hc' using fun i => k _ (P.coeff i).2
  have gm := monic_X_pow_add (degree_sum_fin_lt fun i : Fin P.natDegree => c i)
  have b : v (aeval w (X ^ P.natDegree + ∑ i : Fin P.natDegree, C (c i) * X ^ i.1)) < 1 := by
    rw [m.as_sum, Finset.sum_range] at e
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C] at e
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [eq_neg_of_add_eq_zero_left e, neg_add_eq_sub, v.map_sub, ← Finset.sum_sub_distrib]
    exact abv_sum_lt_one_of_forall_lt_one hv fun i _ => by rw [← sub_mul]; exact abv_mul_lt_of_lt_of_le_one (hc' i) (pow_mem (show w ∈ abvIntegerSubring hv from w1) i)
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic gm, map_multiset_prod] at b
  by_contra! n
  refine b.not_ge (Multiset.prod_induction (fun x => 1 ≤ v x) _ (fun x y s t => by simpa using one_le_mul_of_one_le_of_one_le s t) (by simp) ?_)
  simp only [Multiset.mem_map]
  rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩
  simpa using n r
theorem d3_glue {y u : F} (yL : y ∈ L) (y1 : v y = 1) (yt : y⁻¹ ∉ regularOnSpecialFibreChart p v y) (N : AddSubgroup F) (n1 : ∀ r ∈ ModelChart L y, ∀ a ∈ N, r * a ∈ N) (n2 : ∀ a, v a < 1 → a ∈ N) (u1 : v u ≤ 1)
    (h : ∀ W, IsSpecialFibrePoint₂ p v W → y ∈ W → ∃ f ∈ ModelChart L y, W.valuation f = 1 ∧ f * u ∈ N) : u ∈ N := by
  have o {a} (m : a ∈ ModelChart L y) : v a ≤ 1 := d3_le hv hc y1.le (mem_regularOnSpecialFibreChart_of_mem_modelChart m)
  let B : Subring F :=
    { carrier := {a | ∃ b ∈ integralChartSubring L y, v (b - a) < 1}
      mul_mem' := fun ⟨c, m, i⟩ ⟨d, n, j⟩ => ⟨c * d, mul_mem m n, by convert et_alt hv (abv_mul_lt_of_lt_of_le_one i (o n)) (abv_mul_lt_of_lt_of_le_one j (et_int hv i (o m))) using 2; ring⟩
      one_mem' := ⟨1, one_mem _, by simp⟩
      add_mem' := fun ⟨c, m, i⟩ ⟨d, n, j⟩ => ⟨c + d, add_mem m n, by rw [add_sub_add_comm]; exact et_alt hv i j⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨c, m, i⟩ => ⟨-c, neg_mem m, by rwa [neg_sub_neg, v.map_sub]⟩ }
  have b1 {a} (m : a ∈ ModelChart L y) : a ∈ B := ⟨a, m, by simp⟩
  have b2 {a} (m : v a < 1) : a ∈ B := ⟨0, zero_mem _, by simpa⟩
  have b3 (a : B) : a.1 ∈ regularOnSpecialFibreChart p v y := by
    obtain ⟨b, m, i⟩ := a.2
    simpa using sub_mem (mem_regularOnSpecialFibreChart_of_mem_modelChart (mem_modelChart_iff_mem_integralChartSubring.2 m)) (d3_m i)
  let I : Ideal B :=
    { carrier := {f | f.1 * u ∈ N}
      add_mem' := fun i j => by simpa [add_mul] using add_mem i j
      zero_mem' := by simp
      smul_mem' := fun r f i => by
        obtain ⟨b, m, j⟩ := r.2
        have := sub_mem (n1 b m _ i) (n2 _ (abv_mul_lt_of_lt_of_le_one (abv_mul_lt_of_lt_of_le_one j (d3_le hv hc y1.le (b3 f))) u1))
        show r.1 * f.1 * u ∈ N
        convert this using 1
        ring }
  by_contra c
  obtain ⟨M, mx, IM⟩ := I.exists_le_maximal fun e => c (by simpa using (show (1 : B).1 * u ∈ N from (Ideal.eq_top_iff_one I).1 e))
  obtain ⟨W, w1, w2⟩ := M.image_subset_nonunits_valuationSubring mx.ne_top
  have w3 (a : B) (m : a ∈ M) : W.valuation a < 1 := w2 ⟨a, m, rfl⟩
  have yB : y ∈ ModelChart L y := ⟨yL, d3_in (.inl rfl)⟩
  have y0 : y ≠ 0 := fun e => by simp [e] at y1
  have : IsSpecialFibrePoint₂ p v W := by
    refine ⟨fun a m => ?_, fun a m => w1 (b2 m), fun c m => w1 (b1 ⟨algebraMap_mem L c, d3_in (.inr ⟨c, m, rfl⟩)⟩), ?_⟩
    · by_contra! l
      have i : v a⁻¹ < 1 := (map_inv₀ v a).trans_lt (inv_lt_one_of_one_lt₀ l)
      have := w3 ⟨_, b2 i⟩ (IM (n2 _ (abv_mul_lt_of_lt_of_le_one i u1)))
      have a0 : a ≠ 0 := fun e => by simp [e] at l; linarith
      rw [map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff])] at this
      exact this.not_ge ((W.valuation_le_one_iff _).2 m)
    · by_contra! l
      have w4 (a : B) (m : a ∈ M) : v a < 1 := by
        by_contra! i
        have a0 : a.1 ≠ 0 := fun e => by simp [e] at i; linarith
        have := (W.valuation_le_one_iff _).2 (l a.1⁻¹ ((map_inv₀ v _).trans_le (inv_le_one_of_one_le₀ i)))
        rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using a0)] at this
        exact this.not_gt (w3 a m)
      obtain ⟨s, i, m, e⟩ := mx.exists_inv (x := ⟨y, b1 yB⟩) fun m => (w4 _ m).ne y1
      have e' : s.1 * y + i = 1 := congrArg Subtype.val e
      refine yt ?_
      convert add_mem (b3 s) (d3_m (abv_mul_lt_of_lt_of_le_one (b := y⁻¹) (w4 i m) (by simp [y1]))) using 1
      field_simp
      linear_combination -e'
  obtain ⟨f, m, i, j⟩ := h W this (w1 (b1 yB))
  exact (w3 ⟨f, b1 m⟩ (IM j)).ne i
end ProPGrothendieck.CurveTowers.G
