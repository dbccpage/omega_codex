import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part04
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Polynomial Finset IsUltrametricDist
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {a b y : K} {c : ℝ}
theorem o2_add (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := (norm_add_le_max a b).trans (max_le h k)
theorem o2_sub (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by rw [sub_eq_add_neg]; exact o2_add h (by rwa [norm_neg])
omit [IsUltrametricDist K] in
theorem o2_mul (h : ‖a‖ ≤ c) (k : ‖b‖ ≤ 1) : ‖a * b‖ ≤ c := by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) k).trans h
omit [IsUltrametricDist K] in
theorem norm_pow_le_one_of_norm_le_one₄ (h : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
variable (K) in
def limitFieldSubring : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' := o2_mul
  one_mem' := norm_one.le
  add_mem' := o2_add
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' h := (norm_neg _).trans_le h
theorem o2_cg (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ 1) (e : ‖a - b‖ ≤ c) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ c := by
  obtain ⟨r, o⟩ := sub_dvd_pow_sub_pow (⟨a, h⟩ : limitFieldSubring K) ⟨b, k⟩ n
  rw [show a ^ n - b ^ n = (a - b) * r from congrArg Subtype.val o]
  exact o2_mul e r.2
theorem o2_fr {p : ℕ} (hp : p.Prime) (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ 1) (e : ‖(p : K)‖ ≤ c) (n : ℕ) : ‖(a + b) ^ p ^ n - (a ^ p ^ n + b ^ p ^ n)‖ ≤ c := by
  obtain ⟨r, o⟩ := exists_add_pow_prime_pow_eq hp (⟨a, h⟩ : limitFieldSubring K) ⟨b, k⟩ n
  rw [show (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n + p * a * b * r from congrArg Subtype.val o, add_sub_cancel_left]
  exact o2_mul (o2_mul (o2_mul e h) k) r.2
theorem norm_sub_pow_prime_pow_le₂ {p : ℕ} (hp : p.Prime) (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ 1) (e : ‖(p : K)‖ ≤ c) {n : ℕ} (o : ‖a ^ p ^ n - b ^ p ^ n‖ ≤ c) : ‖a - b‖ ^ p ^ n ≤ c := by
  have := o2_sub o (o2_fr hp (o2_sub h k) k e n)
  rwa [sub_add_cancel, show ∀ u v w : K, u - v - (u - (w + v)) = w from fun _ _ _ => by ring, norm_pow] at this
theorem o2_ev {R : Subring K} (r : ∀ a : R, ‖a.1‖ ≤ 1) (h : ‖y‖ ≤ 1) (F : R[X]) : ‖aeval y F‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => o2_mul (r _) (norm_pow_le_one_of_norm_le_one₄ h i)
theorem norm_aeval_le_prod_norm_sub_roots (h : ‖y‖ ≤ 1) (Z : Finset K) : ∀ Q : (limitFieldSubring K)[X], (∀ z ∈ Z, ‖z‖ ≤ 1 ∧ aeval z Q = 0) → ‖aeval y Q‖ ≤ ∏ z ∈ Z, ‖y - z‖ := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact fun Q _ => o2_ev (·.2) h Q
  | insert z Z n i =>
    intro Q o
    obtain ⟨u, v⟩ := o z (mem_insert_self ..)
    obtain ⟨Q, rfl⟩ := (dvd_iff_isRoot (a := (⟨z, u⟩ : limitFieldSubring K)) (p := Q)).2 (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := K) (⟨z, u⟩ : limitFieldSubring K) Q).symm.trans v))
    have e : ∀ w : K, aeval w ((X - C (⟨z, u⟩ : limitFieldSubring K)) * Q) = (w - z) * aeval w Q := fun w => by rw [map_mul, map_sub, aeval_X, aeval_C]; rfl
    rw [prod_insert n, e, norm_mul]
    refine mul_le_mul_of_nonneg_left (i Q fun w m => ?_) (norm_nonneg _)
    have := o w (mem_insert_of_mem m)
    exact ⟨this.1, (mul_eq_zero.1 (e w ▸ this.2)).resolve_left (sub_ne_zero.2 (ne_of_mem_of_not_mem m n))⟩
theorem norm_sum_mul_pow_le_prod_norm_sub (h : ‖y‖ ≤ 1) {Z : Finset K} {ι : Type} [Fintype ι] {u : ι → K} {e : ι → ℕ} (k : ∀ i, ‖u i‖ ≤ 1) (o : ∀ z ∈ Z, ‖z‖ ≤ 1 ∧ ∑ i, u i * z ^ e i = 0) : ‖∑ i, u i * y ^ e i‖ ≤ ∏ z ∈ Z, ‖y - z‖ := by
  have : ∀ w : K, aeval w (∑ i, C (⟨u i, k i⟩ : limitFieldSubring K) * X ^ e i) = ∑ i, u i * w ^ e i := fun w => by
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]; rfl
  rw [← this]
  exact norm_aeval_le_prod_norm_sub_roots h Z _ fun z m => ⟨(o z m).1, (this z).trans (o z m).2⟩
theorem exists_monic_natDegree_eq_norm_aeval_le {R : Subring K} (r : ∀ a : R, ‖a.1‖ ≤ 1) (h : ‖y‖ ≤ 1) {l : R} (l1 : ‖l.1‖ < 1) {G H : R[X]} (u : IsUnit G.leadingCoeff) (c0 : 0 < c) (e : ‖aeval y (G + C l * H)‖ ≤ c) :
    ∃ P : R[X], P.Monic ∧ P.natDegree = G.natDegree ∧ ‖aeval y P‖ ≤ c := by
  obtain ⟨u, o⟩ := u
  have m : (C u⁻¹.1 * G).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← o, u.inv_mul])
  replace e : ‖aeval y (C u⁻¹.1 * G + C l * (C u⁻¹.1 * H))‖ ≤ c := by
    rw [mul_left_comm, ← mul_add, mul_comm, map_mul]
    exact o2_mul e (o2_ev r h _)
  rw [← natDegree_C_mul (p := G) u⁻¹.ne_zero]
  generalize C u⁻¹.1 * G = G at m e
  generalize C u⁻¹.1 * H = H at e
  have k : ∀ (N : ℕ) (F : R[X]), ∃ S : R[X], S.degree < G.degree ∧ ‖aeval y (F - S)‖ ≤ max c (‖l.1‖ ^ N) := fun N => by
    induction N with
    | zero => exact fun F => ⟨0, bot_lt_iff_ne_bot.2 (mt degree_eq_bot.1 m.ne_zero), (o2_ev r h _).trans (by simp)⟩
    | succ N i =>
      intro F
      obtain ⟨S, s, t⟩ := i (H * (F /ₘ G))
      refine ⟨F %ₘ G - l • S, (degree_sub_le _ _).trans_lt (max_lt (degree_modByMonic_lt F m) ((degree_smul_le _ _).trans_lt s)), ?_⟩
      rw [show F - (F %ₘ G - l • S) = (G + C l * H) * (F /ₘ G) - C l * (H * (F /ₘ G) - S) by rw [smul_eq_C_mul]; linear_combination -modByMonic_add_div F G, map_sub, map_mul, map_mul _ (C l), aeval_C]
      refine o2_sub ((o2_mul e (o2_ev r h _)).trans (le_max_left ..)) ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans ?_
      rw [mul_max_of_nonneg _ _ (norm_nonneg _), pow_succ']
      exact max_le_max (mul_le_of_le_one_left c0.le (r l)) le_rfl
  obtain ⟨N, n⟩ := exists_pow_lt_of_lt_one c0 l1
  obtain ⟨S, s, t⟩ := k N G
  exact ⟨G - S, m.sub_of_left s, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt s), t.trans (max_le le_rfl n.le)⟩
theorem exists_monic_coeff_mem_norm_eval_le {p : ℕ} (hp : p.Prime) [CharP K p] {E : Subfield K} {l : K} (m : l ∈ E) (l1 : ‖l‖ < 1) (h : ‖y‖ ≤ 1) {ι : Type} [Fintype ι] {D : ℕ} (N : ι × Fin (D + 1) → ℕ) (e : ι → ℕ) {t i} (n : ¬ p ∣ N (t, i))
    (e0 : ∀ s, e s = 0 ↔ s = t) (c0 : 0 < c) (o : ‖∑ s, N s * l ^ e s.1 * y ^ s.2.1‖ ≤ c) : ∃ P : K[X], P.Monic ∧ P.natDegree ≤ D ∧ (∀ m, P.coeff m ∈ E) ∧ ‖P.eval y‖ ≤ c := by
  classical
  let R := E.toSubring ⊓ limitFieldSubring K
  let L : R := ⟨l, m, l1.le⟩
  let G₀ : ℕ[X] := ∑ i : Fin (D + 1), C (N (t, i)) * X ^ i.1
  let G := G₀.map (Nat.castRingHom R)
  have z : ∀ k : ℕ, (k : R) ≠ 0 ↔ ¬ p ∣ k := fun k => (CharP.cast_eq_zero_iff R p k).not
  have g : G ≠ 0 := fun q => (z _).2 n (by
    have := congrArg (coeff · i) q
    simpa [G, G₀, coeff_X_pow, Fin.val_inj] using this)
  obtain ⟨P, a, b, d⟩ := exists_monic_natDegree_eq_norm_aeval_le (R := R) (·.2.2) h (l := L) l1 (G := G) (H := ∑ s ∈ univ.erase t, ∑ i : Fin (D + 1), C (N (s, i) * L ^ (e s - 1)) * X ^ i.1) (by
    have := mt leadingCoeff_eq_zero.1 g
    rw [leadingCoeff, coeff_map] at this ⊢
    exact (CharP.isUnit_natCast_iff hp).2 ((z _).1 this)) c0 (by
    convert o using 2
    rw [Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ t), map_add, mul_sum, map_sum]
    refine congrArg₂ _ (by simp [G, G₀, Polynomial.map_sum, (e0 t).2 rfl]) (sum_congr rfl fun s q => ?_)
    obtain ⟨k, w⟩ := Nat.exists_eq_add_one_of_ne_zero (mt (e0 s).1 (mem_erase.1 q).1)
    simp only [w, mul_sum, map_sum, map_mul, map_pow, aeval_C, aeval_X, map_natCast, Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => show l * (_ * l ^ k * _) = _ by ring)
  refine ⟨P.map R.subtype, a.map _, natDegree_map_le.trans (b.trans_le (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.is_le))),
    fun k => by rw [coeff_map]; exact (P.coeff k).2.1, by rwa [eval_map]⟩
end
theorem prod_pow_le_pow_card_mul_card {Y : Type} {p C : ℕ} (hp : 2 ≤ p) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {Z : Finset Y} {S : Finset ℕ} {W : ℕ → Finset Y} {f : Y → ℝ} (f1 : ∀ z ∈ Z, 0 ≤ f z ∧ f z ≤ 1)
    (h : ∀ s ∈ S, W s ⊆ Z ∧ #Z ≤ C * p ^ s * #(W s) ∧ ∀ z ∈ W s, f z ≤ c ^ p ^ s) : (∏ z ∈ Z, f z) ^ (2 * C) ≤ c ^ (#S * #Z) := by
  classical
  have a : ∀ z ∈ Z, f z ^ 2 ≤ c ^ ∑ s ∈ S with z ∈ W s, p ^ s := fun z m => by
    obtain e | e := {s ∈ S | z ∈ W s}.eq_empty_or_nonempty
    · rw [e, sum_empty, pow_zero]; exact pow_le_one₀ (f1 z m).1 (f1 z m).2
    obtain ⟨s, q, r⟩ := exists_max_image _ id e
    refine (pow_le_pow_left₀ (f1 z m).1 ((h s (mem_filter.1 q).1).2.2 z (mem_filter.1 q).2) 2).trans ?_
    rw [← pow_mul]
    refine pow_le_pow_of_le_one c0 c1 ((sum_le_sum_of_subset (t := range (s + 1)) fun t o => mem_range_succ_iff.2 (r t o)).trans ?_)
    have := Nat.geomSum_lt hp (s := range s) (n := s) fun k => mem_range.1
    rw [sum_range_succ]
    omega
  rw [pow_mul, ← prod_pow]
  refine (pow_le_pow_left₀ (prod_nonneg fun _ _ => sq_nonneg _) (prod_le_prod₀ (fun _ _ => sq_nonneg _) a) C).trans ?_
  rw [prod_pow_eq_pow_sum, ← pow_mul]
  refine pow_le_pow_of_le_one c0 c1 ?_
  simp only [sum_filter]
  rw [sum_comm, sum_mul, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun s q => (h s q).2.1.trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (h s q).1, sum_const, smul_eq_mul]
  ring
theorem ncard_orbit_eq_relIndex_stabilizer {G Y : Type} [Group G] [MulAction G Y] (z : Y) (A : Subgroup G) : (MulAction.orbit A z).ncard = (MulAction.stabilizer G z).relIndex A := (MulAction.index_stabilizer A z).symm
theorem relIndex_le_relIndex_mul_relIndex_inf {G : Type} [Group G] (S A J : Subgroup G) [S.FiniteIndex] [J.FiniteIndex] : S.relIndex A ≤ J.relIndex A * S.relIndex (J ⊓ A) := by
  rw [mul_comm, Subgroup.relIndex_inf_mul_relIndex]
  exact Subgroup.relIndex_le_of_le_left inf_le_left Subgroup.FiniteIndex.index_ne_zero
variable {p : ℕ} [hp : Fact p.Prime]
theorem o2_rel (U : OpenSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) {ι : Type} [Fintype ι] (u : ι → PadicAlgCl p) (h : ∀ i, ∀ σ ∈ U, σ (u i) = u i) (n : U.toSubgroup.index < Fintype.card ι) :
    ∃ c : ι → ℚ_[p], ∑ i, algebraMap _ _ (c i) * u i = 0 ∧ ∃ i, c i ≠ 0 := by
  let F := IntermediateField.fixedField U.toSubgroup
  have e : Module.finrank ℚ_[p] F = U.toSubgroup.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index]
    exact congrArg _ (InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩)
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : FiniteDimensional ℚ_[p] F := .of_finrank_pos (e ▸ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  obtain ⟨c, a, b⟩ := Fintype.not_linearIndependent_iff.1 fun o : LinearIndependent ℚ_[p] fun i => (⟨u i, fun σ => h i σ σ.2⟩ : F) => n.not_ge (e ▸ o.fintype_card_le_finrank)
  exact ⟨c, by simpa [Algebra.smul_def] using congrArg F.val a, b⟩
theorem o2_int {k D : ℕ} {l y : PadicAlgCl p} {c : ℝ} (l1 : ‖l‖ < 1) (c1 : c < 1) (h : (p : ℝ)⁻¹ ≤ c * ‖l‖ ^ k) (y1 : ‖y‖ ≤ 1) {Z : Finset (PadicAlgCl p)} {a : Fin k × Fin (D + 1) → ℚ_[p]} (a0 : ∃ i, a i ≠ 0)
    (o : ∀ z ∈ Z, ‖z‖ ≤ 1 ∧ ∑ i, algebraMap _ _ (a i) * (l ^ i.1.1 * z ^ i.2.1) = 0) : ∃ (N : Fin k × Fin (D + 1) → ℕ) (e : Fin k → ℕ) (t i : _), ¬ p ∣ N (t, i) ∧ (∀ s, e s = 0 ↔ s = t) ∧
      ‖∑ s, N s * l ^ e s.1 * y ^ s.2.1‖ ≤ max (∏ z ∈ Z, ‖y - z‖) c := by
  obtain ⟨j, a0⟩ := a0
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have q0 := (inv_pos.2 p0).trans_le h
  have c0 : 0 < c := pos_of_mul_pos_left q0 (pow_nonneg (norm_nonneg _) _)
  have l0 : 0 < ‖l‖ := (norm_nonneg _).lt_of_ne fun e => by simp [← e, (j.1.pos).ne'] at q0
  have l2 := norm_pos_iff.1 l0
  have mo : ∀ s ≤ k, ‖l‖ ^ k ≤ ‖l‖ ^ s := fun s => pow_le_pow_of_le_one l0.le l1.le
  have pc : (p : ℝ)⁻¹ ≤ c := h.trans (mul_le_of_le_one_right c0.le (pow_le_one₀ l0.le l1.le))
  have s1 : ∀ x : ℚ_[p], ‖x‖ < 1 → ‖x‖ ≤ (p : ℝ)⁻¹ := fun x => by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2
  have s2 : ∀ x : ℚ_[p], ‖x‖ < p → ‖x‖ ≤ 1 := fun x => by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0).2
  obtain ⟨⟨t, i⟩, -, m⟩ := exists_max_image univ (fun s => ‖a s‖ * ‖l‖ ^ s.1.1) ⟨j, mem_univ _⟩
  have n0 : a (t, i) ≠ 0 := fun e => (m j (mem_univ _)).not_gt (by simpa [e] using mul_pos (norm_pos_iff.2 a0) (pow_pos l0 _))
  replace m : ∀ s, ‖a s / a (t, i)‖ * ‖l‖ ^ s.1.1 ≤ ‖l‖ ^ t.1 := fun s => by
    rw [norm_div, div_mul_eq_mul_div, div_le_iff₀' (norm_pos_iff.2 n0)]; exact m s (mem_univ _)
  let e : Fin k → ℕ := fun s => if s < t then 1 else s - t
  have : ∀ s : Fin k × Fin (D + 1), ∃ N : ℕ, ‖algebraMap _ _ (a s / a (t, i)) * l ^ s.1.1 / l ^ t.1 - N * l ^ e s.1‖ ≤ c := fun s => by
    have m := m s
    generalize a s / a (t, i) = b at m
    by_cases q : s.1 < t
    · refine ⟨0, ?_⟩
      rw [Nat.cast_zero, zero_mul, sub_zero, norm_div, norm_mul, norm_pow, norm_pow, norm_algebraMap', div_le_iff₀ (pow_pos l0 _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ l0.le l1.le)).trans ((s1 b ((mul_lt_iff_lt_one_left (pow_pos l0 _)).1 (m.trans_lt (pow_lt_pow_right_of_lt_one₀ l0 l1 q)))).trans
        (h.trans (mul_le_mul_of_nonneg_left (mo _ t.2.le) c0.le)))
    have b1 := s2 b (by
      by_contra! w
      have := (mul_le_mul w (mo _ s.1.2.le) (pow_pos l0 _).le (norm_nonneg _)).trans (m.trans (pow_le_one₀ l0.le l1.le))
      rw [inv_le_iff_one_le_mul₀' p0, mul_left_comm] at h
      exact (h.trans (mul_le_of_le_one_right c0.le this)).not_gt c1)
    obtain ⟨β, rfl⟩ : ∃ β : ℤ_[p], (β : ℚ_[p]) = b := ⟨⟨b, b1⟩, rfl⟩
    refine ⟨β.zmodRepr, ?_⟩
    rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ l2 (Fin.le_def.1 (not_lt.1 q)), show e s.1 = s.1 - t from if_neg q, ← sub_mul, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub]
    refine o2_mul ?_ (norm_pow_le_one_of_norm_le_one₄ l1.le _)
    rw [norm_algebraMap']
    exact (s1 _ (by have := PadicInt.norm_sub_zmodRepr_lt_one β; rwa [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at this)).trans pc
  choose N hN using this
  have e0 : ∀ s, e s = 0 ↔ s = t := fun s => by
    by_cases q : s < t
    · exact iff_of_false ((if_pos q).trans_ne one_ne_zero) q.ne
    · rw [show e s = s - t from if_neg q]; omega
  refine ⟨N, e, t, i, fun ⟨w, q⟩ => ?_, e0, ?_⟩
  · have := hN (t, i)
    rw [div_self n0, map_one, one_mul, div_self (pow_ne_zero _ l2), (e0 t).2 rfl, pow_zero, mul_one] at this
    have r : ‖(N (t, i) : PadicAlgCl p)‖ ≤ c := by
      rw [q, Nat.cast_mul]
      exact o2_mul (by rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]; exact pc) (norm_natCast_le_one _ _)
    exact c1.not_ge (by simpa using o2_add this r)
  have g := norm_sum_mul_pow_le_prod_norm_sub y1 (Z := Z) (u := fun s : Fin k × Fin (D + 1) => algebraMap _ _ (a s / a (t, i)) * l ^ s.1.1 / l ^ t.1) (e := fun s => s.2.1) (fun s => by
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_algebraMap', div_le_one (pow_pos l0 _)]; exact m s) fun z q => ⟨(o z q).1, by
      have := congrArg (· / algebraMap _ _ (a (t, i)) / l ^ t.1) (o z q).2
      simp only [sum_div, zero_div] at this
      rw [← this]
      exact sum_congr rfl fun s _ => by rw [map_div₀]; ring⟩
  have := o2_sub (g.trans (le_max_left _ c)) ((norm_sum_le_of_forall_le_of_nonneg (s := univ) c0.le fun s _ => o2_mul (hN s) (norm_pow_le_one_of_norm_le_one₄ y1 s.2.1)).trans (le_max_right _ c))
  rw [← sum_sub_distrib] at this
  simpa only [sub_mul, sub_sub_cancel] using this
end ProPGrothendieck.CurveTowers.U
