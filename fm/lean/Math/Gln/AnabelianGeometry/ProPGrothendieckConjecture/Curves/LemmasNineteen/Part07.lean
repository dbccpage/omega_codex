import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A
variable {k E : Type} [Field k] [Field E] [Algebra k E] {W W' : ValuationSubring E} {y a a' z : E} {c : k}
variable (k y) in
def regularWhereRegularSubring : Subring E := ⨅ (W : ValuationSubring E) (_ : IsPlaceTrivialOnConstants k W) (_ : y ∈ W), W.toSubring
theorem p1_R : a ∈ regularWhereRegularSubring k y ↔ ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → y ∈ W → a ∈ W := by simp [regularWhereRegularSubring, Subring.mem_iInf]
def subsetConditionOverSubfield (K : IntermediateField k E) (S : Set E) : Prop := ∃ d, ∀ g : Fin d → E, (∀ i, g i ∈ S) → ¬ LinearIndependent K g
theorem p1_D {K : IntermediateField k E} (L : IntermediateField K E) [FiniteDimensional K L] : subsetConditionOverSubfield K L := ⟨Module.finrank K L + 1, fun g m h => by
  simpa using (LinearIndependent.of_comp (v := fun i => (⟨g i, m i⟩ : L)) L.val.toLinearMap h).fintype_card_le_finrank⟩
theorem p1_inv (h : ¬ W.valuation z < 1) : z⁻¹ ∈ W := by
  rw [← W.mem_nonunits_iff, W.mem_nonunits_iff_or, not_or, not_not] at h; exact h.2
theorem inv_notMem_of_valuation_lt_one (h : W.valuation z < 1) (o : z ≠ 0) : z⁻¹ ∉ W := (W.mem_nonunits_iff_or.1 (W.mem_nonunits_iff.2 h)).resolve_left o
theorem valuation_mul_lt_one_of_mem₈ (h : W.valuation z < 1) (m : a ∈ W) : W.valuation (a * z) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 m)).trans_lt h
theorem p1_p1 {J : Type} (s : Finset J) {u : J → E} (h : ∀ i ∈ s, u i ∈ W ∧ (u i - 1) * a ∈ W) : (∏ i ∈ s, u i - 1) * a ∈ W :=
  (s.prod_induction u (fun t => t ∈ W ∧ (t - 1) * a ∈ W) (fun b d e f => ⟨mul_mem e.1 f.1, by convert add_mem (mul_mem e.1 f.2) e.2 using 1; ring⟩) ⟨one_mem _, by simp⟩ h).2
theorem p1_p0 {J : Type} (s : Finset J) {u : J → E} (h : ∀ i ∈ s, u i ∈ W) {j : J} (m : j ∈ s) (o : u j * a ∈ W) : (∏ i ∈ s, u i) * a ∈ W := by
  classical
  rw [← s.prod_erase_mul u m, mul_assoc]
  exact mul_mem (prod_mem fun i e => h i (s.mem_of_mem_erase e)) o
theorem p1_ind (ht : Transcendental k y) {J : Type} (U : J → ValuationSubring E) (g : J → E) (h : ∀ i, IsPlaceTrivialOnConstants k (U i) ∧ (U i).valuation (y - algebraMap k E c) < 1 ∧ g i ∉ U i ∧ ∀ j ≠ i, g j ∈ U i) :
    LinearIndependent k⟮y⟯ g := by
  classical
  refine linearIndependent_iff'.2 fun s f e l m => by_contra fun n => ?_
  obtain ⟨i, o, u⟩ := s.exists_max_image (fun i => (U l).valuation (f i)) ⟨l, m⟩
  have q : 0 < (U l).valuation (f i) := lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using n) (u l m)
  have f0 : (f i : E) ≠ 0 := by simpa [pos_iff_ne_zero] using q
  have w : ∀ j ∈ s, (f j : E) / f i ∈ U i := fun j r => (place_comap_adjoin_eq_of_same_residue ht (h l).1 (h i).1 (h l).2.1 (h i).2.1).le (show f j / f i ∈ _ from show (f j : E) / f i ∈ U l by
    rw [← (U l).valuation_le_one_iff, map_div₀, div_le_one₀ q]; exact u j r)
  refine (h i).2.2.1 ?_
  rw [← s.add_sum_erase _ o, add_eq_zero_iff_eq_neg] at e
  have : g i = -∑ j ∈ s.erase i, f j / f i * g j := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← neg_div, eq_div_iff f0]; rw [mul_comm]; exact e
  exact this ▸ neg_mem (sum_mem fun j r => mul_mem (w j (s.mem_of_mem_erase r)) ((h i).2.2.2 j (s.ne_of_mem_erase r)))
theorem p1_val (h : IsPlaceTrivialOnConstants k W) (l : W.valuation (y - algebraMap k E c) < 1) (m : z ∈ k⟮y⟯) (o : W.valuation z < 1) : W.valuation z ≤ W.valuation (y - algebraMap k E c) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  by_cases p0 : p = 0
  · simp [p0]
  by_cases q0 : aeval y q = 0
  · simp [q0]
  have r : 0 < W.valuation (aeval y q) := by simpa [pos_iff_ne_zero] using q0
  rw [map_div₀, div_lt_one₀ r] at o
  rw [map_div₀, div_le_iff₀ r]
  rw [FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ W y c (place_algebraMap_mem h) l p p0, FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ W y c (place_algebraMap_mem h) l q (by rintro rfl; simp at q0)] at *
  rw [← pow_succ']
  exact pow_le_pow_right_of_le_one' l.le (by_contra fun n => o.not_ge (pow_le_pow_right_of_le_one' l.le (by omega)))
theorem exists_max_valuation_lt_one_mem (h : IsPlaceTrivialOnConstants k W) (l : W.valuation (y - algebraMap k E c) < 1) {S : Set E} (d : subsetConditionOverSubfield k⟮y⟯ S) (m : y - algebraMap k E c ∈ S) :
    ∃ s ∈ S, W.valuation s < 1 ∧ ∀ a ∈ S, W.valuation a < 1 → W.valuation a ≤ W.valuation s := by
  classical
  by_contra! n
  choose! F F1 F2 F3 using n
  let u : ℕ → E := fun i => F^[i] (y - algebraMap k E c)
  have e : ∀ i, u (i + 1) = F (u i) := fun i => Function.iterate_succ_apply' _ _ _
  have a : ∀ i, u i ∈ S ∧ W.valuation (u i) < 1 := fun i => by
    induction i with
    | zero => exact ⟨m, l⟩
    | succ i j => exact e i ▸ ⟨F1 _ j.1 j.2, F2 _ j.1 j.2⟩
  have b : StrictMono fun i => W.valuation (u i) := strictMono_nat_of_lt_succ fun i => by rw [e]; exact F3 _ (a i).1 (a i).2
  have q : ∀ i, 0 < W.valuation (u (i + 1)) := fun i => zero_le.trans_lt (b i.succ_pos)
  obtain ⟨d, r⟩ := d
  refine r (fun i => u (i + 1)) (fun i => (a _).1) (linearIndependent_iff'.2 fun s f e j o => by_contra fun n => ?_)
  have w : ∀ (i j : ℕ) (f g : k⟮y⟯), i < j → W.valuation (f • u (i + 1)) = W.valuation (g • u (j + 1)) → W.valuation (f • u (i + 1)) = 0 := fun i j f g t e => by_contra fun n => by
    change W.valuation (f * _) = W.valuation (g * _) at e
    change W.valuation (f * _) ≠ 0 at n
    rw [map_mul] at n
    have : W.valuation (g / f) = W.valuation (u (i + 1)) / W.valuation (u (j + 1)) := by
      rw [map_div₀, div_eq_div_iff (left_ne_zero_of_mul n) (q j).ne', ← map_mul, ← e, map_mul, mul_comm]
    have x := p1_val h l (div_mem g.2 f.2) (by rw [this, div_lt_one₀ (q j)]; exact b (by omega))
    rw [this, div_le_iff₀ (q j)] at x
    exact (b i.succ_pos).not_ge (x.trans (mul_le_of_le_one_right' (a _).2.le))
  obtain ⟨i, t, x⟩ := s.exists_max_image (fun i => W.valuation (f i • u (i + 1))) ⟨j, o⟩
  have v : W.valuation (f i • u (i + 1)) ≠ 0 := (lt_of_lt_of_le (by simpa [pos_iff_ne_zero, n] using q j) (x j o)).ne'
  rw [← s.add_sum_erase _ t, add_eq_zero_iff_eq_neg] at e
  have := W.valuation.map_sum_lt (s := s.erase i) (f := fun i => f i • u (i + 1)) v fun j r => (x j (s.mem_of_mem_erase r)).lt_of_ne fun g =>
    (s.ne_of_mem_erase r).lt_or_gt.elim (fun t => v (g ▸ w _ _ _ _ t g)) fun t => v (w _ _ _ _ t g.symm)
  rw [← Valuation.map_neg, ← e] at this
  exact this.false
variable [IsAlgClosed k]
theorem isIntegral_iff_forall_place_mem (A : Subalgebra k E) : IsIntegral A a ↔ ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → (∀ z ∈ A, z ∈ W) → a ∈ W := by
  have := SetLike.ext_iff.1 (iInf_valuationSubring_superset (s := (A.toSubring : Set E))) a
  rw [Subring.closure_eq, Subring.mem_iInf] at this
  refine this.symm.trans ⟨fun h W _ m => h ⟨W, m⟩, fun h ⟨W, m⟩ => ?_⟩
  obtain rfl | n := eq_or_ne W ⊤
  · trivial
  exact h W (place_of_ne_top_of_isAlgClosed n fun c => m (A.algebraMap_mem c)) m
theorem p1_int : IsIntegral (Algebra.adjoin k {y}) a ↔ a ∈ regularWhereRegularSubring k y := by
  rw [isIntegral_iff_forall_place_mem, p1_R]
  refine forall₂_congr fun W h => imp_congr_left ⟨fun m => m y (Algebra.self_mem_adjoin_singleton k y), fun m z o => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at o
  obtain ⟨f, rfl⟩ := o
  exact place_aeval_mem h m f
theorem p1_con (h : ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → a ∈ W) : ∃ c, a = algebraMap k E c := by
  have : IsIntegral k a := isIntegral_trans (A := (⊥ : Subalgebra k E)) a ((isIntegral_iff_forall_place_mem ⊥).2 fun W w _ => h W w)
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
  exact ⟨c, e.symm⟩
variable [Algebra.IsAlgebraic k⟮y⟯ E]
include y in
variable (y a) in
theorem p1_arc (h : IsPlaceTrivialOnConstants k W) (l : W.valuation z < 1) : ∃ n : ℕ, ∀ m ≥ n, z ^ m * a ∈ W := by
  have zw := (W.valuation_le_one_iff _).1 l.le
  suffices ∃ n : ℕ, z ^ n * a ∈ W from this.imp fun n o m r => by rw [← Nat.sub_add_cancel r, pow_add, mul_assoc]; exact mul_mem (pow_mem zw _) o
  obtain rfl | z0 := eq_or_ne z 0
  · exact ⟨1, by simp⟩
  let A : Subring E := {
    carrier := {a | ∃ n : ℕ, z ^ n * a ∈ W}, mul_mem' := fun ⟨n, u⟩ ⟨m, v⟩ => ⟨n + m, by convert mul_mem u v using 1; ring⟩, one_mem' := ⟨0, by simp⟩, zero_mem' := ⟨0, by simp⟩,
    add_mem' := fun ⟨n, u⟩ ⟨m, v⟩ => ⟨n + m, by convert add_mem (mul_mem (pow_mem zw m) u) (mul_mem (pow_mem zw n) v) using 1; ring⟩, neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩ }
  have le : W.toSubring ≤ A := fun b m => ⟨0, by simpa using m⟩
  by_contra n
  obtain ⟨c, e⟩ := place_exists_residue y (V := W.ofLE A le) ⟨fun e => n (e.ge (ValuationSubring.mem_top a)), fun b m => le (h.2 b m)⟩ (x := z⁻¹) ⟨1, by simp [z0]⟩
  exact inv_notMem_of_valuation_lt_one l z0 (mem_place_of_valuation_sub_lt_one₃ h (W.mem_nonunits_iff.1 (ValuationSubring.nonunits_le_nonunits.2 (show W ≤ W.ofLE A le from le) ((ValuationSubring.mem_nonunits_iff _).2 e))))
variable (y a c) in
theorem p1_den : ∃ (j : ℕ) (f : k[X]), (∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → W.valuation (y - algebraMap k E c) < 1 → W.valuation (aeval y f - 1) < 1 ∧ (y - algebraMap k E c) ^ j * a ∈ W) ∧
    ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → y ∈ W → ¬ W.valuation (y - algebraMap k E c) < 1 → aeval y f * a ∈ W := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({y} : Set E)) E := isAlgebraic_adjoin_iff_top.1 inferInstance
  obtain ⟨⟨b, m⟩, b0, i⟩ := (this.1 a).exists_integral_multiple
  have i := p1_R.1 (p1_int.1 i)
  have m' := m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m'
  obtain ⟨f, rfl⟩ := m'
  obtain ⟨g, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f (by rintro rfl; exact b0 (Subtype.ext (map_zero _))) c
  generalize rootMultiplicity c f = j at e
  rw [dvd_iff_isRoot] at n
  obtain ⟨r, u⟩ := dvd_iff_isRoot.2 (show IsRoot (C (g.eval c)⁻¹ * g - 1) c by simp [inv_mul_cancel₀ n])
  have v : ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → y ∈ W → (y - algebraMap k E c) ^ j * aeval y (C (g.eval c)⁻¹ * g) * a ∈ W := fun W h o => by
    convert mul_mem (place_algebraMap_mem h (g.eval c)⁻¹) (show aeval y f * a ∈ W from i W h o) using 1
    simp [e]; ring
  generalize C (g.eval c)⁻¹ * g = g at u v
  refine ⟨j, g, fun W h l => ?_, fun W h o l => ?_⟩
  · have w : W.valuation (aeval y g - 1) < 1 := by
      rw [← map_one (aeval y : k[X] →ₐ[k] E), ← map_sub, u, mul_comm, map_mul]; exact valuation_mul_lt_one_of_mem₈ (by simpa using l) (place_aeval_mem h (mem_place_of_valuation_sub_lt_one₃ h l) r)
    have t : ¬ W.valuation (aeval y g) < 1 := fun t => by simpa using W.valuation.map_sub_lt t w
    have g0 : aeval y g ≠ 0 := fun e => t (by simp [e])
    exact ⟨w, by convert mul_mem (p1_inv t) (v W h (mem_place_of_valuation_sub_lt_one₃ h l)) using 1; field_simp⟩
  · have g0 : y - algebraMap k E c ≠ 0 := fun e => l (by simp [e])
    convert mul_mem (pow_mem (p1_inv l) j) (v W h o) using 1; rw [inv_pow]; field_simp
theorem p1_s0 (ht : Transcendental k y) (h : IsPlaceTrivialOnConstants k W) (h' : IsPlaceTrivialOnConstants k W') (m : y ∈ W) (m' : y ∈ W') (o : z ∈ W) (o' : z ∉ W') : ∃ t ∈ regularWhereRegularSubring k y, W.valuation (t - 1) < 1 ∧ W'.valuation t < 1 := by
  obtain ⟨c, l⟩ := place_exists_residue y h m
  obtain ⟨c', l'⟩ := place_exists_residue y h' m'
  obtain n | rfl := (eq_or_ne c c').symm
  · refine ⟨algebraMap k E (c - c')⁻¹ * (y - algebraMap k E c'), p1_R.2 fun U u v => mul_mem (place_algebraMap_mem u _) (sub_mem v (place_algebraMap_mem u _)), ?_, valuation_mul_lt_one_of_mem₈ l' (place_algebraMap_mem h' _)⟩
    convert valuation_mul_lt_one_of_mem₈ l (place_algebraMap_mem h (c - c')⁻¹) using 2
    have := (_root_.map_ne_zero (algebraMap k E)).2 (sub_ne_zero.2 n)
    rw [map_inv₀]; rw [map_sub] at this ⊢; field_simp; ring
  have z0 : ∀ d, z - algebraMap k E d ≠ 0 := fun d e => o' (sub_eq_zero.1 e ▸ place_algebraMap_mem h' d)
  obtain ⟨d, e⟩ : ∃ d, ∀ U : ValuationSubring E, IsPlaceTrivialOnConstants k U → U.valuation (y - algebraMap k E c) < 1 → (z - algebraMap k E d)⁻¹ ∈ U := by
    by_contra! n
    choose U u1 u2 u3 using n
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := k⟮y⟯) z)
    obtain ⟨n, r⟩ := p1_D k⟮y⟯⟮z⟯
    exact r _ (fun i => inv_mem (sub_mem (mem_adjoin_simple_self _ z) (IntermediateField.algebraMap_mem _ (algebraMap k k⟮y⟯ _))))
      ((p1_ind ht U (fun d => (z - algebraMap k E d)⁻¹) fun d => ⟨u1 d, u2 d, u3 d, fun j n => p1_inv fun t => n (place_residue_unique (u1 d) t (by_contra fun t => u3 d (p1_inv t)))⟩).comp _
        ((Fin.valEmbedding (n := n)).trans (Infinite.natEmbedding k)).injective)
  obtain ⟨j, f, u, v⟩ := p1_den y (z - algebraMap k E d)⁻¹ c
  obtain ⟨r, w⟩ := place_exists_residue y h o
  refine ⟨algebraMap k E (r - d) * (aeval y f * (z - algebraMap k E d)⁻¹), p1_R.2 fun U s t => mul_mem (place_algebraMap_mem s _) (by_cases (fun q => mul_mem (place_aeval_mem s t f) (e U s q)) (v U s t)), ?_,
    valuation_mul_lt_one_of_mem₈ (valuation_mul_lt_one_of_mem₈ (by_contra fun t => o' (by simpa using add_mem (p1_inv t) (place_algebraMap_mem h' d))) (place_aeval_mem h' m' f)) (place_algebraMap_mem h' _)⟩
  convert valuation_mul_lt_one_of_mem₈ (W.valuation.map_sub_lt (valuation_mul_lt_one_of_mem₈ (u W h l).1 (place_algebraMap_mem h (r - d))) w) (e W h l) using 2
  have := z0 d
  rw [map_sub]; field_simp; ring
variable (p : ℕ) [Fact p.Prime] [CharP k p]
include y in
variable (y a) in
theorem p1_one (h : IsPlaceTrivialOnConstants k W) (l : W.valuation (z - 1) < 1) : ∃ n : ℕ, ∀ m ≥ n, (z ^ p ^ m - 1) * a ∈ W := by
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  refine (p1_arc y a h l).imp fun n o m r => ?_
  rw [← one_pow (p ^ m), ← sub_pow_char_pow]
  exact o _ (r.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
include p in
variable (a a') in
theorem p1_sep (ht : Transcendental k y) (h : IsPlaceTrivialOnConstants k W) (h' : IsPlaceTrivialOnConstants k W') (m : y ∈ W) (m' : y ∈ W') (n : W ≠ W') : ∃ t ∈ regularWhereRegularSubring k y, (t - 1) * a ∈ W ∧ t * a' ∈ W' := by
  obtain ⟨t, r, u, v⟩ : ∃ t ∈ regularWhereRegularSubring k y, W.valuation (t - 1) < 1 ∧ W'.valuation t < 1 := by
    by_cases e : W ≤ W'
    · obtain ⟨z, o', o⟩ := SetLike.exists_of_lt (e.lt_of_ne n)
      obtain ⟨t, r, u, v⟩ := p1_s0 ht h' h m' m o' o
      exact ⟨1 - t, sub_mem (one_mem _) r, by simpa using v, by rwa [Valuation.map_sub_swap]⟩
    · obtain ⟨z, o, o'⟩ := SetLike.not_le_iff_exists.1 e
      exact p1_s0 ht h h' m m' o o'
  obtain ⟨i, f⟩ := p1_one y a p h u
  obtain ⟨j, g⟩ := p1_arc y a' h' v
  exact ⟨t ^ p ^ (i + j), pow_mem r _, f _ (by omega), g _ (le_trans (by omega) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)⟩
end ProPGrothendieck.CurveTowers.S
