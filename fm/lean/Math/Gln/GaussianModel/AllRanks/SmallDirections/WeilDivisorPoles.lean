import Gln.GaussianModel.AllRanks.SmallDirections.WeilDivisors
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame

namespace Grand.Weil

open GaussianFoundations Maass RankTwoForms.Planes Filter NumberField Real
open GaussianFoundations.Motives (Qbar)

variable {K : Type} [Field K] [NumberField K] {τ : Scale} {e : K →+* Qbar} {D E : Divisor K} {x y : τ → Qbar} {m k : τ → ℕ} {t : ℝ}

structure Poles (e : K →+* Qbar) (D : Divisor K) (x : τ → Qbar) : Prop where
  adm : Adm x
  le (v) : ∀ c > D v, ∀ᶠ i in τ.𝒰, ∃ y, e y = x i ∧ abv v y ≤ exp (c * τ.N i)

theorem abv_sum_le {β : Type*} {s : Finset β} {y : β → K} {v} {c d : ℝ} (l : s.card ≤ exp c) (h : ∀ a ∈ s, abv v (y a) ≤ exp d) :
    abv v (∑ a ∈ s, y a) ≤ exp (infty K v * c + d) := by
  rcases v with σ | 𝔭
  · grw [AbsoluteValue.sum_le, Finset.sum_le_card_nsmul _ _ _ h, nsmul_eq_mul, l]; simp [exp_add]
  · simpa using Finset.sum_induction y (abv (.inr 𝔭) · ≤ exp d) (fun _ _ a b => (ultra 𝔭 ..).trans (max_le a b)) (by simp [exp_nonneg]) h

instance : SumClosed (Poles (τ := τ) e D) where
  congr h k := ⟨h.adm.congr k, fun v c l => ((h.le v c l).and k).mono fun _ h => h.2 ▸ h.1⟩
  neg h := ⟨h.adm.neg, fun v c l => (h.le v c l).mono fun _ ⟨y, h⟩ => ⟨-y, by simpa⟩⟩
  long_sum {_ s f} p h := by
    refine ⟨SumClosed.long_sum p fun x k => (h x k).adm, fun v c l => ?_⟩
    obtain ⟨ε, z, l⟩ := exists_pos_mul_lt (sub_pos.2 l) (infty K v)
    have all (q : τ → Qbar → Prop) (k : ∀ x, Poles e D x → ∀ᶠ i in τ.𝒰, q i (x i)) : ∀ᶠ i in τ.𝒰, ∀ u ∈ s i, q i (f i u) := by
      by_contra n
      obtain ⟨x, n⟩ := Eventually.choice (r := fun i x => (∃ u ∈ s i, f i u = x) ∧ ¬q i x) (by simpa using τ.𝒰.eventually_not.2 n)
      obtain ⟨i, a, b⟩ := ((k x (h x (n.mono fun _ h => h.1))).and n).exists
      exact b.2 a
    filter_upwards [all (fun i x => ∃ y, e y = x ∧ abv v y ≤ exp ((c - infty K v * ε) * τ.N i)) fun x h => h.le v _ (by linarith), p.le_exp z] with i a b
    choose! y eq le using a
    exact ⟨_, (map_sum ..).trans (Finset.sum_congr rfl eq), (abv_sum_le b le).trans_eq (congrArg _ (by ring))⟩

noncomputable def mergeInfinitePlaces (D : Divisor K) (c : ℝ) : Spot K →₀ ℝ :=
  .single none (Module.finrank ℚ K * c) + (D.comapDomain _ Sum.inr_injective.injOn).embDomain .some

@[simp] theorem mergeInfinitePlaces_none (c) : mergeInfinitePlaces D c none = Module.finrank ℚ K * c := by simp [mergeInfinitePlaces]

@[simp] theorem mergeInfinitePlaces_some (c 𝔭) : mergeInfinitePlaces D c (some 𝔭) = D (.inr 𝔭) := by simp [mergeInfinitePlaces]

theorem abs_none_le {y : K} {c : ℝ} (h : ∀ σ, abv (.inl σ) y ≤ exp c) : Spot.abs none y ≤ exp (Module.finrank ℚ K * c) := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ (house_nonneg y) ((pi_norm_le_iff_of_nonneg (exp_nonneg c)).2 h) _

theorem adm_of_le {y : τ → K} (h : ∀ᶠ i in τ.𝒰, ∀ v, abv v (y i) ≤ exp (D v * τ.N i)) : Adm fun i => e (y i) := by
  obtain ⟨c, l⟩ := Finite.exists_le fun σ => D (.inl σ)
  refine ⟨K, _, inferInstance, e, mergeInfinitePlaces D c, h.mono fun i h => ⟨_, rfl, ?_⟩⟩
  rintro (_ | 𝔭)
  · rw [mergeInfinitePlaces_none, mul_assoc]; exact abs_none_le fun σ => by grw [h, l]
  · rw [mergeInfinitePlaces_some]; exact h (.inr 𝔭)

namespace Poles

theorem of_le {y : τ → K} (E : Divisor K) (h : ∀ᶠ i in τ.𝒰, ∀ v, abv v (y i) ≤ exp (D v * τ.N i + E v)) : Poles e D fun i => e (y i) where
  adm := adm_of_le (D := D + |E|) (h.mono fun i h v => (h v).trans (by
    simpa [add_mul] using (le_abs_self (E v)).trans (le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (τ.N_pos i)))))
  le v c l := by
    filter_upwards [h, ((Width.N τ).tendsto_cast.const_mul_atTop (sub_pos.2 l)).eventually_ge_atTop (E v)] with i h (k : _ ≤ _ * (τ.N i : ℝ))
    exact ⟨_, rfl, (h v).trans (exp_le_exp.2 (by linarith))⟩

theorem mono (h : Poles e D x) (l : D ≤ E) : Poles e E x := ⟨h.adm, fun v c k => h.le v c ((l v).trans_lt k)⟩

theorem mul (h : Poles e D x) (h' : Poles e E y) : Poles e (D + E) fun i => x i * y i := by
  refine ⟨h.adm.mul h'.adm, fun v c (l : D v + E v < c) => ?_⟩
  obtain ⟨d, a, b⟩ := exists_between (lt_sub_iff_add_lt.2 l)
  filter_upwards [h.le v d a, h'.le v (c - d) (by linarith)] with i ⟨y, a, b⟩ ⟨z, a', b'⟩
  exact ⟨y * z, by simp [a, a'], by grw [map_mul, b, b', ← exp_add, ← add_mul, add_sub_cancel]⟩

theorem const (c : K) : Poles e 0 fun _ : τ => e c := of_le (logs c) (by simp [abv_le_exp])

theorem prod {β : Type*} {s : Finset β} {D : β → Divisor K} {x : β → τ → Qbar} (h : ∀ a ∈ s, Poles e (D a) (x a)) :
    Poles e (∑ a ∈ s, D a) fun i => ∏ a ∈ s, x a i := by
  induction s using Finset.cons_induction with
  | empty => simpa using const (e := e) 1
  | cons a s _ k => rw [Finset.forall_mem_cons] at h; simpa using h.1.mul (k h.2)

theorem zpow (c : K) {m : τ → ℤ} (h : Tendsto (fun i => (m i / τ.N i : ℝ)) τ.𝒰 (nhds t)) : Poles e (t • logs c) fun i => e c ^ m i := by
  have le {v i d} (l : m i / τ.N i * logs c v ≤ d) : abv v (c ^ m i) ≤ exp (d * τ.N i) := abv_le_exp.2 fun _ => by
    rwa [logs_apply, map_zpow₀, log_zpow, ← div_le_iff₀ (mod_cast τ.N_pos i), mul_div_right_comm]
  simp only [← map_zpow₀]
  exact ⟨adm_of_le (D := (|t| + 1) • |logs c|) ((h.abs.eventually_le_const (lt_add_one _)).mono fun i h v => le (by grw [le_abs_self (_ * _), abs_mul, h]; rfl)),
    fun v d l => ((h.mul_const (logs c v)).eventually_le_const l).mono fun i h => ⟨_, rfl, le h⟩⟩

theorem pow (c : K) (h : (Width.N τ).Ratio m t) : Poles e (t • logs c) fun i => e c ^ m i := by simpa using zpow (e := e) c (m := (m ·)) h

theorem monomial {β : Type*} {s : Finset β} {c : β → K} {k : β → τ → ℕ} (p : 0 ≤ D) (l : ∀ a ∈ s, logs (c a) ≤ D) (h : (Width.N τ).Ratio m t)
    (b : ∀ᶠ i in τ.𝒰, ∑ a ∈ s, k a i ≤ m i) : Poles e (t • D) fun i => ∏ a ∈ s, e (c a) ^ k a i := by
  have le {v i d} (b : ∑ a ∈ s, k a i ≤ m i) (h : m i / τ.N i * D v ≤ d) : abv v (∏ a ∈ s, c a ^ k a i) ≤ exp (d * τ.N i) := by
    have : 0 ≤ D v := p v
    rw [div_mul_eq_mul_div, div_le_iff₀ (mod_cast τ.N_pos i)] at h
    grw [← h, ← b, exp_nat_mul, ← Finset.prod_pow_eq_pow_sum, map_prod]; simp only [map_pow]
    gcongr with a n; exact abv_le_exp.2 fun _ => l a n v
  simp only [← map_pow, ← map_prod]
  exact ⟨adm_of_le (D := (t + 1) • D) ((b.and (h.eventually_le_const (lt_add_one _))).mono fun i h v => le h.1 (mul_le_mul_of_nonneg_right h.2 (p v))),
    fun v d l => (b.and ((h.mul_const (D v)).eventually_le_const l)).mono fun i h => ⟨_, rfl, le h.1 h.2⟩⟩

theorem of_int {k : τ → ℤ} (h : ∀ c > t, ∀ᶠ i in τ.𝒰, |(k i : ℝ)| ≤ exp (c * τ.N i)) : Poles e (t • infty K) fun i => k i where
  adm := .int (h _ (lt_add_one t))
  le
    | .inl σ, c, l => (h c (by simpa using l)).mono fun i h => ⟨k i, by simpa⟩
    | .inr 𝔭, c, l => .of_forall fun i => ⟨k i, by simp, (abv_int_le ..).trans (one_le_exp (by simp at l; positivity))⟩

theorem symm (h : Poles e D x) (fin : ∀ 𝔭, D (.inr 𝔭) ≤ E (.inr 𝔭)) (inf : ∀ σ, D (.inl σ) + D (.inl (ComplexEmbedding.conjugate σ)) ≤ 2 * E (.inl σ)) :
    Poles e E x where
  adm := h.adm
  le
    | .inl σ, c, l => (lt_or_ge _ c).elim (h.le _ c) fun k => by simpa using h.le (.inl (ComplexEmbedding.conjugate σ)) c (by linarith [inf σ])
    | .inr 𝔭, c, l => h.le _ c ((fin 𝔭).trans_lt l)

end Poles

open InfinitePlace Units Units.dirichletUnitTheorem Finset in
theorem exists_units (f : (K →+* ℂ) → ℝ) (even : ∀ σ, f (ComplexEmbedding.conjugate σ) = f σ) (zero : ∑ σ, f σ = 0) :
    ∃ (s : Finset (𝓞 K)ˣ) (t : (𝓞 K)ˣ → ℝ), ⇑(∑ u ∈ s, t u • logs (u : K)) = Sum.elim f 0 := by
  classical
  have : (fun w => w.1.mult * f w.1.embedding : logSpace K) ∈ Submodule.span ℝ (Set.range fun u : (𝓞 K)ˣ => logEmbedding K (.ofMul u)) :=
    Submodule.span_mono (by rintro _ ⟨u, -, rfl⟩; exact ⟨u.toMul, rfl⟩) ((unitLattice_span_eq_top K).ge trivial)
  obtain ⟨t, h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  refine ⟨t.support, t, ?_⟩
  set Z := ∑ u ∈ t.support, t u • logs (u : K)
  have fin (𝔭) : Z (.inr 𝔭) = 0 := by
    have (u : (𝓞 K)ˣ) : abv (.inr 𝔭) (u : K) = 1 := le_antisymm (𝔭.adicAbv_coe_le_one _ u.1) (not_lt.1 (abv_lt_one.not.2 (Ideal.notMem_of_isUnit _ u.isUnit)))
    simp [Z, logs_apply, this]
  have same (σ) : Z (.inl σ) - f σ = ∑ u ∈ t.support, t u * log (InfinitePlace.mk σ u) - f (InfinitePlace.mk σ).embedding :=
    congrArg₂ _ (by simp [Z, logs_apply]) (by rcases embedding_mk_eq σ with h | h <;> simp only [h, even])
  have most (σ) (n : InfinitePlace.mk σ ≠ w₀) : Z (.inl σ) - f σ = 0 := by
    simpa [same, sub_eq_zero, Finsupp.sum, mul_left_comm (t _), ← mul_sum] using congrFun h ⟨_, n⟩
  have total : ∑ σ, (Z (.inl σ) - f σ) = 0 := by
    have : Weil.deg Z = 0 := by simp [Z]
    rw [deg_eq_sum (s := univ.disjSum ∅) (by simp [fin]), sum_disjSum] at this; simpa [zero, Module.finrank_pos.ne'] using this
  refine funext (Sum.rec (fun σ => sub_eq_zero.1 (by_contra fun n => ?_)) fin)
  refine (sum_pos' (s := univ) (f := fun ρ => (Z (.inl ρ) - f ρ) * (Z (.inl σ) - f σ)) (fun ρ _ => ?_) ⟨σ, mem_univ σ, mul_self_pos.2 n⟩).ne' (by rw [← sum_mul, total, zero_mul])
  by_cases k : InfinitePlace.mk ρ = w₀
  · rw [same, same, k, not_not.1 (mt (most σ) n)]; exact mul_self_nonneg _
  · simp [most ρ k]

variable {L : Lin} [World L] {W : AllFields τ L}

variable (W e) in
theorem exists_size (p : 0 ≤ D) {c : ℝ} (h : ∀ σ, D (.inl σ) = c) : ∃ V ≥ 0, ddeg V = Weil.deg D ∧ ∀ x, Poles e D x → W.Size V x := by
  have d : (0 : ℝ) < Module.finrank ℚ K := mod_cast Module.finrank_pos
  have : 0 ≤ c := h (Classical.arbitrary _) ▸ p _
  refine ⟨(W.wide e).divisor (mergeInfinitePlaces D c), Wide.divisor_nonneg _ ?_, ?_, fun x k => ?_⟩
  · rintro (_ | 𝔭) <;> simp; exacts [by positivity, p _]
  · rw [Wide.divisorDegree_divisor_eq_sum_mul_unit, W.unit_wide, deg_eq_sum (s := Finset.univ.disjSum D.support.toRight) (by simp),
      Finsupp.sum_of_support_subset (s := D.support.toRight.insertNone) _ (by rintro (_ | _) <;> simp) _ (by simp)]
    simp [h, Embeddings.card, div_eq_mul_inv]
  have le (v c) (l : c > D v) : ∀ᶠ i in τ.𝒰, e (Function.invFun e (x i)) = x i ∧ abv v (Function.invFun e (x i)) ≤ exp (c * τ.N i) :=
    (k.le v c l).mono fun i ⟨y, a, b⟩ => by simpa [← a, Function.leftInverse_invFun e.injective y]
  have eq := (le (.inl (Classical.arbitrary _)) _ (lt_add_one _)).mono fun _ h => h.1
  refine (AllFields.SizeOn.of_abs e (k.adm.congr (eq.mono fun _ => Eq.symm)) _ ?_).congr eq
  rintro (_ | 𝔭) - b l
  · filter_upwards [eventually_all.2 fun σ => le (.inl σ) (b / Module.finrank ℚ K) (by simpa [h, lt_div_iff₀' d] using l)] with i a
    exact (abs_none_le fun σ => (a σ).2).trans_eq (congrArg _ (by field))
  · exact (le (.inr 𝔭) b (by simpa using l)).mono fun _ h => h.2

variable (W e) in
theorem exists_unit (p : 0 ≤ D) : ∃ (u : τ → Qbar) (V : L.Div), (∀ i, u i ≠ 0) ∧ Adm u ∧ Adm (fun i => (u i)⁻¹) ∧ 0 ≤ V ∧ ddeg V = Weil.deg D ∧
    ∀ x, Poles e D x → W.Size V fun i => u i * x i := by
  let c := (∑ σ, D (.inl σ)) / Fintype.card (K →+* ℂ)
  let g (σ) := (D (.inl σ) + D (.inl (ComplexEmbedding.conjugate σ))) / 2
  have total : ∑ σ, g σ = ∑ σ, D (.inl σ) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, (ComplexEmbedding.involutive_conjugate K).bijective.sum_comp fun σ => D (.inl σ)]; simp
  obtain ⟨s, t, h⟩ := exists_units (c - g ·) (fun σ => by simp only [g, ComplexEmbedding.involutive_conjugate K σ, add_comm]) (by simp [total, c]; field)
  have lim (u) : Tendsto (fun i => (⌊t u * τ.N i⌋ / τ.N i : ℝ)) τ.𝒰 (nhds (t u)) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (by simp) (fun i => by
      have : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
      rw [dist_comm, Real.dist_eq, sub_div' this.ne', abs_div, Int.self_sub_floor, Int.abs_fract]; grw [Int.fract_lt_one]; simp) (Width.N τ).tendsto_cast.inv_tendsto_atTop
  have a := Poles.prod (s := s) fun u _ => .zpow (e := e) u (lim u)
  have b := Poles.prod (s := s) fun u _ => .zpow (e := e) (u : K)⁻¹ (lim u)
  let E := (infty K).times (Sum.elim (fun σ => g σ - D (.inl σ)) 0)
  have inf (σ) : (∑ u ∈ s, t u • logs (u : K) + (D + E)) (.inl σ) = c := by rw [Finsupp.add_apply, h]; simp [E]
  obtain ⟨V, q, d, size⟩ := exists_size e W (fun
    | .inl σ => (div_nonneg (Finset.sum_nonneg fun _ _ => p _) (Nat.cast_nonneg _)).trans (inf σ).ge
    | .inr 𝔭 => by rw [Finsupp.add_apply, h]; simpa [E] using p _) inf
  refine ⟨_, V, by simp [Finset.prod_eq_zero_iff, zpow_ne_zero], a.adm, by simpa [inv_zpow'] using b.adm, q, ?_,
    fun x k => size _ (a.mul (k.symm (by simp [E]) fun σ => by simp [E, g]; linarith))⟩
  simp [d, deg_eq_sum (D := E) (s := Finset.univ.disjSum ∅) (by simp [E]), E, total]

variable {Q : Width τ} {ι ι' : τ → Type} {κ κ' : Type} [Finite κ] [Finite κ'] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (F : RankTwoForms.Planes.Frame W Q)
  (A : Space Q ι κ) (B : Space Q ι' κ') {a : ∀ i, Matrix (ι' i) (ι i) Qbar}

theorem exists_balanced (h : Entries (Poles e D) a) (p : 0 ≤ D) : ∃ V ≥ 0, ddeg V = Weil.deg D ∧ ∃ b, Entries (W.Size V) b ∧
    (F.op A B b).ker = (F.op A B a).ker ∧ (F.op A B b).range = (F.op A B a).range := by
  classical
  obtain ⟨u, V, z, adm, inv, q, d, size⟩ := exists_unit e W p
  have le {u a} (m : Adm u) (h : Entries Adm a) : (F.op A B a).ker ≤ (F.op A B fun i => u i • a i).ker ∧ (F.op A B fun i => u i • a i).range ≤ (F.op A B a).range := by
    refine ⟨fun x k => ?_, Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, trivial, (F.op_op A A B h (.scalar m) x).trans (by simp)⟩)⟩
    have := F.op_op A B B (.scalar m) h x
    simp_all
  have s := Entries.smul_of (P := (· = u)) (P'' := W.Size V) rfl h fun _ x k => k ▸ size x
  have l := le adm (h.mono fun _ => Poles.adm)
  have k := le inv s.adm
  simp only [inv_smul_smul₀ (z _)] at k
  exact ⟨V, q, d, _, s, k.1.antisymm l.1, l.2.antisymm k.2⟩

theorem ht_ker_le (h : Entries (Poles e D) a) (p : 0 ≤ D) : ht (F.sub A ⊓ (F.op A B a).ker) ≤ Weil.deg D * rk (F.sub B) := by
  obtain ⟨V, q, d, b, s, k, -⟩ := exists_balanced F A B h p
  rw [← d, ← k]; exact F.ht_ker_le A B s q

theorem ht_range_le (h : Entries (Poles e D) a) (p : 0 ≤ D) : ht (F.op A B a).range ≤ Weil.deg D * rk (F.sub A) := by
  obtain ⟨V, q, d, b, s, -, k⟩ := exists_balanced F A B h p
  rw [← d, ← k]; exact F.ht_range_le A B s q

theorem ht_graph_le (h : Entries (Poles e D) a) (p : 0 ≤ D) : ht (F.op A B a).graph ≤ Weil.deg D * rk (F.sub A) := by
  classical
  let g := (F.op A A fun _ => 1).pair (F.op A B a)
  have adm := h.mono fun _ => Poles.adm
  have l := ht_range_le F A (A.sum B) (.fromRows (.scalar ((Poles.const 1).mono p)) h) p
  simp only [map_one, one_smul] at l
  have b := (F.bdl_hasMap_op A (A.sum B) (.fromRows .one adm)).image (Class.top _)
  rw [F.op_fromRows _ _ _ .one adm] at l b
  have n : Neutral ((F.op A A fun _ => 1).ker.prod (⊥ : L.Sub κ')) := Class.prod _ ((F.neutral_op A A .one).preimage (Class.bot _)) (Class.bot _)
  have : (F.op A B a).graph = g.range ⊔ (F.op A A fun _ => 1).ker.prod ⊥ := by
    refine le_antisymm (fun v m => ?_) (sup_le (Lin.Map.image_le_iff.2 fun x _ => by simp [g, Lin.Map.mem_graph, Acts.op_op, adm]) fun v m => ?_)
    · refine Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨fun k => v (.inl k), trivial, rfl⟩, _, ?_, add_sub_cancel ..⟩
      simp [g, ← Pi.sub_def, Acts.op_op, Lin.Map.mem_graph.1 m, Pi.zero_def]
    · simp only [Lin.Sub.mem_prod, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m
      simpa [Lin.Map.mem_graph, m] using (F.op_op A A B adm .one fun k => v (.inl k)).symm
  grw [this, ht_sup_le b n.1, n.2, add_zero, l]

end Grand.Weil
