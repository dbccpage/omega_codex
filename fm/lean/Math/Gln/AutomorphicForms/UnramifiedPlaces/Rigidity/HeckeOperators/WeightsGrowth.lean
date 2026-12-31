import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.WeightsRecurrence

open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SphericalWhittakerWeights
variable {r : ℕ}

def Bd (B K : ℝ) (u : WeightFunction₂ r) : Prop := ∀ l, ‖u l‖ ≤ B * K ^ (∑ i, l i)

lemma step_dom (ε : ℤ) (x : ℂ) (u : WeightFunction₂ r) : Dom (step ε x u) := by
  intro l hl
  simp [step, eOp, hl]
lemma Dom.ePol {u : WeightFunction₂ r} (hu : Dom u) (ε : ℤ) (L : List ℂ) : Dom (ePol ε L u) := by
  cases L with
  | nil => exact hu
  | cons x L => exact step_dom _ _ _

lemma inv_step {u : WeightFunction₂ r} (hd : Dom u) (hs : Supp (-1) u) {x : ℂ} (hx : ‖x‖ = 1) {B K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K) (hK2 : 2 * (r * 2 ^ r) ≤ K)
    (h : Bd B K (step (-1) x u)) : Bd (2 * B) K u := by
  have hK0 : 0 < K := by linarith
  have key : ∀ n : ℕ, ∀ l : Fin r → ℤ, ∑ i, l i < n → ‖u l‖ ≤ 2 * B * K ^ (∑ i, l i) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      have : ¬∀ i, 0 ≤ l i := fun h => absurd (Finset.sum_nonneg fun i _ => h i) (not_le.2 hl)
      obtain ⟨i, hi⟩ := not_forall.1 this
      rw [hs l i (by omega), norm_zero]; positivity
    | succ n ih =>
      intro l hl
      by_cases ha : Antitone l
      swap
      · rw [hd l ha, norm_zero]; positivity
      have h1 := h l
      simp only [step, Finset.sum_apply, Pi.smul_apply] at h1
      rw [Finset.sum_range_succ', eOp_zero _ _ ha, pow_zero, one_smul] at h1
      have hM : 0 ≤ 2 * B * K ^ (∑ i, l i - 1) := by positivity
      have h2 : ‖∑ k ∈ Finset.range r, (-x) ^ (k + 1) • eOp (-1) (k + 1) u l‖ ≤ r * (2 ^ r * (2 * B * K ^ (∑ i, l i - 1))) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul]))
        rw [norm_smul, norm_pow, norm_neg, hx, one_pow, one_mul, eOp, ite_eq_left ha]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * B * K ^ (∑ i, l i - 1)) fun I hI => ?_).trans ?_)
        · refine (ih _ (by rw [sum_ind _ hI]; omega)).trans ?_
          rw [sum_ind _ hI]
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hK (by omega)) (by positivity)
        · rw [nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_right ?_ hM
          exact_mod_cast Nat.choose_le_two_pow _ _
      have h3 : K ^ (∑ i, l i) = K ^ (∑ i, l i - 1) * K := by rw [← zpow_add_one₀ hK0.ne', sub_add_cancel]
      have h4 := norm_sub_le (∑ k ∈ Finset.range r, (-x) ^ (k + 1) • eOp (-1) (k + 1) u l + u l) (∑ k ∈ Finset.range r, (-x) ^ (k + 1) • eOp (-1) (k + 1) u l)
      rw [add_sub_cancel_left] at h4
      rw [h3] at h1 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hK2 hM]
  intro l
  exact key ((∑ i, l i).toNat + 1) l (by omega)

lemma inv_ePol {u : WeightFunction₂ r} (hd : Dom u) (hs : Supp (-1) u) {K : ℝ} (hK : 1 ≤ K) (hK2 : 2 * (r * 2 ^ r) ≤ K) (L : List ℂ) (hL : ∀ z ∈ L, ‖z‖ = 1) :
    ∀ B, 0 ≤ B → Bd B K (ePol (-1) L u) → Bd (2 ^ L.length * B) K u := by
  induction L with
  | nil => intro B _ h; simpa [ePol_nil] using h
  | cons x L ih =>
    intro B hB h
    have := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) _ (by positivity)
      (inv_step (hd.ePol _ L) (hs.ePol L) (hL x List.mem_cons_self) hB hK hK2 h)
    rw [List.length_cons, pow_succ, mul_assoc]; exact this

lemma bd_fst {n : ℕ} {a : List ℂ} (ha : a.length = n + 1 + 1) (hu : ∀ z ∈ a, ‖z‖ = 1) {s : WeightFunction₂ (n + 1 + 1)} (h : Schur a s) {K : ℝ} (hK : 1 ≤ K)
    (hK2 : 2 * ((n + 1 : ℕ) * 2 ^ (n + 1)) ≤ K) : Bd (2 ^ (n + 1 + 1) * ‖s 0‖) K (fst s) := by
  have := inv_ePol (fst_dom h.1) (fst_supp h.1) hK hK2 a hu ‖s 0‖ (norm_nonneg _) (by
    rw [normal_fst ha h]
    intro l
    by_cases h0 : l = 0
    · subst h0; simp
    · rw [Pi.single_eq_of_ne h0, norm_zero]; positivity)
  rwa [ha] at this

lemma Bd.hUp {u : WeightFunction₂ r} {B K : ℝ} (h : Bd B K u) (hB : 0 ≤ B) (hK : 1 ≤ K) (j : ℕ) : Bd (B * (2 ^ r * K) ^ j) K (hUp j u) := by
  intro l
  have hK0 : 0 < K := by linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * (K ^ (∑ i, l i) * K ^ j)) fun δ hδ => ?_).trans ?_)
  · split_ifs
    · refine (h _).trans_eq ?_
      rw [sum_del hδ, zpow_add₀ hK0.ne', zpow_natCast]
    · rw [norm_zero]; positivity
  · have h1 : (Finset.Nat.antidiagonalTuple r j).card ≤ (2 ^ r) ^ j := by
      have : Finset.Nat.antidiagonalTuple r j ⊆ Fintype.piFinset fun _ => Finset.range (j + 1) := by
        intro δ hδ
        rw [Finset.Nat.mem_antidiagonalTuple] at hδ
        simp only [Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, ← hδ]
        exact fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      refine (Finset.card_le_card this).trans ?_
      rw [Fintype.card_piFinset_const, Finset.card_range, ← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
    have h2 : ((Finset.Nat.antidiagonalTuple r j).card : ℝ) ≤ (2 ^ r) ^ j := by exact_mod_cast h1
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    rw [mul_pow]; ring

lemma succ_le_two_pow (e : ℕ) : ((e + 1 : ℕ) : ℝ) ≤ 2 ^ e := by exact_mod_cast Nat.lt_two_pow_self

lemma Bd.chain {u : WeightFunction₂ r} {B K : ℝ} (h : Bd B K u) (hB : 0 ≤ B) (hK : 1 ≤ K) {c : ℕ → ℂ} (hc : ∀ i, ‖c i‖ = 1) (i : ℕ) :
    ∀ e, Bd (B * (2 ^ i * (2 ^ r * K)) ^ e) K (chain c i e u) := by
  have hK0 : 0 < K := by linarith
  induction i with
  | zero =>
    intro e l
    by_cases he : e = 0
    · simpa [CuspFormRigidity.chain, he] using h l
    · simp only [CuspFormRigidity.chain, ite_eq_right he, Pi.zero_apply, norm_zero]; positivity
  | succ i ih =>
    intro e l
    simp only [CuspFormRigidity.chain, Finset.sum_apply, Pi.smul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * (2 ^ i * (2 ^ r * K)) ^ e * K ^ (∑ i, l i)) fun j hj => ?_).trans ?_)
    · rw [norm_smul, norm_pow, hc, one_pow, one_mul]
      refine ((ih (e - j)).hUp (by positivity) hK j l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have e1 : (2 ^ i * (2 ^ r * K)) ^ e = (2 ^ i * (2 ^ r * K)) ^ (e - j) * (2 ^ i * (2 ^ r * K)) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      rw [e1, ← mul_assoc B]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
    · rw [nsmul_eq_mul, Finset.card_range]
      refine (mul_le_mul_of_nonneg_right (succ_le_two_pow e) (by positivity)).trans_eq ?_
      rw [pow_succ' 2 i, mul_assoc 2, mul_pow 2]; ring

lemma chain_smul (b : ℕ → ℂ) (x : ℂ) (s : WeightFunction₂ r) (i : ℕ) : ∀ e, chain b i e (x • s) = x • chain b i e s := by
  induction i with
  | zero => intro e; by_cases h : e = 0 <;> simp [chain, h]
  | succ i ih => intro e; simp only [chain, ih, hUp_smul, Finset.smul_sum, smul_comm x]

lemma schur_comb {a : List ℂ} {s s' : WeightFunction₂ r} (h : Schur a s) (h' : Schur a s') (x y : ℂ) : Schur a (x • s + y • s') := by
  refine ⟨fun l hl => by simp [h.1 l hl, h'.1 l hl], fun i hi => ?_⟩
  rw [smul_add, smul_comm _ x, smul_comm _ y, ← h.2 i hi, ← h'.2 i hi]
  funext l
  by_cases hl : Antitone l <;> simp [eOp, hl, Finset.sum_add_distrib, Finset.mul_sum]

lemma eq_single {j : ℕ} {δ : Fin r → ℕ} (h : δ ∈ Finset.Nat.antidiagonalTuple r j) (p : Fin r) (h0 : ∀ i, i ≠ p → δ i = 0) : δ = Pi.single p j := by
  rw [Finset.Nat.mem_antidiagonalTuple, Finset.sum_eq_single p (fun i _ hi => h0 i hi) (by simp)] at h
  funext i
  by_cases e : i = p
  · subst e; simp [h]
  · simp [e, h0 i e]
lemma single_mem (j : ℕ) (p : Fin r) : (Pi.single p j : Fin r → ℕ) ∈ Finset.Nat.antidiagonalTuple r j := by
  simp [Finset.Nat.mem_antidiagonalTuple]
lemma cast_single (j : ℕ) (p : Fin r) : (fun i => ((Pi.single p j : Fin r → ℕ) i : ℤ)) = Pi.single p (j : ℤ) := by
  funext i; by_cases e : i = p
  · subst e; simp
  · simp [e]

lemma hUp_at_zero {n : ℕ} (j : ℕ) (u : WeightFunction₂ (n + 1)) : hUp j u 0 = u (Pi.single 0 j) := by
  rw [hUp, Finset.sum_eq_single (Pi.single 0 j)]
  · rw [ite_eq_left, cast_single, zero_add]
    rw [strip_iff (fun i => by simp)]
    intro k; simp
  · intro δ h hne
    refine ite_eq_right fun hs => hne (eq_single h 0 fun i hi => ?_)
    have := hs.2 0 i (Fin.pos_iff_ne_zero.2 hi)
    simpa using this
  · exact fun h => absurd (single_mem _ _) h
lemma hUp_zero {u : WeightFunction₂ r} (hu : Dom u) : hUp 0 u = u := by
  funext l
  have e : (l + fun i => ((0 : Fin r → ℕ) i : ℤ)) = l := by funext i; simp
  rw [hUp, Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton, e]
  split_ifs with h
  · rfl
  · exact (hu l fun ha => h ⟨le_rfl, fun i j hij => ha hij.le⟩).symm
lemma chain_zero {u : WeightFunction₂ r} (hu : Dom u) (c : ℕ → ℂ) (i : ℕ) : chain c i 0 u = u := by
  induction i with
  | zero => simp [chain]
  | succ i ih => simp [chain, ih, hUp_zero hu]
lemma chain_one {n : ℕ} {u : WeightFunction₂ (n + 1)} (hu : Dom u) (c : ℕ → ℂ) (i : ℕ) : chain c i 1 u 0 = (∑ k ∈ Finset.range i, c k) * u (Pi.single 0 1) := by
  induction i with
  | zero => simp [chain]
  | succ i ih => simp [chain, Finset.sum_range_succ, hUp_at_zero, ih, chain_zero hu, add_mul]
lemma eOp_one (ε : ℤ) (u : WeightFunction₂ r) {l} (h : Antitone l) : eOp ε 1 u l = ∑ i, u (l + Pi.single i ε) := by
  simp only [eOp, ite_eq_left h, Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2; funext j; simp [Pi.single_apply]
lemma fst_one {n : ℕ} {a : List ℂ} {s : WeightFunction₂ (n + 1 + 1)} (h : Schur a s) : fst s (Pi.single 0 1) = a.sum * s 0 := by
  have h1 := congrFun (h.2 1 (by omega)) 0
  rw [eOp_one _ _ (l := 0) antitone_const, Finset.sum_eq_single 0] at h1
  · have e : (a : Multiset ℂ).esymm 1 = a.sum := by
      rw [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]; simp
    rw [e, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1, fst]
    congr 1; funext k
    induction k using Fin.lastCases with
    | last => simp
    | cast k => simp [Pi.single_apply]
  · intro i _ hi
    refine h.1 _ fun ha => ?_
    have := ha (Fin.zero_le i)
    simp [hi.symm] at this
  · simp

lemma unram : St_wUnram := by
  intro r hr
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  obtain ⟨K, hK, hK2⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * ((n + 1 : ℕ) * 2 ^ (n + 1)) ≤ K := ⟨_, le_max_left _ _, le_max_right _ _⟩
  set M : ℝ := 2 ^ (n + 1 + 1) * (2 ^ (n + 1) * K) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 ^ (n + 1 + 1) * M + (n + 1 + 1 : ℕ) * (n + 1 + 1 : ℕ), fun a c ha hu hc => ?_⟩
  have red : ∀ ρ > (1 : ℝ), ∀ (s : WeightFunction₂ (n + 1 + 1)) (e : ℕ), (ρ : ℂ) ^ e * chain c (n + 1 + 1) e (first ρ s) 0 = chain c (n + 1 + 1) e (fst s) 0 := by
    intro ρ hρ s e
    have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ρ ≠ 0)
    rw [first_eq, chain_tw (inv_ne_zero h0)]
    simp [tw, h0]
  have van : ∀ s : WeightFunction₂ (n + 1 + 1), Schur a s → s 0 = 0 → fst s = 0 := by
    intro s hs h0
    funext l
    simpa [h0] using bd_fst ha hu hs hK hK2 l
  by_cases hex : ∃ s : WeightFunction₂ (n + 1 + 1), Schur a s ∧ s 0 = 1
  · obtain ⟨s₀, hs₀, h1⟩ := hex
    have hd := fst_dom hs₀.1
    refine ⟨fun e => chain c (n + 1 + 1) e (fst s₀) 0, by simp only [chain_zero hd, fst_zero, h1], by simp only [chain_one hd, fst_one hs₀, h1, mul_one],
      fun e => ?_, fun ρ hρ s hs e => ?_⟩
    · by_cases he : e = 0
      · simp [he, chain_zero hd, fst_zero, h1]
      · have := (bd_fst ha hu hs₀ hK hK2).chain (by positivity) hK hc (n + 1 + 1) e 0
        simp only [h1, norm_one, mul_one, Pi.zero_apply, Finset.sum_const_zero, zpow_zero, ← hM] at this
        refine this.trans (le_trans ?_ (pow_le_pow_left₀ (a := 2 ^ (n + 1 + 1) * M) (by positivity) (le_add_of_nonneg_right (by positivity)) e))
        rw [mul_pow _ M]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ one_le_two) he) (by positivity)
    · have h2 := van _ (schur_comb hs hs₀ 1 (-s 0)) (by simp [h1])
      have h3 : fst s = s 0 • fst s₀ := by
        funext l
        have := congrFun h2 l
        simp only [fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        linear_combination this
      rw [red ρ hρ, h3, chain_smul]; simp [mul_comm]
  · refine ⟨fun e => ((∑ i ∈ Finset.range (n + 1 + 1), c i) * a.sum) ^ e, pow_zero _, pow_one _, fun e => ?_, fun ρ hρ s hs e => ?_⟩
    · rw [norm_pow, norm_mul]
      refine pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_of_le (by positivity) (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))) e
      · exact (norm_sum_le _ _).trans (by simp [hc])
      · rw [← ha]
        clear ha red van hex
        induction a with
        | nil => simp
        | cons x L ih =>
          have h1 := ih fun z hz => hu z (List.mem_cons_of_mem _ hz)
          have h2 := hu x List.mem_cons_self
          have h3 := norm_add_le x L.sum
          rw [List.sum_cons, List.length_cons]; push_cast; linarith
    · have h0 : s 0 = 0 := by
        by_contra h
        exact hex ⟨_, schur_comb hs hs (s 0)⁻¹ 0, by simp [h]⟩
      rw [red ρ hρ, van s hs h0, h0, ← zero_smul ℂ (0 : WeightFunction₂ (n + 1)), chain_smul]; simp

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SphericalWhittakerWeights
