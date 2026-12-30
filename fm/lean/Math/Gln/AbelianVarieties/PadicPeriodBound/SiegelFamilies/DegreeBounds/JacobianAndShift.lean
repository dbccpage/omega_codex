import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.DividedPowers

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
attribute [-simp] Fin.natAdd_eq_addNat
variable {A κ v : Type} [CommRing A] [Fintype κ] {n g : ℕ} {X : Dat A n g κ} {γ : v → A} {O : Set A}

structure StructureDegreeBounds (X : Dat A n g κ) (γ : v → A) (O : Set A) (m c : ℕ) (b : κ → Fin g → κ → A) : Prop where
  hb : ∀ i k l, ∑ j, b i l j * X.d (zi k) (X.u i j) = if k = l then 1 else 0
  b : ∀ i l j, b i l j ∈ deg X γ O {i} c
  u : ∀ i j (a : _ → ℕ), (∀ s, a s < 2 * m) → mon (fun s => X.d s) a (X.u i j) ∈ deg X γ O {i} c
  p : ∀ i l t (a : _ → ℕ), (∀ s, a s < 2 * m) → mon (fun s => X.d s) a (X.d t (X.ph i l)) ∈ deg X γ O {i} c
  du : ∀ i t j, X.d t (X.u i j) ∈ deg X γ O {i} c
  dp : ∀ i t l, X.d t (X.ph i l) ∈ deg X γ O {i} c
  pp : ∀ i j k, X.ph j k - X.ph i k ∈ deg X γ O {i, j} c

theorem FilteredDatumConditions.dp (h : FilteredDatumConditions X γ O) (i t l) : X.d t (X.ph i l) ∈ X.B {i} :=
  fcases (fun t => X.d t (X.ph i l) ∈ X.B {i}) (fun k => (h.rules.dph i k l).2.2)
    (fun k => by rw [(h.rules.dph i k l).1]; split_ifs <;> simp) t

theorem FilteredDatumConditions.cs (h : FilteredDatumConditions X γ O) (m : ℕ) : ∃ c b, StructureDegreeBounds X γ O m c b := by
  choose b hb _ using h.smo.1
  have hm : ∀ i a x, x ∈ X.B {i} → mon (fun s => X.d s) a x ∈ X.B {i} := fun i a x =>
    mon_mem (· ∈ X.B {i}) (fun s _ hx => (h.dB _ s hx).1) a
  obtain ⟨c1, h1⟩ := h.bd (fun w : κ × Fin g × κ => {w.1}) _ fun w => (b w.1 w.2.1 w.2.2).2
  obtain ⟨c2, h2⟩ := h.bd (fun w : κ × κ × (Fin (g + g) → Fin (2 * m)) => {w.1}) _ fun w => hm _ (fun s => w.2.2 s) _ (h.uB (Set.mem_singleton _) w.2.1)
  obtain ⟨c3, h3⟩ := h.bd (fun w : κ × Fin g × Fin (g + g) × (Fin (g + g) → Fin (2 * m)) => {w.1}) _
    fun w => hm _ (fun s => w.2.2.2 s) _ (h.dp _ w.2.2.1 w.2.1)
  obtain ⟨c4, h4⟩ := h.bd (fun w : κ × Fin (g + g) × κ => {w.1}) _ fun w => h.du _ w.2.2 w.2.1
  obtain ⟨c5, h5⟩ := h.bd (fun w : κ × Fin (g + g) × Fin g => {w.1}) _ fun w => h.dp _ w.2.1 w.2.2
  obtain ⟨c6, h6⟩ := h.bd (fun w : κ × κ × Fin g => {w.1, w.2.1}) _ fun w => h.phB _ _ w.2.2
  exact ⟨c1 + c2 + c3 + c4 + c5 + c6, fun i l j => b i l j, hb, fun i l j => GeneratorDegreeSubgroup.up (h1 (i, l, j)) (by omega),
    fun i j a ha => GeneratorDegreeSubgroup.up (h2 (i, j, fun s => ⟨a s, ha s⟩)) (by omega), fun i l t a ha => GeneratorDegreeSubgroup.up (h3 (i, l, t, fun s => ⟨a s, ha s⟩)) (by omega),
    fun i t j => GeneratorDegreeSubgroup.up (h4 (i, t, j)) (by omega), fun i t j => GeneratorDegreeSubgroup.up (h5 (i, t, j)) (by omega), fun i t j => GeneratorDegreeSubgroup.up (h6 (i, t, j)) (by omega)⟩

variable {q : ℕ} [Fact q.Prime] {Y : Amb q n g κ} {π : A →+* Y.A} {h : CompletionMapConditions X γ O Y π} {m c D E : ℕ} {b : κ → Fin g → κ → A} {s : Set κ}

theorem CompletionMapConditions.gain {r x y} (hx : x ∈ (h.lv r s).S D) (hy : y ∈ (h.lv r s).S E) (nx : ‖x‖ ≤ qi q) (ny : ‖y‖ ≤ qi q) :
    x * y ∈ (h.lv (r + 1) s).S (D + E) := by
  rcases r with _ | r
  · exact Lev.small ((norm_mul_le_of_right_le_one nx (Lev.nrm hy)).trans_eq (pow_one _).symm)
  obtain ⟨p, a, b⟩ := hx
  obtain ⟨p', a', b'⟩ := hy
  refine ⟨_, GeneratorDegreeSubgroup.mul a a', ?_⟩
  have np : ‖p‖ ≤ qi q := by simpa using ultrametric_norm_sub_le₁₀ nx (b.trans ((inv_prime_pow_antitone (k := r + 1) (m := 1) (by omega)).trans_eq (pow_one _)))
  rw [show x * y - p * p' = (x - p) * y + (y - p') * p by ring]
  exact ultrametric_norm_add_le₁₁ (nmul b ny) (nmul b' np)
theorem CompletionMapConditions.dn {r x} (hx : x ∈ (h.lv m s).S D) (hr : r ≤ m) : x ∈ (h.lv r s).S D := Lev.mono hx le_rfl le_rfl (inv_prime_pow_antitone hr) le_rfl

theorem solve (h : CompletionMapConditions X γ O Y π) (C : StructureDegreeBounds X γ O m c b) (G : Y.A →+* Y.A) (i l) (t : Fin g → Y.A) :
    t l = ∑ j, G (π (b i l j)) * ∑ k, t k * G (Y.X.d (zi k) (Y.X.u i j)) := by
  have : ∀ k, ∑ j, G (π (b i l j)) * (t k * G (Y.X.d (zi k) (Y.X.u i j))) = if k = l then t k else 0 := by
    intro k
    simp only [mul_left_comm _ (t k), ← Finset.mul_sum, ← h.u, ← h.d, ← map_mul, ← map_sum, C.hb]
    split_ifs <;> simp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [this]

theorem prod_pow_mem_degreePart {W : Lev Y.A} {t : Fin (g + g) → Y.A} (ht : ∀ l, t (zi l) ∈ W.S E) {a : Fin (g + g) → ℕ} (h0 : ∀ k, a (wi k) = 0)
    (ha : ∀ s, a s < 2 * m) : ∏ s, t s ^ a s ∈ W.S ((g + g) * (2 * m * E)) := by
  simpa using Lev.prod (W := W) Finset.univ (fun s => t s ^ a s) fun s _ => fcases (fun s => t s ^ a s ∈ W.S (2 * m * E))
    (fun k => Lev.up (Lev.pow (ht k) _) (Nat.mul_le_mul_right _ (ha _).le)) (fun k => by rw [h0, pow_zero]; exact Lev.one) s

section
variable (C : StructureDegreeBounds X γ O m c b) (hq : 2 * m ≤ q) {G G' : Amb.Hm Y Y} (hG : ∀ x, ‖G x‖ ≤ ‖x‖) {i : κ}
  (h1 : ∀ x ∈ deg X γ O {i} c, G (π x) ∈ (h.lv m s).S E) {t} (ht : Amb.Sh G G' t)
include ht h in
theorem tz {a : Fin (g + g) → ℕ} (h0 : ∀ k, a (wi k) = 0) : ∀ s, a s ≠ 0 → ‖t s‖ ≤ qi q :=
  fcases _ (fun k _ => norm_le_inv_prime_of_lt_one h.ok (ht.1.2 k)) fun k e => absurd (h0 k) e
include h hG in
theorem norm_map_derivationMonomial_le_one (a) {x : Y.A} (hx : ‖x‖ ≤ 1) : ‖G (mon (fun s => Y.X.d s) a x)‖ ≤ 1 :=
  (hG _).trans (mon_mem (‖·‖ ≤ 1) (fun s x e => ((h.ok.bd x).1 s).trans e) a hx)
include C hq hG h1 ht
theorem shift_mem_degreePart (h2 : ∀ j, G' (Y.X.u i j) ∈ (h.lv m s).S E) (r) (hr : r ≤ m) :
    ∀ l, t (zi l) ∈ (h.lv r s).S (((g + g) * (2 * m) + 3) ^ r * E) := by
  have com := h.ok.rules.1.com.1
  induction r with
  | zero => exact fun l => Lev.small ((ht.1.2 l).le.trans_eq (pow_zero _).symm)
  | succ r ih =>
    intro l
    replace ih := ih (by omega)
    have hE : E ≤ ((g + g) * (2 * m) + 3) ^ r * E := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ', mul_assoc]
    generalize ((g + g) * (2 * m) + 3) ^ r * E = E' at ih hE ⊢
    rw [solve h C G i l fun k => t (zi k)]
    refine sum_mem fun j _ => Lev.up (Lev.mul (CompletionMapConditions.dn (h1 _ (C.b i l j)) hr) (E := E' + (g + g) * (2 * m * E') + E) ?_) (by nlinarith)
    have h3 := Lev.hs (W := h.lv (r + 1) s) (E := E' + (g + g) * (2 * m * E') + E) (pow_pos qi0 _) (ht.2 (Y.X.u i j))
      (Finset.univ.image fun k => Pi.single (zi k) 1) ?_
    · rw [Finset.sum_image fun k _ k' _ e => Fin.castAdd_injective _ _ (by
        by_contra ne
        have := congrFun e (zi k)
        beta_reduce at this
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (i := zi k') (i' := zi k) ne] at this
        exact one_ne_zero this)] at h3
      have h4 := sub_mem (Lev.up (CompletionMapConditions.dn (h2 j) hr) (by omega)) h3
      rw [sub_sub_cancel] at h4
      convert h4 using 3 with k _ k
      · rw [dp_one]
      · rw [← zero_add (Pi.single _ _), mon_succ com, mon_zero]
    intro a ha
    by_cases h0 : ∀ k, a (wi k) = 0
    · refine dp_term h.ok hq (inv_prime_pow_antitone hr) (tz (h := h) ht h0) (norm_map_derivationMonomial_le_one (h := h) hG _ (norm_chartCoordinate_le_one h.ok i j)) fun hb => ⟨?_, ?_⟩
      · by_cases e : a = 0
        · simpa [e] using Lev.one
        obtain ⟨s', hs'⟩ := Function.ne_iff.1 e
        have h5 := tz (h := h) ht h0
        obtain ⟨a', rfl⟩ := split hs'
        obtain ⟨k, rfl⟩ : ∃ k, s' = zi k := fcases (fun u => (a' + Pi.single s' 1 : _ → ℕ) u ≠ 0 → ∃ k, u = zi k) (fun k _ => ⟨k, rfl⟩)
          (fun k e => absurd (h0 k) e) s' hs'
        obtain ⟨s'', hs''⟩ := Function.ne_iff.1 (show a' ≠ 0 by rintro rfl; simp at ha)
        have h6 : ∀ (a : Fin (g + g) → ℕ) u, ∏ s, t s ^ (a + Pi.single u 1 : _ → ℕ) s = t u * ∏ s, t s ^ a s := by
          intro a u
          simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
          rw [Finset.prod_eq_single u (f := fun s => t s ^ (Pi.single u 1 : _ → ℕ) s) (fun b _ e => by simp [e]) (by simp)]
          simp [mul_comm]
        rw [h6]
        refine CompletionMapConditions.gain (ih k) (prod_pow_mem_degreePart ih (fun k => by have := h0 k; rw [Pi.add_apply] at this; omega)
          fun s => by have := hb s; rw [Pi.add_apply] at this; omega) (h5 _ hs') ?_
        obtain ⟨a'', rfl⟩ := split hs''
        rw [h6]
        exact norm_mul_le_of_right_le_one (h5 _ (by simp)) ((ub h.ok.odd.2.1).prod_mem fun s _ => pow_mem ((norm_le_pi_norm t s).trans ht.1.1) _)
      · rw [← h.u, ← mon_map π h.d]
        exact CompletionMapConditions.dn (h1 _ (C.u i j a hb)) hr
    · obtain ⟨k, hk⟩ := not_forall.1 h0
      rw [mon_kill com (fun s => map_zero _) hk (h.ok.rules.1.du i j k).1]
      simp
theorem shift_mem_degreeFiltration (h2 : ∀ l, G' (Y.X.ph i l) ∈ (h.lv m s).S E) (h3 : ∀ l, G (Y.X.ph i l) = 0) {E'} (h4 : ∀ l, t (zi l) ∈ (h.lv m s).S E') (l) :
    t (wi l) ∈ (h.lv m s).S ((g + g) * (2 * m * E') + E) := by
  have com := h.ok.rules.1.com.1
  have h5 := Lev.hs (W := h.lv m s) (E := (g + g) * (2 * m * E') + E) (pow_pos qi0 _) (ht.2 (Y.X.ph i l)) {Pi.single (wi l) 1} ?_
  · rw [Finset.sum_singleton, dp_one, ← zero_add (Pi.single _ _), mon_succ com, mon_zero, (h.ok.rules.1.dph i l l).1] at h5
    simpa using sub_mem h5 (Lev.up (h2 l) (by omega))
  intro a ha
  by_cases h0 : ∀ k, a (wi k) = 0
  · refine dp_term h.ok hq le_rfl (tz (h := h) ht h0) (norm_map_derivationMonomial_le_one (h := h) hG _ (norm_phi_le_one h.ok i l)) fun hb => ⟨prod_pow_mem_degreePart h4 h0 hb, ?_⟩
    by_cases e : a = 0
    · simp [e, mon_zero, h3]
    obtain ⟨s', hs'⟩ := Function.ne_iff.1 e
    obtain ⟨a', rfl⟩ := split hs'
    rw [mon_succ com, ← h.ph, ← h.d, ← mon_map π h.d]
    exact h1 _ (C.p i l s' a' fun s => by have := hb s; rw [Pi.add_apply] at this; omega)
  · obtain ⟨k, hk⟩ := not_forall.1 h0
    by_cases e : k = l
    · subst e
      obtain ⟨a', rfl⟩ := split hk
      obtain ⟨s'', hs''⟩ := Function.ne_iff.1 (show a' ≠ 0 by rintro rfl; simp at ha)
      rw [mon_succ com, mon_kill com (fun s => map_zero _) hs'' (by simp [(h.ok.rules.1.dph i k k).1])]
      simp
    · rw [mon_kill com (fun s => map_zero _) hk (by simp [(h.ok.rules.1.dph i k l).1, e])]
      simp
end

theorem frobenius_transition_mem_degreePart {F : κ → Amb.Hm Y Y} (hF : Amb.Fr F) {a} (ha : a ∈ s) (h1 : ∀ j, F a (Y.X.u a j) ∈ (h.lv m {a}).S D) :
    ∀ i ∈ s, ∀ j, F a (Y.X.u i j) ∈ (h.lv m s).S ((m + 2) * D) := by
  intro i hi j
  have h2 : ∀ j, F a (Y.X.u a j) ∈ (h.lv m s).S D := fun j => CompletionMapConditions.sub (h1 j) (by simpa) le_rfl
  have h3 : Y.X.u i a ^ q ∈ (h.lv m s).S 0 := Lev.pow (D := 0) (CompletionMapConditions.chartCoordinate_mem_degreeFiltration hi a) q
  rw [← h.ok.rules.1.coc.2.2 i a j, map_mul, Nat.succ_mul]
  refine Lev.mul (Lev.inv (δ := qi q) (h2 i) h3 ?_ le_rfl (((hF.1 a).1.1 _).trans (norm_chartCoordinate_le_one h.ok _ _)) ?_) (h2 j)
  · rw [← one_pow q, ← familyParameter_inv_neg h.ok a i, mul_pow, ← sub_mul]
    exact norm_mul_le_of_right_le_one (norm_le_inv_prime_of_lt_one h.ok ((hF.2 a).2.2 _ (chartCoordinates_subset_chartRing h.ok _ ⟨a, trivial, i, rfl⟩))) (Lev.nrm h3)
  · rw [← map_mul, familyParameter_inv_neg h.ok, map_one]

theorem uniform_degree_bound_jacobian_shift (fx : FilteredDatumConditions X γ O) (m : ℕ) : ∃ C, ∀ q [Fact q.Prime] (Y : Amb q n g κ) π (h : CompletionMapConditions X γ O Y π), C ≤ q → ∀ (F : κ → Amb.Hm Y Y) D, Amb.Fr F →
    (∀ i, (∀ t, F i (π (γ t)) ∈ (h.lv m {i}).S D) ∧ ∀ j, F i (Y.X.u i j) ∈ (h.lv m {i}).S D) → ∀ i,
    (∀ M, Amb.Jac (F i) M → ∀ s t, M s t ∈ (h.lv m {i}).S (C * (D + 1))) ∧
    ∀ j t, Amb.Sh (F i) (F j) t → ∀ s, t s ∈ (h.lv m {i, j}).S (C * (D + 1)) := by
  obtain ⟨c, b, C⟩ := fx.cs m
  obtain ⟨K, hK⟩ : ∃ K, K = ((g + g) * (2 * m) + 3) ^ m := ⟨_, rfl⟩
  refine ⟨2 * m + (2 * c + 1) + (K + (g + g) * (2 * m * K) + 1) * ((c + 1) * (m + 2)), fun q _ Y π h hq F D hF H i => ⟨fun M hM s t => ?_, fun j t ht => ?_⟩⟩
  · have h1 : ∀ x ∈ deg X γ O {i} c, F i (π x) ∈ (h.lv m {i}).S (c * D) := fun x hx =>
      CompletionMapConditions.mapF _ (hF.1 i).1.1 (H i).1 (by rintro _ rfl; exact (H _).2) hx
    have h2 : ∀ l, M (zi l) t ∈ (h.lv m {i}).S (c * D + (D + c)) := by
      intro l
      rw [solve h C (F i) i l fun k => M (zi k) t]
      refine sum_mem fun j _ => Lev.mul (h1 _ (C.b i l j)) ?_
      have := CompletionMapConditions.der (C.du i) t ((H i).2 j)
      rw [hM, Fin.sum_univ_add] at this
      simpa [fun k => (h.ok.rules.1.du i j k).1, mul_comm] using this
    refine Lev.up (D := c * D + (c * D + (D + c))) (fcases (fun s => M s t ∈ _) (fun l => Lev.up (h2 l) (by omega)) (fun l => ?_) s)
      (le_trans (b := (2 * c + 1) * (D + 1)) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)))
    have h3 := hM (Y.X.ph i l) t
    rw [(hF.2 i).1, map_zero, Fin.sum_univ_add] at h3
    simp only [fun k => (h.ok.rules.1.dph i k l).1, apply_ite (F i), map_neg, map_one, map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, one_mul] at h3
    rw [← add_neg_eq_zero.1 h3.symm]
    refine sum_mem fun k _ => Lev.mul ?_ (h2 k)
    rw [← h.ph, ← h.d]
    exact h1 _ (C.dp i _ l)
  · have h0 : (m + 2) * D ≤ (c + 1) * ((m + 2) * D) := Nat.le_mul_of_pos_left _ (by omega)
    have h1 : ∀ a ∈ ({i, j} : Set κ), ∀ x ∈ deg X γ O {i, j} c, F a (π x) ∈ (h.lv m {i, j}).S ((c + 1) * ((m + 2) * D)) := fun a ha x hx =>
      Lev.up (CompletionMapConditions.mapF _ (hF.1 a).1.1 (fun t => CompletionMapConditions.sub ((H a).1 t) (by simpa) (by nlinarith)) (frobenius_transition_mem_degreePart hF ha (H a).2) hx) (by nlinarith)
    have h2 : ∀ x ∈ deg X γ O {i} c, F i (π x) ∈ (h.lv m {i, j}).S ((c + 1) * ((m + 2) * D)) := fun x hx =>
      h1 i (by simp) x (GeneratorDegreeSubgroup.mono hx (Set.union_subset_union_right _ (chartCoordinates_mono _ (by simp))) le_rfl le_rfl)
    have h3 := shift_mem_degreePart C (by omega) (hF.1 i).1.1 h2 ht (fun k => Lev.up (frobenius_transition_mem_degreePart hF (by simp) (H j).2 i (by simp) k) h0) m le_rfl
    have h4 := shift_mem_degreeFiltration C (by omega) (hF.1 i).1.1 h2 ht (fun l => by
      simpa [h.ph, (hF.2 j).1] using h1 j (by simp) _ (C.pp i j l)) (hF.2 i).1 h3
    rw [← hK] at h3 h4
    have h5 : (K + (g + g) * (2 * m * K) + 1) * ((c + 1) * ((m + 2) * D)) ≤
        (2 * m + (2 * c + 1) + (K + (g + g) * (2 * m * K) + 1) * ((c + 1) * (m + 2))) * (D + 1) := by
      rw [← mul_assoc (c + 1), ← mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    generalize (c + 1) * ((m + 2) * D) = E at h3 h4 h5
    exact fcases _ (fun l => Lev.up (h3 l) (le_trans (Nat.mul_le_mul_right _ (by omega)) h5)) fun l => Lev.up (h4 l) (le_trans (le_trans (Nat.le_add_left _ (K * E)) (le_of_eq (by ring))) h5)

end MumfordTateTateForms.LG.LevelRing.T
