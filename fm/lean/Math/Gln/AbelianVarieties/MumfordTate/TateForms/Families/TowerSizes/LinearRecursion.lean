import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Defs

noncomputable section
namespace MumfordTateTateForms.LG

namespace LinearRecursionBound
variable {S : Type} [CommRing S] {V : Type} {g : ℕ}

inductive Rep (w : V → S) (T : (Fin g →₀ ℕ) → S) (j a : ℕ) : ℕ → S → Prop
  | zero : Rep w T j a 0 0
  | term (c : ℤ) (s : Multiset V) (β : Fin g →₀ ℕ) {N : ℕ} {f : S} : Multiset.card s ≤ j → β.degree ≤ a →
      Rep w T j a N f → Rep w T j a (c.natAbs + N) (c • ((s.map w).prod * T β) + f)
  | mono {N N' : ℕ} {f : S} : Rep w T j a N f → N ≤ N' → Rep w T j a N' f

variable {w : V → S} {T : (Fin g →₀ ℕ) → S}

theorem Rep.wid {j a j' a' N : ℕ} {f : S} (h : Rep w T j a N f) (hj : j ≤ j') (ha : a ≤ a') :
    Rep w T j' a' N f := by
  induction h with
  | zero => exact .zero
  | @term c s β N f hs hβ _ ih => exact .term c s β (hs.trans hj) (hβ.trans ha) ih
  | @mono N N' f _ hN ih => exact .mono ih hN

theorem Rep.add {j a N N' : ℕ} {f f' : S} (h : Rep w T j a N f) (h' : Rep w T j a N' f') :
    Rep w T j a (N + N') (f + f') := by
  induction h with
  | zero => simpa using h'
  | @term c s β N f hs hβ _ ih => simpa only [add_assoc] using Rep.term c s β hs hβ ih
  | @mono N₀ N₁ f _ hN ih => exact .mono ih (by omega)

theorem Rep.zsmul {j a N : ℕ} {f : S} (h : Rep w T j a N f) (n : ℤ) : Rep w T j a (n.natAbs * N) (n • f) := by
  induction h with
  | zero => rw [mul_zero, smul_zero]; exact .zero
  | @term c s β N f hs hβ _ ih =>
    rw [mul_add, smul_add, smul_smul, ← Int.natAbs_mul]
    exact .term _ s β hs hβ ih
  | @mono N N' f _ hN ih => exact .mono ih (Nat.mul_le_mul_left _ hN)

theorem Rep.mul_mon {j a N : ℕ} {f : S} (h : Rep w T j a N f) (s' : Multiset V) :
    Rep w T (j + Multiset.card s') a N ((s'.map w).prod * f) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | @term c s β N f hs hβ _ ih =>
    rw [mul_add, mul_smul_comm, ← mul_assoc, ← Multiset.prod_add, ← Multiset.map_add]
    exact .term c (s' + s) β (by rw [Multiset.card_add]; omega) hβ ih
  | @mono N N' f _ hN ih => exact .mono ih hN

theorem Rep.mul_w {j a N : ℕ} {f : S} (h : Rep w T j a N f) (v : V) : Rep w T (j + 1) a N (w v * f) := by
  simpa using h.mul_mon {v}

theorem Rep.one (s : Multiset V) (β : Fin g →₀ ℕ) {j a : ℕ} (hs : Multiset.card s ≤ j) (hβ : β.degree ≤ a) :
    Rep w T j a 1 ((s.map w).prod * T β) := by
  simpa using Rep.term (w := w) (T := T) 1 s β hs hβ .zero

theorem Rep.val (β : Fin g →₀ ℕ) {j a : ℕ} (hβ : β.degree ≤ a) : Rep w T j a 1 (T β) := by
  simpa using Rep.one (w := w) (T := T) (0 : Multiset V) β (j := j) (by simp) hβ

theorem Rep.fsum {ι : Type} (A : Finset ι) (N : ι → ℕ) (F : ι → S) {j a : ℕ}
    (h : ∀ i ∈ A, Rep w T j a (N i) (F i)) : Rep w T j a (∑ i ∈ A, N i) (∑ i ∈ A, F i) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i A)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem mon_eq (μ : V →₀ ℕ) : (μ.prod fun v e => w v ^ e) = ((Finsupp.toMultiset μ).map w).prod := by
  classical
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem Rep.aeval_mul {j a N : ℕ} {f : S} (h : Rep w T j a N f) (Q : MvPolynomial V ℤ) {D M : ℕ}
    (hD : Q.totalDegree ≤ D) (hM : l1 Q ≤ M) : Rep w T (j + D) a (M * N) (MvPolynomial.aeval w Q * f) := by
  classical
  have hsum : ∑ μ ∈ Q.support, (Q.coeff μ).natAbs ≤ M := by
    have : ((∑ μ ∈ Q.support, (Q.coeff μ).natAbs : ℕ) : ℤ) ≤ M := by
      rw [Nat.cast_sum]; simp only [Int.natCast_natAbs]; exact hM
    exact_mod_cast this
  rw [Q.as_sum, map_sum, Finset.sum_mul]
  refine .mono (Rep.fsum _ (fun μ => (Q.coeff μ).natAbs * N) _ fun μ hμ => ?_) ?_
  · have hc : Multiset.card (Finsupp.toMultiset μ) ≤ D :=
      ((Finsupp.card_toMultiset μ).trans_le (MvPolynomial.le_totalDegree hμ)).trans hD
    have := ((h.mul_mon (Finsupp.toMultiset μ)).zsmul (Q.coeff μ)).wid (j' := j + D) (by omega) le_rfl
    rw [MvPolynomial.aeval_monomial, mon_eq, algebraMap_int_eq, eq_intCast, mul_assoc, ← zsmul_eq_mul]
    exact this
  · rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hsum

theorem der_mon (δ' : S → S) (hδ : ∀ f f', δ' (f + f') = δ' f + δ' f' ∧ δ' (f * f') = δ' f * f' + f * δ' f')
    (P : V → MvPolynomial V ℤ) {D M : ℕ} (hD : ∀ v, (P v).totalDegree ≤ D) (hM : ∀ v, l1 (P v) ≤ M)
    (hw : ∀ v, δ' (w v) = MvPolynomial.aeval w (P v)) (β : Fin g →₀ ℕ) {a : ℕ} (hβ : β.degree ≤ a)
    (s : Multiset V) :
    Rep w T (Multiset.card s + D) a (Multiset.card s * M) (δ' (s.map w).prod * T β) := by
  have h1 : δ' 1 = 0 := by
    have := (hδ 1 1).2
    simp only [mul_one, one_mul] at this
    linear_combination -this
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, h1, zero_mul, Multiset.card_zero, zero_mul]; exact .zero
  | @cons v s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, (hδ _ _).2, hw, add_mul, Multiset.card_cons]
    refine .mono ?_ (Nat.le_of_eq (by ring) : M * 1 + Multiset.card s * M ≤ (Multiset.card s + 1) * M)
    have e1 := (Rep.one (w := w) (T := T) s β le_rfl hβ).aeval_mul (P v) (hD v) (hM v)
    have e2 := ih.mul_w v
    have := (e1.wid (j' := Multiset.card s + 1 + D) (by omega) le_rfl).add
      (e2.wid (j' := Multiset.card s + 1 + D) (by omega) le_rfl)
    simpa only [mul_assoc] using this

theorem coord_le (β : Fin g →₀ ℕ) (i : Fin g) : β i ≤ β.degree := by
  rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem Rep.dT (δ' : S → S) (c0 : V) (c1 c2 c3 : Fin g × Fin g → V)
    (hT : ∀ α, δ' (T α) = w c0 * T α + ∑ s, (w (c1 s) * sh s.1 (sh s.2 T) α +
        w (c2 s) * (α s.2 : ℕ) * T (α - Finsupp.single s.2 1 + Finsupp.single s.1 1) +
        w (c3 s) * (α s.1 * (α - Finsupp.single s.1 1 : Fin g →₀ ℕ) s.2 : ℕ) * T (α - Finsupp.single s.1 1 - Finsupp.single s.2 1)))
    (β : Fin g →₀ ℕ) {a : ℕ} (hβ : β.degree ≤ a) :
    Rep w T 1 (a + 2) (1 + g * g * (1 + a + a * a)) (δ' (T β)) := by
  have hn : ∀ (n : ℕ) (v : V) (γ : Fin g →₀ ℕ), γ.degree ≤ a + 2 →
      Rep w T 1 (a + 2) n (w v * (n : S) * T γ) := by
    intro n v γ hγ
    have e : w v * (n : S) * T γ = (n : ℤ) • (w v * T γ) := by rw [zsmul_eq_mul, Int.cast_natCast]; ring
    rw [e]
    exact .mono (((Rep.val (w := w) (j := 0) γ hγ).mul_w v).zsmul (n : ℤ)) (by simp)
  have hS : ∑ s : Fin g × Fin g, (1 + β s.2 + β s.1 * (β - Finsupp.single s.1 1 : Fin g →₀ ℕ) s.2) ≤
      g * g * (1 + a + a * a) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (1 + a + a * a) fun s _ => ?_) ?_
    · have h1 := (coord_le β s.2).trans hβ
      have h2 := (coord_le β s.1).trans hβ
      have h3 : (β - Finsupp.single s.1 1 : Fin g →₀ ℕ) s.2 ≤ a := by rw [Finsupp.tsub_apply]; omega
      have h4 := Nat.mul_le_mul h2 h3
      omega
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  rw [hT β]
  refine .mono (((Rep.val (w := w) (j := 0) β (by omega)).mul_w c0).add
    (Rep.fsum _ (fun s => 1 + β s.2 + β s.1 * (β - Finsupp.single s.1 1 : Fin g →₀ ℕ) s.2) _ fun s _ => ?_)) (by omega)
  have d1 : (β - Finsupp.single s.2 1).degree ≤ β.degree := Finsupp.degree_mono tsub_le_self
  have d2 : (β - Finsupp.single s.1 1 - Finsupp.single s.2 1).degree ≤ β.degree :=
    Finsupp.degree_mono (tsub_le_self.trans tsub_le_self)
  exact (((Rep.val (w := w) (j := 0) (β + Finsupp.single s.1 1 + Finsupp.single s.2 1)
    (by simp only [map_add, Finsupp.degree_single]; omega)).mul_w (c1 s)).add
    (hn _ (c2 s) _ (by simp only [map_add, Finsupp.degree_single]; omega))).add (hn _ (c3 s) _ (by omega))

theorem Rep.der (δ' : S → S) (hδ : ∀ f f', δ' (f + f') = δ' f + δ' f' ∧ δ' (f * f') = δ' f * f' + f * δ' f')
    (P : V → MvPolynomial V ℤ) {D M : ℕ} (hD : ∀ v, (P v).totalDegree ≤ D) (hM : ∀ v, l1 (P v) ≤ M)
    (hw : ∀ v, δ' (w v) = MvPolynomial.aeval w (P v)) (c0 : V) (c1 c2 c3 : Fin g × Fin g → V)
    (hT : ∀ α, δ' (T α) = w c0 * T α + ∑ s, (w (c1 s) * sh s.1 (sh s.2 T) α +
        w (c2 s) * (α s.2 : ℕ) * T (α - Finsupp.single s.2 1 + Finsupp.single s.1 1) +
        w (c3 s) * (α s.1 * (α - Finsupp.single s.1 1 : Fin g →₀ ℕ) s.2 : ℕ) * T (α - Finsupp.single s.1 1 - Finsupp.single s.2 1)))
    {c : ℕ} (hc1 : D + 1 ≤ c) (hc2 : M + g * g + 1 ≤ c) {j a N : ℕ} {f : S} (h : Rep w T j a N f) :
    Rep w T (j + c) (a + 2) (N * (c * (j + a + 1) ^ 2)) (δ' f) := by
  have h0 : δ' 0 = 0 := by
    have := (hδ 0 0).1
    simp only [add_zero] at this
    linear_combination -this
  let δh : S →+ S := AddMonoidHom.mk' δ' fun x y => (hδ x y).1
  have hsm : ∀ (n : ℤ) (x : S), δ' (n • x) = n • δ' x := fun n x => map_zsmul δh n x
  induction h with
  | zero => rw [h0, zero_mul]; exact .zero
  | @term c₀ s β N f hs hβ _ ih =>
    rw [(hδ _ _).1, hsm, (hδ _ _).2]
    have e1 := der_mon (T := T) δ' hδ P hD hM hw β hβ s
    have e2 := (Rep.dT δ' c0 c1 c2 c3 hT β hβ).mul_mon s
    have e := ((e1.wid (j' := j + c) (a' := a + 2) (by omega) (by omega)).add
      (e2.wid (j' := j + c) (a' := a + 2) (by omega) le_rfl)).zsmul c₀
    refine .mono (e.add ih) ?_
    have hjX : j ≤ (j + a + 1) ^ 2 := by nlinarith
    have haX : 1 + a + a * a ≤ (j + a + 1) ^ 2 := by nlinarith
    have k1 : Multiset.card s * M ≤ (j + a + 1) ^ 2 * M := Nat.mul_le_mul_right _ (hs.trans hjX)
    have k2 : g * g * (1 + a + a * a) ≤ g * g * (j + a + 1) ^ 2 := Nat.mul_le_mul_left _ haX
    have k3 : (M + g * g + 1) * (j + a + 1) ^ 2 ≤ c * (j + a + 1) ^ 2 := Nat.mul_le_mul_right _ hc2
    have hX : Multiset.card s * M + (1 + g * g * (1 + a + a * a)) ≤ c * (j + a + 1) ^ 2 := by
      nlinarith [k1, k2, k3, haX]
    have := Nat.mul_le_mul_left c₀.natAbs hX
    rw [add_mul]; omega
  | @mono N N' f _ hN ih => exact .mono ih (Nat.mul_le_mul_right _ hN)

theorem Rep.iter {I : Type} (δ : I → S → S) (c : ℕ)
    (hder : ∀ k j a N f, Rep w T j a N f → Rep w T (j + c) (a + 2) (N * (c * (j + a + 1) ^ 2)) (δ k f))
    {j a N : ℕ} {f : S} (h : Rep w T j a N f) (b : ℕ) : ∀ L : List I, L.length ≤ b →
    Rep w T (j + c * L.length) (a + 2 * L.length) (N * (c * (j + a + (c + 2) * b + 1) ^ 2) ^ L.length)
      (L.foldr δ f) := by
  intro L
  induction L with
  | nil => intro _; simpa using h
  | cons k L ih =>
    intro hL
    simp only [List.length_cons] at hL ⊢
    have := hder k _ _ _ _ (ih (by omega))
    rw [List.foldr_cons]
    refine .mono (this.wid (Nat.le_of_eq (by ring)) (by omega)) ?_
    rw [pow_succ _ L.length, ← mul_assoc N]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ 2))
    have := Nat.mul_le_mul_left c (show L.length ≤ b by omega)
    rw [add_mul]; omega

theorem sz_prod {Z : ℕ → S → Prop} (hZ : IsSz Z) {t : ℕ} (hw : ∀ v, Z t (w v)) (s : Multiset V) :
    Z (t * Multiset.card s) (s.map w).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hZ.one
  | @cons v s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_add_one, add_comm]
    exact hZ.mul (hw v) ih

theorem Rep.fin {P0 : S → Prop} {j a N : ℕ} {f : S} (h : Rep w T j a N f)
    (hP : ∀ (s : Multiset V) (β : Fin g →₀ ℕ), Multiset.card s ≤ j → β.degree ≤ a → P0 ((s.map w).prod * T β)) :
    ∃ (n : ℕ) (c : Fin n → ℤ) (x : Fin n → S), (∀ i, P0 (x i)) ∧ ∑ i, |c i| ≤ N ∧ f = ∑ i, c i • x i := by
  induction h with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, by simp⟩
  | @term c₀ s β N f hs hβ _ ih =>
    obtain ⟨n, c, x, hx, hc, rfl⟩ := ih
    refine ⟨n + 1, Fin.cons c₀ c, Fin.cons ((s.map w).prod * T β) x, fun i => ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP s β hs hβ
      · simpa using hx i
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; push_cast [Int.natCast_natAbs]; linarith
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  | @mono N N' f _ hN ih =>
    obtain ⟨n, c, x, hx, hc, rfl⟩ := ih
    exact ⟨n, c, x, hx, hc.trans (by exact_mod_cast hN), rfl⟩

theorem Rep.sz {Z : ℕ → S → Prop} (hZ : IsSz Z) {t : ℕ} (hw : ∀ v, Z t (w v))
    (hT : ∀ β : Fin g →₀ ℕ, Z (t * (β.degree + 1) * Nat.log 2 (β.degree + 2)) (T β))
    {j a N : ℕ} {f : S} (h : Rep w T j a N f) {k : ℕ} (hk : N ≤ 2 ^ k) :
    Z (t * j + t * (a + 1) * Nat.log 2 (a + 2) + k) f := by
  obtain ⟨n, c, x, hx, hc, rfl⟩ := h.fin (P0 := Z (t * j + t * (a + 1) * Nat.log 2 (a + 2)))
    fun s β hs hβ => hZ.mono (hZ.mul (sz_prod hZ hw s) (hT β))
      (Nat.add_le_add (Nat.mul_le_mul_left t hs)
        (Nat.mul_le_mul (Nat.mul_le_mul_left t (by omega)) (Nat.log_mono_right (by omega))))
  exact hZ.sum Finset.univ c x _ k (fun i _ => hx i) (hc.trans (by exact_mod_cast hk))

theorem arith (a b t c e : ℕ) (ht : 1 ≤ t) :
    t * (0 + c * b) + t * (a + 2 * b + 1) * Nat.log 2 (a + 2 * b + 2) + b * (e + 2 * Nat.log 2 (a + b + 2) + 2) ≤
      (c + e + 50) * t * (a + 1) * Nat.log 2 (a + 2) + (c + e + 50) * t * b * Nat.log 2 (b + 2) := by
  have l2 : ∀ m, Nat.log 2 (2 * (m + 1)) ≤ 2 * Nat.log 2 (m + 2) := by
    intro m
    have h1 : Nat.log 2 ((m + 1) * 2) = Nat.log 2 (m + 1) + 1 := Nat.log_mul_base (by norm_num) (by omega)
    have h2 : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + 2) := Nat.log_mono_right (by omega)
    have h3 : 0 < Nat.log 2 (m + 2) := Nat.log_pos (by norm_num) (by omega)
    rw [mul_comm, h1]; omega
  have la : 1 ≤ Nat.log 2 (a + 2) := Nat.log_pos (by norm_num) (by omega)
  have lb : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
  obtain ⟨E, hE⟩ : ∃ E, E = (a + 1) * Nat.log 2 (a + 2) + b * Nat.log 2 (b + 2) := ⟨_, rfl⟩
  have F1 : b ≤ E := by
    have := Nat.mul_le_mul_left b lb
    rw [hE]; omega
  have hA : Nat.log 2 (a + 2) ≤ (a + 1) * Nat.log 2 (a + 2) := by
    have := Nat.mul_le_mul_right (Nat.log 2 (a + 2)) (show 1 ≤ a + 1 by omega)
    omega
  have F2 : 1 ≤ E := by rw [hE]; omega
  have hbE : b * Nat.log 2 (b + 2) ≤ E := by rw [hE]; omega
  have hlbE : Nat.log 2 (b + 2) ≤ E := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · have : Nat.log 2 (b + 2) ≤ Nat.log 2 (a + 2) := Nat.log_mono_right (by omega)
      rw [hE]; omega
    · have := Nat.mul_le_mul_right (Nat.log 2 (b + 2)) (show 1 ≤ b by omega)
      omega
  have F3 : (a + b + 1) * Nat.log 2 (a + b + 2) ≤ 8 * E := by
    rcases le_total a b with hab | hab
    · have hl : Nat.log 2 (a + b + 2) ≤ 2 * Nat.log 2 (b + 2) :=
        (Nat.log_mono_right (by omega)).trans (l2 b)
      have hm : (a + b + 1) * Nat.log 2 (a + b + 2) ≤ (2 * b + 1) * (2 * Nat.log 2 (b + 2)) :=
        Nat.mul_le_mul (by omega) hl
      nlinarith [hm, hbE, hlbE]
    · have hl : Nat.log 2 (a + b + 2) ≤ 2 * Nat.log 2 (a + 2) :=
        (Nat.log_mono_right (by omega)).trans (l2 a)
      have hm : (a + b + 1) * Nat.log 2 (a + b + 2) ≤ 2 * (a + 1) * (2 * Nat.log 2 (a + 2)) :=
        Nat.mul_le_mul (by omega) hl
      have : (a + 1) * Nat.log 2 (a + 2) ≤ E := by rw [hE]; omega
      nlinarith [hm, this]
  have F4 : (a + 2 * b + 1) * Nat.log 2 (a + 2 * b + 2) ≤ 32 * E := by
    have hl : Nat.log 2 (a + 2 * b + 2) ≤ 2 * Nat.log 2 (a + b + 2) :=
      (Nat.log_mono_right (by omega)).trans (l2 (a + b))
    have hm : (a + 2 * b + 1) * Nat.log 2 (a + 2 * b + 2) ≤ (2 * (a + b + 1)) * (2 * Nat.log 2 (a + b + 2)) :=
      Nat.mul_le_mul (by omega) hl
    nlinarith [hm, F3]
  have F5 : b * Nat.log 2 (a + b + 2) ≤ 8 * E :=
    le_trans (Nat.mul_le_mul_right _ (by omega : b ≤ a + b + 1)) F3
  have h1 : c * (t * b) ≤ c * (t * E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ F1)
  have h2 : t * ((a + 2 * b + 1) * Nat.log 2 (a + 2 * b + 2)) ≤ t * (32 * E) := Nat.mul_le_mul_left _ F4
  have h3 : b * (e + 2 * Nat.log 2 (a + b + 2) + 2) ≤ (e + 18) * E := by
    have := Nat.mul_le_mul_left e F1
    nlinarith [F1, F5, this]
  have h4 : (e + 18) * E ≤ t * ((e + 18) * E) := by
    calc (e + 18) * E = 1 * ((e + 18) * E) := (one_mul _).symm
      _ ≤ t * ((e + 18) * E) := Nat.mul_le_mul_right _ ht
  have hR : (c + e + 50) * t * (a + 1) * Nat.log 2 (a + 2) + (c + e + 50) * t * b * Nat.log 2 (b + 2) =
      (c + e + 50) * t * E := by rw [hE]; ring
  rw [hR]; nlinarith [h1, h2, h3, h4]

end LinearRecursionBound

open LinearRecursionBound in
theorem lin_rec {I V : Type} [Finite I] [Finite V] (g : ℕ) (P : I → V → MvPolynomial V ℤ) : ∃ C : ℕ,
    ∀ (S : Type) [CommRing S] (Z : ℕ → S → Prop) (δ : I → S → S) (w : V → S) (T : (Fin g →₀ ℕ) → S) (t : ℕ)
      (c₀ : I → V) (c₁ c₂ c₃ : I → Fin g × Fin g → V), IsSz Z → 1 ≤ t → (∀ v, Z t (w v)) →
      (∀ k f f', δ k (f + f') = δ k f + δ k f' ∧ δ k (f * f') = δ k f * f' + f * δ k f') →
      (∀ k v, δ k (w v) = MvPolynomial.aeval w (P k v)) →
      (∀ k α, δ k (T α) = w (c₀ k) * T α + ∑ s, (w (c₁ k s) * sh s.1 (sh s.2 T) α +
        w (c₂ k s) * (α s.2 : ℕ) * T (α - Finsupp.single s.2 1 + Finsupp.single s.1 1) +
        w (c₃ k s) * (α s.1 * (α - Finsupp.single s.1 1 : Fin g →₀ ℕ) s.2 : ℕ) * T (α - Finsupp.single s.1 1 - Finsupp.single s.2 1))) →
      (∀ α, Z (t * (α.degree + 1) * Nat.log 2 (α.degree + 2)) (T α)) → ∀ α (L : List I),
      Z (C * t * (α.degree + 1) * Nat.log 2 (α.degree + 2) + C * t * L.length * Nat.log 2 (L.length + 2)) (L.foldr δ (T α)) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, ∀ k v, (P k v).totalDegree ≤ D := by
    obtain ⟨D, hD⟩ := (Set.finite_range (fun p : I × V => (P p.1 p.2).totalDegree)).bddAbove
    exact ⟨D, fun k v => hD (Set.mem_range_self (k, v))⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k v, l1 (P k v) ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range (fun p : I × V => (l1 (P p.1 p.2)).toNat)).bddAbove
    refine ⟨M, fun k v => ?_⟩
    have : (l1 (P k v)).toNat ≤ M := hM (Set.mem_range_self (k, v))
    omega
  obtain ⟨c, hc⟩ : ∃ c, c = D + M + g * g + 1 := ⟨_, rfl⟩
  refine ⟨c + (Nat.log 2 (c * (c + 2) ^ 2) + 1) + 50, ?_⟩
  intro S _ Z δ w T t c₀ c₁ c₂ c₃ hZ ht hw hδ hδw hδT hT α L
  have hder : ∀ k j a N f, Rep w T j a N f → Rep w T (j + c) (a + 2) (N * (c * (j + a + 1) ^ 2)) (δ k f) :=
    fun k j a N f h => Rep.der (δ k) (hδ k) (P k) (hD k) (hM k) (hδw k) (c₀ k) (c₁ k) (c₂ k) (c₃ k) (hδT k)
      (by omega) (by omega) h
  have hR := Rep.iter δ c hder (Rep.val (w := w) (T := T) (j := 0) α le_rfl) L.length L le_rfl
  have hB : ∀ x, x ≤ (c + 2) * (α.degree + L.length + 2) →
      c * x ^ 2 ≤ 2 ^ (Nat.log 2 (c * (c + 2) ^ 2) + 1 + 2 * Nat.log 2 (α.degree + L.length + 2) + 2) := by
    intro x hx
    have hK : c * (c + 2) ^ 2 < 2 ^ (Nat.log 2 (c * (c + 2) ^ 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hu : α.degree + L.length + 2 < 2 ^ (Nat.log 2 (α.degree + L.length + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    calc c * x ^ 2 ≤ c * ((c + 2) * (α.degree + L.length + 2)) ^ 2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hx 2)
      _ = c * (c + 2) ^ 2 * (α.degree + L.length + 2) ^ 2 := by ring
      _ ≤ 2 ^ (Nat.log 2 (c * (c + 2) ^ 2) + 1) * (2 ^ (Nat.log 2 (α.degree + L.length + 2) + 1)) ^ 2 :=
          Nat.mul_le_mul hK.le (Nat.pow_le_pow_left hu.le 2)
      _ = _ := by ring
  have hsz := hR.sz hZ hw hT
    (k := L.length * (Nat.log 2 (c * (c + 2) ^ 2) + 1 + 2 * Nat.log 2 (α.degree + L.length + 2) + 2)) (by
      rw [one_mul, pow_mul']
      exact Nat.pow_le_pow_left (hB _ (by nlinarith)) _)
  exact hZ.mono hsz (arith α.degree L.length t c _ ht)

end MumfordTateTateForms.LG
