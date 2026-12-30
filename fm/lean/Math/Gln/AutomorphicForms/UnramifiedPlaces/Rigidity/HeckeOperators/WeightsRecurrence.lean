import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.WeightsPieri

open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SphericalWhittakerWeights
variable {r : ℕ}

def step (ε : ℤ) (x : ℂ) (s : WeightFunction₂ r) : WeightFunction₂ r := ∑ i ∈ Finset.range (r + 1), (-x) ^ i • eOp ε i s
lemma ePol_cons (ε : ℤ) (x : ℂ) (L : List ℂ) (s : WeightFunction₂ r) : ePol ε (x :: L) s = step ε x (ePol ε L s) := rfl
lemma ePol_nil (ε : ℤ) (s : WeightFunction₂ r) : ePol ε [] s = s := rfl

def tw (c : ℂ) (s : WeightFunction₂ r) : WeightFunction₂ r := fun l => s l * c ^ (∑ i, l i)
lemma sum_ind (ε : ℤ) {i : ℕ} {I : Finset (Fin r)} (hI : I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin r))) (l : Fin r → ℤ) :
    ∑ j, (l + fun j => if j ∈ I then ε else 0) j = ∑ j, l j + ε * i := by
  simp [Finset.sum_add_distrib, (Finset.mem_powersetCard.1 hI).2, mul_comm]
lemma sum_del {j : ℕ} {δ : Fin r → ℕ} (h : δ ∈ Finset.Nat.antidiagonalTuple r j) (l : Fin r → ℤ) :
    ∑ i, (l + fun i => (δ i : ℤ)) i = ∑ i, l i + j := by
  rw [← Finset.Nat.mem_antidiagonalTuple.1 h]
  simp [Finset.sum_add_distrib]
lemma eOp_tw {c : ℂ} (hc : c ≠ 0) (ε : ℤ) (i : ℕ) (s : WeightFunction₂ r) (l) : eOp ε i (tw c s) l = (c ^ ε) ^ i * tw c (eOp ε i s) l := by
  simp only [eOp, tw]
  split_ifs
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [sum_ind ε hI, zpow_add₀ hc, zpow_mul, zpow_natCast]; ring
  · simp
lemma ePol_tw {c : ℂ} (hc : c ≠ 0) (ε : ℤ) (L : List ℂ) (s : WeightFunction₂ r) : ePol ε (L.map fun z => z / c ^ ε) (tw c s) = tw c (ePol ε L s) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, ePol_cons, ePol_cons, ih]
    funext l
    simp only [step, Finset.sum_apply, Pi.smul_apply, eOp_tw hc, smul_eq_mul]
    simp only [tw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_pow, neg_mul, div_mul_cancel₀ _ (zpow_ne_zero _ hc), mul_assoc]
lemma hUp_tw {c : ℂ} (hc : c ≠ 0) (j : ℕ) (s : WeightFunction₂ r) (l) : hUp j (tw c s) l = c ^ j * tw c (hUp j s) l := by
  simp only [hUp, tw]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ h => ?_
  split_ifs
  · rw [sum_del h, zpow_add₀ hc, zpow_natCast]; ring
  · simp
lemma hUp_smul (j : ℕ) (x : ℂ) (s : WeightFunction₂ r) : hUp j (x • s) = x • hUp j s := by
  funext l
  simp [hUp, Finset.mul_sum]
lemma chain_tw {c : ℂ} (hc : c ≠ 0) (b : ℕ → ℂ) (s : WeightFunction₂ r) (i : ℕ) : ∀ e, chain b i e (tw c s) = c ^ e • tw c (chain b i e s) := by
  induction i with
  | zero =>
    intro e
    by_cases h : e = 0
    · simp [chain, h]
    · funext l; simp [chain, h, tw]
  | succ i ih =>
    intro e
    funext l
    simp only [chain, ih, hUp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hUp_tw hc]
    simp only [tw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : c ^ e = c ^ (e - j) * c ^ j := by rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    rw [this]; ring
lemma tw_single (c x : ℂ) : tw c (Pi.single 0 x : WeightFunction₂ r) = Pi.single 0 x := by
  funext l
  by_cases h : l = 0
  · subst h; simp [tw]
  · simp [tw, h]

def Supp (ε : ℤ) (u : WeightFunction₂ r) : Prop := ∀ l i, 0 < ε * l i → u l = 0
lemma Supp.eOp {ε : ℤ} {u : WeightFunction₂ r} (hu : Supp ε u) (i : ℕ) : Supp ε (eOp ε i u) := by
  intro l k hk
  simp only [CuspFormRigidity.eOp]
  split_ifs
  · refine Finset.sum_eq_zero fun I _ => hu _ k ?_
    simp only [Pi.add_apply]
    split_ifs
    · nlinarith [mul_self_nonneg ε]
    · simpa using hk
  · rfl
lemma Supp.step {ε : ℤ} {u : WeightFunction₂ r} (hu : Supp ε u) (x : ℂ) : Supp ε (step ε x u) := by
  intro l k hk
  simp only [SphericalWhittakerWeights.step, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hu.eOp i l k hk, smul_zero]
lemma Supp.ePol {ε : ℤ} {u : WeightFunction₂ r} (hu : Supp ε u) (L : List ℂ) : Supp ε (ePol ε L u) := by
  induction L with
  | nil => exact hu
  | cons x L ih => exact ih.step x
lemma eOp_zero (ε : ℤ) (u : WeightFunction₂ r) {l} (h : Antitone l) : eOp ε 0 u l = u l := by
  simp only [eOp, ite_eq_left h, Finset.powersetCard_zero, Finset.sum_singleton]
  congr 1; funext j; simp
lemma Supp.step_zero {ε : ℤ} (hε : ε ≠ 0) {u : WeightFunction₂ r} (hu : Supp ε u) (x : ℂ) : SphericalWhittakerWeights.step ε x u 0 = u 0 := by
  simp only [SphericalWhittakerWeights.step, Finset.sum_apply, Pi.smul_apply]
  have h0 : Antitone (0 : Fin r → ℤ) := antitone_const
  rw [Finset.sum_range_succ', eOp_zero _ _ h0, Finset.sum_eq_zero]
  · simp
  · intro i _
    simp only [CuspFormRigidity.eOp, ite_eq_left h0]
    rw [Finset.sum_eq_zero, smul_zero]
    intro I hI
    obtain ⟨k, hk⟩ : I.Nonempty := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hI).2]; omega)
    exact hu _ k (by simpa [hk] using hε)
lemma Supp.ePol_zero {ε : ℤ} (hε : ε ≠ 0) {u : WeightFunction₂ r} (hu : Supp ε u) (L : List ℂ) : CuspFormRigidity.ePol ε L u 0 = u 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [ePol_cons, (hu.ePol L).step_zero hε, ih]

lemma Rep.smul (c : ℂ) : Rep (fun s : WeightFunction₂ r => c • s) (c • 1) := fun F hF => by
  refine ⟨fun i j hij ν => ?_, by simp⟩
  simp [hF i j hij]

lemma eigen {a : List ℂ} {S : WeightFunction₂ r} (hS : Alt S) (h : Schur a (R S)) {m : ℕ} (hm : m ≤ r) : φ (E 1 m) S = (a : Multiset ℂ).esymm m • S := by
  obtain ⟨h1, h2⟩ := rep_E (r := r) (Or.inl rfl) m S hS
  rw [← sub_eq_zero]
  apply Alt.eq_zero
  · intro i j hij ν
    simp only [Pi.sub_apply, Pi.smul_apply, h1 i j hij, hS i j hij, smul_eq_mul]; ring
  · rw [map_sub, ← h2, h.2 m hm, map_smul, sub_self]

lemma t_inv (i : Fin r) : t (Pi.single i (-1)) * t (Pi.single i 1) = (1 : Lr r) := by
  rw [← t_add, ← Pi.single_add]; simp [t_zero]

lemma rec_neg {a : List ℂ} (ha : a.length = r) {S : WeightFunction₂ r} (hS : Alt S) (h : Schur a (R S)) (i : Fin r) : φ (Q (-1) a i) S = 0 := by
  have h0 : ∑ m ∈ Finset.range (r + 1), (-t (Pi.single i (-1))) ^ m * E (r := r) 1 m = 0 := by
    rw [← E_expand]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [t_inv, sub_self])
  have h1 := congrArg (fun x => φ x S) h0
  simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, map_zero, LinearMap.zero_apply] at h1
  rw [Q, list_expand, ha, ← h1]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eigen hS h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)), map_smul]

lemma Q_conj (a : List ℂ) (hu : ∀ z ∈ a, ‖z‖ = 1) (i : Fin r) : ∃ x, Q 1 (a.map conj) i = x * Q (-1) a i := by
  refine ⟨(a.map fun z => -(conj z • t (Pi.single i 1))).prod, ?_⟩
  rw [Q, Q, ← List.prod_map_mul, List.map_map]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  have h1 : conj z * z = 1 := by rw [Complex.conj_mul', hu z hz]; simp
  simp only [Function.comp, mul_sub, mul_one, neg_mul, smul_mul_smul_comm, h1, one_smul, mul_comm (t (Pi.single i 1)), t_inv]
  ring

lemma φ_Q (ε : ℤ) (L : List ℂ) (i : Fin r) (F : WeightFunction₂ r) (ν) : φ (Q ε L i) F ν =
    ∑ m ∈ Finset.range (L.length + 1), (L : Multiset ℂ).esymm m * (-1) ^ m * F (ν + Pi.single i (m * ε)) := by
  rw [Q, list_expand]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← neg_one_smul ℂ, smul_pow, t_pow, map_smul, ← Pi.single_smul]
  simp [φ_t, mul_assoc]

lemma normal {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (L : List ℂ) (c : ℤ) {S : WeightFunction₂ r} (hS : Alt S) (i₀ : Fin r) (hrec : φ (Q ε L i₀) S = 0) {u : WeightFunction₂ r}
    (hd : Dom u) (hs : Supp ε u) (hu : ∀ l, Antitone l → u l = if ∀ i, ε * (l + del r) i ≤ c then S (l + del r) else 0)
    (hi : ∀ l : Fin r → ℤ, Antitone l → ∀ i, ε * l i < 0 → ε * (l + del r) i₀ + L.length ≤ c) : ePol ε L u = Pi.single 0 (u 0) := by
  have hε0 : ε ≠ 0 := by omega
  let G : WeightFunction₂ r := fun μ => if ∀ i, ε * μ i ≤ c then S μ else 0
  have hG : Alt G := by
    intro i j hij ν
    have : (∀ k, ε * (ν ∘ Equiv.swap i j) k ≤ c) ↔ ∀ k, ε * ν k ≤ c := (Equiv.swap i j).forall_congr_right (q := fun k => ε * ν k ≤ c)
    simp only [G, this, hS i j hij]
    split_ifs <;> simp
  have hR : R G = u := by
    funext l
    by_cases h : Antitone l
    · rw [R_pos _ h, hu l h]
    · rw [R_neg _ h, hd l h]
  let Z : WeightFunction₂ r → Prop := fun F => ∀ μ, ε * μ i₀ + L.length ≤ c → F μ = 0
  have z0 : Z (φ (Q ε L i₀) G) := by
    intro μ hμ
    have h1 := congrFun hrec μ
    rw [φ_Q] at h1 ⊢
    by_cases h : ∀ i, i ≠ i₀ → ε * μ i ≤ c
    · refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) h1
      simp only [G]
      rw [ite_eq_left]
      intro i
      by_cases e : i = i₀
      · have := Finset.mem_range.1 hm
        subst e
        simp only [Pi.add_apply, Pi.single_eq_same]
        rcases hε with rfl | rfl <;> omega
      · simpa [e] using h i e
    · refine Finset.sum_eq_zero fun m _ => ?_
      simp only [G]
      rw [ite_eq_right, mul_zero]
      intro h2
      exact h fun i e => by simpa [e] using h2 i
  have z1 : ∀ F, Z F → Z (φ (∏ i ∈ Finset.univ.erase i₀, Q ε L i) F) := by
    refine Finset.prod_induction _ (fun x => ∀ F, Z F → Z (φ x F)) (fun x y hx hy F hF => ?_) (fun F hF => by simpa using hF) fun i hi F hF μ hμ => ?_
    · rw [map_mul]; exact hx _ (hy F hF)
    · rw [φ_Q]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hF, mul_zero]
      simpa [(Finset.ne_of_mem_erase hi).symm] using hμ
  funext l
  by_cases h0 : l = 0
  · subst h0; rw [hs.ePol_zero hε0]; simp
  rw [Pi.single_eq_of_ne h0]
  obtain ⟨i, hi0⟩ := Function.ne_iff.1 h0
  rcases lt_or_gt_of_ne (mul_ne_zero hε0 hi0) with h1 | h1
  · rw [← hR, (rep_ePol hε L G hG).2]
    by_cases h : Antitone l
    · rw [R_pos _ h, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀), map_mul]
      exact z1 _ z0 _ (hi l h i h1)
    · exact R_neg _ h
  · exact hs.ePol L l i h1

def slice (p : Fin (r + 1)) (x d : ℤ) (S : WeightFunction₂ (r + 1)) : WeightFunction₂ r := fun μ => S (p.insertNth x fun i => μ i + d)
lemma slice_alt (p : Fin (r + 1)) (x d : ℤ) {S : WeightFunction₂ (r + 1)} (hS : Alt S) : Alt (slice p x d S) := by
  intro i j hij ν
  simp only [slice]
  rw [← hS (p.succAbove i) (p.succAbove j) (Fin.succAbove_right_injective.ne hij)]
  congr 1
  funext k
  refine Fin.succAboveCases p ?_ (fun k => ?_) k
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.ne_succAbove p i) (Fin.ne_succAbove p j)]
  · simp [Fin.succAbove_right_injective.swap_apply]
lemma slice_rec (p : Fin (r + 1)) (x d : ℤ) {S : WeightFunction₂ (r + 1)} {ε L} {i : Fin r} (h : φ (Q ε L (p.succAbove i)) S = 0) : φ (Q ε L i) (slice p x d S) = 0 := by
  funext μ
  have := congrFun h (p.insertNth x fun i => μ i + d)
  rw [φ_Q] at this ⊢
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) this
  simp only [slice]
  congr 2
  funext k
  refine Fin.succAboveCases p ?_ (fun k => ?_) k
  · simp
  · simp [Pi.single_apply, add_right_comm]

def fst (s : WeightFunction₂ (r + 1)) : WeightFunction₂ r := fun l => s (Fin.snoc l 0)
def snd (s : WeightFunction₂ (r + 1)) : WeightFunction₂ r := fun l => s (Fin.cons 0 l)
lemma first_eq (ρ : ℝ) (s : WeightFunction₂ (r + 1)) : first ρ s = tw (ρ : ℂ)⁻¹ (fst s) := by
  funext l; simp [first, tw, fst, div_eq_mul_inv]
lemma second_eq (ρ : ℝ) (s : WeightFunction₂ (r + 1)) : second ρ s = tw (ρ : ℂ) (snd s) := rfl
lemma anti_snoc {l : Fin r → ℤ} : Antitone (Fin.snoc l 0 : Fin (r + 1) → ℤ) ↔ Antitone l ∧ ∀ i, 0 ≤ l i := by
  constructor
  · intro h
    exact ⟨fun i j hij => by simpa using h (Fin.castSucc_le_castSucc_iff.2 hij), fun i => by simpa using h (Fin.le_last i.castSucc)⟩
  · rintro ⟨h1, h2⟩ i j hij
    induction i using Fin.lastCases with
    | last => rw [Fin.last_le_iff.1 hij]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using h2 i
      | cast j => simpa using h1 (Fin.castSucc_le_castSucc_iff.1 hij)
lemma anti_cons {l : Fin r → ℤ} : Antitone (Fin.cons 0 l : Fin (r + 1) → ℤ) ↔ Antitone l ∧ ∀ i, l i ≤ 0 := by
  constructor
  · intro h
    exact ⟨fun i j hij => by simpa using h (Fin.succ_le_succ_iff.2 hij), fun i => by simpa using h (Fin.zero_le i.succ)⟩
  · rintro ⟨h1, h2⟩ i j hij
    induction j using Fin.cases with
    | zero => rw [Fin.le_zero_iff.1 hij]
    | succ j =>
      induction i using Fin.cases with
      | zero => simpa using h2 j
      | succ i => simpa using h1 (Fin.succ_le_succ_iff.1 hij)
lemma fst_dom {s : WeightFunction₂ (r + 1)} (h : Dom s) : Dom (fst s) := fun _ hl => h _ fun h1 => hl (anti_snoc.1 h1).1
lemma snd_dom {s : WeightFunction₂ (r + 1)} (h : Dom s) : Dom (snd s) := fun _ hl => h _ fun h1 => hl (anti_cons.1 h1).1
lemma fst_supp {s : WeightFunction₂ (r + 1)} (h : Dom s) : Supp (-1) (fst s) := fun _ i hi => h _ fun h1 => by have := (anti_snoc.1 h1).2 i; omega
lemma snd_supp {s : WeightFunction₂ (r + 1)} (h : Dom s) : Supp 1 (snd s) := fun _ i hi => h _ fun h1 => by have := (anti_cons.1 h1).2 i; omega
lemma fst_zero (s : WeightFunction₂ (r + 1)) : fst s 0 = s 0 := by
  simp only [fst]; congr 1; funext k; induction k using Fin.lastCases <;> simp
lemma snd_zero (s : WeightFunction₂ (r + 1)) : snd s 0 = s 0 := by
  simp only [snd]; congr 1; funext k; induction k using Fin.cases <;> simp

lemma normal_fst {n : ℕ} {a : List ℂ} (ha : a.length = n + 1 + 1) {s : WeightFunction₂ (n + 1 + 1)} (h : Schur a s) :
    ePol (-1) a (fst s) = Pi.single 0 (s 0) := by
  have hd : Dom s := h.1
  obtain ⟨S, hS, rfl⟩ := hd.ext
  rw [← fst_zero (R S)]
  refine normal (Or.inr rfl) a (n + 1) (slice_alt (Fin.last _) (-(n + 1)) 0 hS) 0 (slice_rec _ _ _ (rec_neg ha hS h _)) (fst_dom hd) (fst_supp hd) ?_ ?_
  · intro l hl
    have e : (Fin.last (n + 1)).insertNth (-(n + 1 : ℤ)) (fun i => (l + del (n + 1)) i + 0) = Fin.snoc l 0 + del (n + 1 + 1) := by
      rw [Fin.insertNth_last']
      funext k; induction k using Fin.lastCases <;> simp [del]
    simp only [slice, e, fst]
    by_cases h1 : 0 ≤ l (Fin.last n)
    · have h2 : ∀ i, 0 ≤ l i := fun i => h1.trans (hl (Fin.le_last i))
      rw [R_pos _ (anti_snoc.2 ⟨hl, h2⟩), ite_eq_left]
      intro i
      have := h2 i
      have := i.2
      simp only [Pi.add_apply, del]; omega
    · rw [R_neg _ fun h2 => h1 ((anti_snoc.1 h2).2 _)]
      split_ifs with h2
      · refine (hS.zero (Fin.castSucc_lt_last (Fin.last n)).ne ?_).symm
        have := h2 (Fin.last n)
        simp [del] at this ⊢; omega
      · rfl
  · intro l hl i hi
    have := hl (Fin.zero_le i)
    simp [ha, del]; omega

lemma normal_snd {n : ℕ} {a : List ℂ} (ha : a.length = n + 1 + 1) (hu : ∀ z ∈ a, ‖z‖ = 1) {s : WeightFunction₂ (n + 1 + 1)} (h : Schur a s) :
    ePol 1 (a.map conj) (snd s) = Pi.single 0 (s 0) := by
  have hd : Dom s := h.1
  obtain ⟨S, hS, rfl⟩ := hd.ext
  rw [← snd_zero (R S)]
  have hrec : ∀ i, φ (Q 1 (a.map conj) i) S = 0 := fun i => by
    obtain ⟨x, hx⟩ := Q_conj a hu i
    rw [hx, map_mul, Module.End.mul_apply, rec_neg ha hS h, map_zero]
  refine normal (Or.inl rfl) _ 1 (slice_alt 0 0 (-1) hS) (Fin.last n) (slice_rec _ _ _ (hrec _)) (snd_dom hd) (snd_supp hd) ?_ ?_
  · intro l hl
    have e : (0 : Fin (n + 1 + 1)).insertNth (0 : ℤ) (fun i => (l + del (n + 1)) i + -1) = Fin.cons 0 l + del (n + 1 + 1) := by
      rw [Fin.insertNth_zero']
      funext k
      induction k using Fin.cases with
      | zero => simp [del]
      | succ k => simp [del]; ring
    simp only [slice, e, snd]
    by_cases h1 : l 0 ≤ 0
    · have h2 : ∀ i, l i ≤ 0 := fun i => (hl (Fin.zero_le i)).trans h1
      rw [R_pos _ (anti_cons.2 ⟨hl, h2⟩), ite_eq_left]
      intro i
      have := h2 i
      simp only [Pi.add_apply, del]; omega
    · rw [R_neg _ fun h2 => h1 ((anti_cons.1 h2).2 _)]
      split_ifs with h2
      · refine (hS.zero (Fin.succ_ne_zero (0 : Fin (n + 1))) ?_).symm
        have := h2 0
        simp only [Pi.add_apply, del, Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero] at this ⊢; omega
      · rfl
  · intro l hl i hi
    have := hl (Fin.le_last i)
    simp [ha, del]; omega

lemma normal_first {n : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) {a : List ℂ} (ha : a.length = n + 1 + 1) {s : WeightFunction₂ (n + 1 + 1)} (h : Schur a s) :
    ePol (-1) (a.map fun z => z / ρ) (first ρ s) = Pi.single 0 (s 0) := by
  have := ePol_tw (c := (ρ : ℂ)⁻¹) (by simpa using hρ) (-1) a (fst s)
  rw [normal_fst ha h, tw_single] at this
  simpa [first_eq] using this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SphericalWhittakerWeights
