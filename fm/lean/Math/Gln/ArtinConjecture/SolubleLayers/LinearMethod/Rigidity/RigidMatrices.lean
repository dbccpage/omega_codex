import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.Defs

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can Finset

set_option linter.unusedSectionVars false
variable {K Q H ι : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι] [Fintype H] [DecidableEq H]
  [Group H] {g : Matrix Q Q K} {G : Matrix (Q × H) (Q × H) K}

def IsNotDiagonallySymmetrizable (M : Matrix ι ι K) : Prop := ∀ d : ι → K, (∀ a b, M a b * d b = d a * M b a) → ∀ a, d a = 0

theorem IsNotDiagonallySymmetrizable.ne [Nonempty ι] {M : Matrix ι ι K} (h : IsNotDiagonallySymmetrizable M) {d : ι → K} (hd : ∀ a, d a ≠ 0) : M ≠ ArtinSoluble.G.gauge d Mᵀ := fun e =>
  hd (Classical.arbitrary _) (h d (fun a b => (eq_div_iff (hd b)).1 (congrFun₂ e a b)) _)

theorem Base.transpose (h : Base g) : Base gᵀ :=
  ⟨fun a b n => h.ne b a n.symm, fun a a' b b' ha hb k => h.minor b b' a a' hb ha (k.trans (mul_comm _ _)),
    fun a b c i j k => (h.cycle a b c i j k).symm⟩

theorem eq_of_rows (hg : Base g) (hs : Sums g G) (sep : Can.Sep G) {a a' : Q × H} {q q'} (n : q ≠ q') (hq : a.1 ≠ q) (hq' : a.1 ≠ q')
    (th : ∀ y y', G a (q, y) * G a' (q', y') = G a (q', y') * G a' (q, y)) : a = a' := by
  have h1 (y) : G a (q, y) * g a'.1 q' = g a.1 q' * G a' (q, y) := by
    rw [← hs.row, ← hs.row, Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun y' _ => th y y'
  obtain ⟨a, x⟩ := a
  obtain ⟨a', x'⟩ := a'
  obtain rfl : a = a' := by
    by_contra k
    refine hg.minor a a' q q' k n ?_
    simpa [← Finset.mul_sum, ← Finset.sum_mul, hs.row] using Fintype.sum_congr _ _ h1
  exact congrArg _ (sep a q hq x x' fun y => mul_left_cancel₀ (hg.ne _ _ hq') (by rw [← h1, mul_comm]))

theorem Base.not_thin (hg : Base g) (hs : Sums g G) (sep : Can.Sep G) {X : Set (Q × H)} (hX : X.Nontrivial)
    {S : Finset Q} (hS : 3 ≤ S.card) (out : ∀ q ∈ S, ∀ y, (q, y) ∉ X) : ¬ Thin G X := fun th => by
  obtain ⟨a, ha, a', ha', ne⟩ := hX
  obtain ⟨q, hq, q', hq', hqq⟩ := one_lt_card.1
    (show 1 < (S.erase a.1).card by have := pred_card_le_card_erase (s := S) (a := a.1); omega)
  rw [mem_erase] at hq hq'
  exact ne (eq_of_rows hg hs sep hqq hq.1.symm hq'.1.symm fun y y' => th _ ha _ ha' _ (out q hq.2 y) _ (out q' hq'.2 y'))

theorem thin_transpose {M : Matrix ι ι K} {X} (th : Thin M X) : Thin Mᵀ Xᶜ := fun a ha a' ha' b hb b' hb' =>
  (th b (not_not.1 hb) b' (not_not.1 hb') a ha a' ha').trans (mul_comm _ _)

theorem Good.four (h : Good g G) : 4 ≤ Fintype.card Q := by
  have := Fintype.card_pos (α := H)
  exact le_trans (by omega) ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans h.large)

theorem Good.new (h : Good g G) (a b c : Q) : ∃ q, q ≠ a ∧ q ≠ b ∧ q ≠ c := by
  simpa using exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := univ) (card_le_three.trans_lt h.four)

theorem Good.rigid (h : Good g G) : Rigid G := by
  classical
  have pos := Fintype.card_pos (α := H)
  refine ⟨by simpa using h.four.trans (Nat.le_mul_of_pos_right _ pos), fun X h1 h2 th => ?_⟩
  obtain ⟨Y, hY⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (fun q : Q => {y | (q, y) ∈ X})
    (n := 2 * Fintype.card H + 2) (by simpa [GaugeRigidity.large] using h.large)
  obtain ⟨S, hS, mem⟩ : ∃ S : Finset Q, 2 * Fintype.card H + 2 ≤ S.card ∧ ∀ q ∈ S, ∀ y, (q, y) ∈ X ↔ y ∈ Y :=
    ⟨_, hY, fun q hq y => by rw [← (mem_filter.1 hq).2]; rfl⟩
  refine h.base.not_thin h.toSums h.sep h1 (S := S) (by omega) (fun q hq x hx => ?_) th
  suffices all : ∀ y, y ∈ Y from
    h.base.transpose.not_thin h.toSums.transpose h.sepT h2 (S := S) (by omega)
      (fun q hq y n => n ((mem q hq y).2 (all y))) (thin_transpose th)
  obtain ⟨u, v, huv⟩ : ∃ u v : Q × H → K, ∀ a ∈ X, ∀ b ∉ X, G a b = u a * v b := by
    by_cases! z : ∀ a ∈ X, ∀ b ∉ X, G a b = 0
    · exact ⟨0, 0, by simpa using z⟩
    obtain ⟨a', ha', b', hb', n⟩ := z
    exact ⟨(G · b'), (G a' · / G a' b'), fun a ha b hb => by
      rw [← mul_div_assoc, eq_div_iff n, th a ha a' ha' b hb b' hb']⟩
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin (Fintype.card H + 1 + (Fintype.card H + 1))) (s := S) (by simp; omega)
  refine h.spread _ e (Submodule.span K (Set.range fun y j => v (e j, y))) (finrank_range_le_card _) Y
    (fun x hx y hy i => ?_) x ((mem q hq x).1 hx)
  rw [funext fun j => huv (e i, x) ((mem _ (he ⟨i, rfl⟩) x).2 hx) (e j, y) (mt (mem _ (he ⟨j, rfl⟩) y).1 hy)]
  exact Submodule.smul_mem _ (u (e i, x)) (Submodule.subset_span (Set.mem_range_self (f := fun y j => v (e j, y)) y))

theorem Good.once (h : Good g G) {g' : Matrix Q Q K} (e : pminor g' = pminor g) : Once g' G := fun f hf q => by
  obtain ⟨Y, h1, h2⟩ := h.tight g' e Q (.refl _) 0 ⊥ (by simp) (by have := h.four; omega) f.curry fun i x =>
    (Submodule.mem_bot _).2 (funext fun j => sub_eq_zero.2 (hf (i, x) j))
  obtain rfl : Y = ∅ := by simpa using h1
  exact h2 q (notMem_empty _)

theorem Good.not_symmetrizable_of_good (h : Good g G) : IsNotDiagonallySymmetrizable G := fun d hd ⟨a, x⟩ => by
  have k (a q) : ∑ y, G a (q, y) * d (q, y) = d a * g q a.1 := by simp only [hd, ← Finset.mul_sum, h.col]
  have cst := h.once (ArtinSoluble.G.pminor_transpose g) d k
  have e (a b) : g a b * d (b, x) = d (a, x) * g b a := by
    rw [← k (a, x), ← h.row (a, x), Finset.sum_mul]
    exact sum_congr rfl fun y _ => by rw [cst b x y]
  obtain ⟨b, ba, -⟩ := h.new a a a
  obtain ⟨c, ca, cb, -⟩ := h.new a b a
  refine mul_left_cancel₀ (sub_ne_zero.2 (h.base.cycle a b c ba.symm ca.symm cb.symm)) ?_
  linear_combination g a b * g b c * e c a + g a b * g a c * e b c + g a c * g c b * e a b

theorem Good.unique [CharZero K] (h : Good g G) {M} (hp : pminor M = pminor G) (hM : Sums g M) : M = G := by
  ext a b
  obtain ⟨q, qa, qb, -⟩ := h.new a.1 b.1 a.1
  obtain ⟨d, hd, rfl | rfl⟩ := ArtinSoluble.G.hartfiel_loewy h.rigid hp
  · have k (a b) (n : a.1 ≠ b.1) : d a = d b :=
      mul_right_cancel₀ (h.base.ne _ _ n) ((h.once rfl).gauge h.toSums hd hM a b)
    simp [ArtinSoluble.G.gauge, ← k (q, a.2) a qa, ← k (q, a.2) b qb, hd]
  · have e : (ArtinSoluble.G.gauge d Gᵀ)ᵀ = ArtinSoluble.G.gauge d⁻¹ G := by ext a b; simp [ArtinSoluble.G.gauge]; ring
    have k (a b) : d⁻¹ (a, 1) * g a b = d⁻¹ (b, 1) * g b a :=
      (h.once (ArtinSoluble.G.pminor_transpose g)).gauge h.toSums (d := d⁻¹) (by simpa using hd) (e ▸ hM.transpose) (a, 1) (b, 1)
    obtain ⟨c, cq, ca, -⟩ := h.new q a.1 q
    refine (h.base.cycle c q a.1 cq ca qa (mul_left_cancel₀ (a := d⁻¹ (c, 1)) (inv_ne_zero (hd _)) ?_)).elim
    linear_combination g q a.1 * g a.1 c * k c q + g q c * g a.1 c * k q a.1 + g q c * g a.1 q * k a.1 c

theorem Good.invariant [CharZero K] (h : Good g G) {k : H} (hp : part (Prod.map id (k * ·)) (pminor G) = pminor G) (q q' x y) :
    G (q, k * x) (q', k * y) = G (q, x) (q', y) := by
  rw [part_pminor_eq_pminor_submatrix (Function.injective_id.prodMap (mul_right_injective k))] at hp
  exact congrFun₂ (h.unique hp (h.toSums.perm (.mulLeft k))) (q, x) (q', y)

theorem Good.firm_of_good_of_alternating (h : Good g G) (alt : ∀ a b, g b a = -g a b) : RigidityCriterion g G :=
  ⟨h.toSums, ⟨alt, h.base.minor⟩, h.large, h.spread, h.sep, h.sepT, h.once rfl, h.once (ArtinSoluble.G.pminor_transpose g)⟩

theorem Base.rigid (h : Base g) (four : 4 ≤ Fintype.card Q) : Rigid g :=
  ⟨by simpa, fun _ ⟨a, ha, a', ha', n⟩ ⟨b, hb, b', hb', n'⟩ th => h.minor a a' b b' n n' (th a ha a' ha' b hb b' hb')⟩

theorem Good.restrict (h : Good g G) (e : ι ↪ Q) (lg : GaugeRigidity.large (Fintype.card H) ≤ Fintype.card ι) :
    Good (g.submatrix e e) (G.submatrix (Prod.map e id) (Prod.map e id)) := by
  have n {a b} := e.injective.ne (a₁ := a) (a₂ := b)
  have base : Base (g.submatrix e e) := ⟨fun _ _ i => h.base.ne _ _ (n i), fun _ _ _ _ i j => h.base.minor _ _ _ _ (n i) (n j),
    fun _ _ _ i j k => h.base.cycle _ _ _ (n i) (n j) (n k)⟩
  refine ⟨⟨fun z q => h.row (e z.1, z.2) (e q), fun z q => h.col (e z.1, z.2) (e q)⟩, base, lg, fun k f => h.spread k (f.trans e),
    fun _ _ i => h.sep _ _ (n i), fun _ _ i => h.sepT _ _ (n i), fun g' hg => ?_⟩
  have := Fintype.card_pos (α := H)
  obtain ⟨g₁, e₁, rfl⟩ : ∃ g₁ : Matrix Q Q K, pminor g₁ = pminor g ∧ g₁.submatrix e e = g' := by
    obtain ⟨d, hd, k⟩ := ArtinSoluble.G.hartfiel_loewy (base.rigid (le_trans (by omega) ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans lg))) hg
    have d0 (q) : Function.extend e d 1 q ≠ 0 := by unfold Function.extend; split_ifs <;> simp [hd]
    obtain rfl | rfl := k
    · exact ⟨_, pminor_gauge d0 g, by ext; simp [ArtinSoluble.G.gauge, e.injective.extend_apply]⟩
    · exact ⟨_, (pminor_gauge d0 gᵀ).trans (ArtinSoluble.G.pminor_transpose g), by ext; simp [ArtinSoluble.G.gauge, e.injective.extend_apply]⟩
  exact fun κ _ f => h.tight g₁ e₁ κ (f.trans e)

end ArtinSoluble.L.GaugeRigidity
