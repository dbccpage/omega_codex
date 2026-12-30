import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors

namespace ArtinSoluble.G.Can
open Matrix Charts Finset

set_option linter.unusedSectionVars false
variable {K Q H : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H]

structure Sums {R : Type} [CommRing R] (g : Matrix Q Q R) (G : Matrix (Q × H) (Q × H) R) : Prop where
  row : ∀ z q, ∑ y, G z (q, y) = g z.1 q
  col : ∀ z q, ∑ y, G (q, y) z = g q z.1

variable (g : Matrix Q Q K) (G : Matrix (Q × H) (Q × H) K)

def Spread : Prop := ∀ (k : ℕ) (e : Fin (k + 1 + (k + 1)) ↪ Q) (W : Submodule K (Fin (k + 1 + (k + 1)) → K)),
  Module.finrank K W ≤ k → ∀ Y : Set H, (∀ x ∈ Y, ∀ y ∉ Y, ∀ i, (fun j => G (e i, x) (e j, y)) ∈ W) →
    ∀ x ∈ Y, ∀ y, y ∈ Y

def Sep : Prop := ∀ q q', q ≠ q' → ∀ x x', (∀ y, G (q, x) (q', y) = G (q, x') (q', y)) → x = x'

def Once : Prop := ∀ f : Q × H → K, (∀ a q, ∑ y, G a (q, y) * f (q, y) = f a * g a.1 q) →
  ∀ q x x', f (q, x) = f (q, x')

structure IsBase : Prop where
  alt : ∀ a b, g b a = -g a b
  minor : ∀ a a' b b', a ≠ a' → b ≠ b' → g a b * g a' b' ≠ g a b' * g a' b

structure RigidityCriterion : Prop extends Sums g G where
  base : IsBase g
  large : 2 ^ Fintype.card H * (2 * Fintype.card H + 2) ≤ Fintype.card Q
  spread : Spread G
  sep : Sep G
  sepT : Sep Gᵀ
  once : Once g G
  onceT : Once gᵀ G

variable {g G}

theorem Sums.transpose (h : Sums g G) : Sums gᵀ Gᵀ := ⟨h.col, h.row⟩

theorem Sums.gauge (h : Sums g G) (d : Q → K) : Sums (gauge d g) (gauge (d ∘ Prod.fst) G) := by
  constructor <;> simp [ArtinSoluble.G.gauge, ← sum_div, ← Finset.mul_sum, h.row, h.col]

theorem IsBase.transpose (h : IsBase g) : IsBase gᵀ :=
  ⟨fun a b => h.alt b a, fun a a' b b' ha hb k => h.minor b b' a a' hb ha (k.trans (mul_comm _ _))⟩

variable [CharZero K]

theorem IsBase.ne_zero (h : IsBase g) {a b} (n : a ≠ b) : g a b ≠ 0 := fun k =>
  h.minor a b a b n n (by simp [k, CharZero.eq_neg_self_iff.1 (h.alt a a)])

theorem not_thin (hg : IsBase g) (hs : Sums g G) (sep : Sep G) {X : Set (Q × H)} (hX : X.Nontrivial)
    {S : Finset Q} (hS : 3 ≤ S.card) (out : ∀ q ∈ S, ∀ y, (q, y) ∉ X) : ¬ Thin G X := fun th => by
  obtain ⟨⟨a, x⟩, ha, ⟨a', x'⟩, ha', ne⟩ := hX
  obtain ⟨q, hq, q', hq', hqq⟩ := one_lt_card.1
    (show 1 < (S.erase a).card by have := pred_card_le_card_erase (s := S) (a := a); omega)
  rw [mem_erase] at hq hq'
  have h1 (y) : G (a, x) (q, y) * g a' q' = g a q' * G (a', x') (q, y) := by
    rw [← hs.row (a', x'), ← hs.row (a, x), Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun y' _ => th _ ha _ ha' _ (out q hq.2 y) _ (out q' hq'.2 y')
  obtain rfl : a = a' := by
    by_contra n
    refine hg.minor a a' q q' n hqq ?_
    simpa [← Finset.mul_sum, ← Finset.sum_mul, hs.row] using Fintype.sum_congr _ _ h1
  exact ne (congrArg _ (sep a q hq.1.symm x x' fun y =>
    mul_left_cancel₀ (hg.ne_zero hq'.1.symm) (by rw [← h1, mul_comm])))

variable [Nonempty H]

theorem RigidityCriterion.four (h : RigidityCriterion g G) : 4 ≤ Fintype.card Q := by
  have := Fintype.card_pos (α := H)
  exact le_trans (by omega) ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans h.large)

theorem RigidityCriterion.rigid (h : RigidityCriterion g G) : Rigid G := by
  classical
  have pos := Fintype.card_pos (α := H)
  refine ⟨by simpa using h.four.trans (Nat.le_mul_of_pos_right _ pos), fun X h1 h2 th => ?_⟩
  obtain ⟨Y, hY⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (fun q : Q => {y | (q, y) ∈ X})
    (n := 2 * Fintype.card H + 2) (by simpa using h.large)
  obtain ⟨S, hS, mem⟩ : ∃ S : Finset Q, 2 * Fintype.card H + 2 ≤ S.card ∧ ∀ q ∈ S, ∀ y, (q, y) ∈ X ↔ y ∈ Y :=
    ⟨_, hY, fun q hq y => by rw [← (mem_filter.1 hq).2]; rfl⟩
  refine not_thin h.base h.toSums h.sep h1 (S := S) (by omega) (fun q hq x hx => ?_) th
  suffices all : ∀ y, y ∈ Y from
    not_thin h.base.transpose h.toSums.transpose h.sepT h2 (S := S) (by omega)
      (fun q hq y n => n ((mem q hq y).2 (all y))) fun a ha a' ha' b hb b' hb' =>
      (th b (not_not.1 hb) b' (not_not.1 hb') a ha a' ha').trans (mul_comm _ _)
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

theorem Once.gauge {g' : Matrix Q Q K} (h : Once g' G) (hs : Sums g G) {d : Q × H → K} (hd : ∀ a, d a ≠ 0)
    (hs' : Sums g' (gauge d G)) (a b) : d a * g a.1 b.1 = d b * g' a.1 b.1 := by
  have k (a q) : ∑ y, G a (q, y) * (d (q, y))⁻¹ = (d a)⁻¹ * g' a.1 q := by
    rw [← hs'.row, Finset.mul_sum]
    exact sum_congr rfl fun y _ => by have := hd a; simp only [ArtinSoluble.G.gauge, of_apply]; field_simp
  have h1 := k a b.1
  rw [sum_congr rfl fun y _ => congrArg (G a (b.1, y) * ·) (h (fun a => (d a)⁻¹) k b.1 y b.2),
    ← Finset.sum_mul, hs.row, Prod.mk.eta] at h1
  have := hd a; have := hd b
  field_simp at h1; linear_combination h1

theorem RigidityCriterion.unique (h : RigidityCriterion g G) {M} (hp : pminor M = pminor G) (hM : Sums g M) : M = G := by
  have four := h.four
  obtain ⟨d, hd, rfl | rfl⟩ := hartfiel_loewy h.rigid hp
  · have k (a b) (n : a.1 ≠ b.1) : d a = d b :=
      mul_right_cancel₀ (h.base.ne_zero n) (h.once.gauge h.toSums hd hM a b)
    ext a b
    obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_card_lt_card (s := {a.1, b.1}) (t := univ)
      (card_le_two.trans_lt (by simp; omega))
    simp only [mem_insert, mem_singleton, not_or] at hq
    simp [ArtinSoluble.G.gauge, ← k (q, a.2) a hq.1, ← k (q, a.2) b hq.2, hd]
  · have e : (ArtinSoluble.G.gauge d Gᵀ)ᵀ = ArtinSoluble.G.gauge d⁻¹ G := by ext a b; simp [ArtinSoluble.G.gauge]; ring
    have k (a b) (n : a.1 ≠ b.1) : d⁻¹ a = -d⁻¹ b := mul_right_cancel₀ (h.base.ne_zero n) (by
      rw [h.onceT.gauge h.toSums (d := d⁻¹) (by simpa using hd) (e ▸ hM.transpose) a b, transpose_apply,
        h.base.alt]; ring)
    obtain ⟨a, b, c, ab, ac, bc⟩ := Fintype.two_lt_card_iff.1 (show 2 < Fintype.card Q by omega)
    obtain ⟨x⟩ := ‹Nonempty H›
    refine (inv_ne_zero (hd (a, x)) (?_ : d⁻¹ (a, x) = 0)).elim
    linear_combination (k (a, x) (b, x) ab + k (a, x) (c, x) ac - k (b, x) (c, x) bc) / 2

theorem Sums.perm (h : Sums g G) (σ : Equiv.Perm H) : Sums g (G.submatrix (Prod.map id σ) (Prod.map id σ)) :=
  ⟨fun z q => (Equiv.sum_comp σ fun y => G _ (q, y)).trans (h.row (Prod.map id σ z) q),
    fun z q => (Equiv.sum_comp σ fun y => G (q, y) _).trans (h.col (Prod.map id σ z) q)⟩

theorem RigidityCriterion.invariant (h : RigidityCriterion g G) (σ : Equiv.Perm H) (hp : part (Prod.map id σ) (pminor G) = pminor G)
    (q q' x y) : G (q, σ x) (q', σ y) = G (q, x) (q', y) := by
  rw [part_pminor_eq_pminor_submatrix (Function.injective_id.prodMap σ.injective)] at hp
  exact congrFun₂ (h.unique hp (h.toSums.perm σ)) (q, x) (q', y)

theorem RigidityCriterion.skew (h : RigidityCriterion g G) (σ : Equiv.Perm H)
    (hp : ∀ J : Finset (Q × H), pminor G (J.image (Prod.map id σ)) = (-1) ^ J.card * pminor G J) :
    IsSkew (Prod.map id σ) G := by
  have : dagger (Prod.map id σ) G = G := h.unique (funext fun J => by
      rw [pminor_dagger (Function.injective_id.prodMap σ.injective), hp, ← mul_assoc, ← mul_pow]; simp)
    ⟨fun z q => (sum_neg_distrib _).trans ((congrArg Neg.neg ((h.toSums.perm σ).col z q)).trans (h.base.alt _ _).symm),
      fun z q => (sum_neg_distrib _).trans ((congrArg Neg.neg ((h.toSums.perm σ).row z q)).trans (h.base.alt _ _).symm)⟩
  exact fun a b => neg_eq_iff_eq_neg.1 (congrFun₂ this a b)

end ArtinSoluble.G.Can
