import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.RigidMatrices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.LogarithmicDerivatives
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.GaugeFixing
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.LinearAlgebra

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G Sum
open TwistRankBound (sl den)

set_option linter.unusedSectionVars false
variable {K P P' B Z σ : Type} [Field K] [CharZero K] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] [Fintype σ] (g : Matrix (B ⊕ Z) (B ⊕ Z) K) (π : P → B) (C : Matrix P P K)

def border : Matrix (P ⊕ Z) (P ⊕ Z) K :=
  fromBlocks C (of fun w z => g (inl (π w)) (inr z)) (of fun z w => g (inr z) (inl (π w))) (of fun z y => g (inr z) (inr y))

def Rows : Prop := ∀ z₀ a a', (∀ z ≠ z₀, ∀ y ≠ z₀, g a (inr z) * g a' (inr y) = g a (inr y) * g a' (inr z)) → a = a'

structure Anchor : Prop where
  rigid : Rigid g.toBlocks₂₂
  isNotDiagonallySymmetrizable₂ : IsNotDiagonallySymmetrizable g.toBlocks₂₂
  rows : Rows g
  cols : Rows gᵀ

variable {g π C} {M N : Matrix (P ⊕ Z) (P ⊕ Z) K} {t : Z → K}

theorem Rows.ne (h : Rows g) (z₀ b) : ∃ z ≠ z₀, g (inl b) (inr z) ≠ 0 := by
  by_contra! k
  cases h z₀ (inl b) (inr z₀) fun z hz y hy => by simp [k z hz, k y hy]

theorem Rows.not_thin (h : Rows g) (s : LayerInduction.Sep π C) {X : Set (P ⊕ Z)} (hX : X.Nontrivial) {z₀} (out : ∀ z ≠ z₀, inr z ∉ X) :
    ¬ Thin (border g π C) X := fun th => by
  have col (a z) : border g π C a (inr z) = g (Sum.map π id a) (inr z) := by cases a <;> rfl
  have fib (a) (ha : a ∈ X) (a') (ha' : a' ∈ X) : Sum.map π id a = Sum.map π id a' :=
    h z₀ _ _ fun z hz y hy => by simpa only [col] using th a ha a' ha' _ (out z hz) _ (out y hy)
  obtain ⟨a, ha, a', ha', n⟩ := hX
  have e := fib a ha a' ha'
  obtain w | w := a <;> obtain x | x := a' <;> simp at e n
  · refine n (s w x e fun v hv => ?_)
    obtain ⟨z, hz, g0⟩ := h.ne z₀ (π x)
    have : C w v * g (inl (π x)) (inr z) = g (inl (π w)) (inr z) * C x v :=
      th _ ha _ ha' (inl v) (fun h => hv (by simpa using fib _ h _ ha)) _ (out z hz)
    exact mul_right_cancel₀ g0 (by rw [this, e, mul_comm])
  · exact n e

theorem ev_sl (h : (den M t).det ≠ 0) (s) : ev (pminor M) (Sum.elim s t) = (den M t).det * ev (pminor (sl M t)) s := by
  have := ev_part inl_injective (ArtinSoluble.G.slope (pminor M) (Sum.elim 0 t)) (t := Sum.elim s 0) (by simp)
  rw [elim_comp_inl] at this
  rw [TwistRankBound.pminor_sl h, this, ev_slope, TwistRankBound.ev_eq, Ring.mul_inverse_cancel_left _ _ h.isUnit, ← elim_add_add]; simp

theorem pminor_of_sl (h0 : ∀ t, (den M t).det = (den N t).det)
    (h : ∀ t, (den N t).det ≠ 0 → ∀ s, (1 + diagonal s * sl M t).det = (1 + diagonal s * sl N t).det) : pminor M = pminor N := by
  refine ev_injective fun t => by_contra fun hn => ?_
  obtain ⟨t, n1, n2⟩ := LayerInduction.near_inter (LayerInduction.reg_inv (sub_mem (LayerInduction.reg_ev _ id LayerInduction.reg_apply) (LayerInduction.reg_ev _ id LayerInduction.reg_apply)) (sub_ne_zero.2 hn)).2
    (LayerInduction.reg_inv (LayerInduction.reg_ev (x := 0) (pminor N) (fun t : P ⊕ Z → K => Sum.elim 0 (t ∘ inr))
      (Sum.forall.2 ⟨fun _ => zero_mem _, fun z => LayerInduction.reg_apply (inr z)⟩)) (by rw [TwistRankBound.ev_eq]; simp [den])).2
  rw [TwistRankBound.ev_eq] at n2
  refine n1 (sub_eq_zero.2 (?_ : ev _ t = ev _ t))
  rw [← elim_comp_inl_inr t, ev_sl n2, ev_sl ((h0 _).trans_ne n2), h0, ev_pminor, ev_pminor, h _ n2]

theorem sl_border (w x) : sl (border g π C) t w x = C w x - g (inl (π w)) (inl (π x)) + sl g t (π w) (π x) :=
  (sub_add_sub_cancel _ _ _).symm

def keep (M : Matrix (P ⊕ Z) (P ⊕ Z) K) (f : P' → P) : Matrix (P' ⊕ Z) (P' ⊕ Z) K := M.submatrix (Sum.map f id) (Sum.map f id)

theorem sl_keep (f : P' → P) (w x) : sl (keep M f) t w x = sl M t (f w) (f x) := rfl

theorem keep_border (f : P' → P) : keep (border g π C) f = border g (π ∘ f) (C.submatrix f f) := by ext (a | a) (b | b) <;> rfl

theorem pminor_keep {f : P' → P} (hf : Function.Injective f) : pminor (keep M f) = part (Sum.map f id) (pminor M) :=
  (part_pminor_eq_pminor_submatrix (hf.sumMap Function.injective_id) M).symm

theorem pminor_single (C : Matrix P P K) (w) : pminor C {w} = C w w := by simp [pminor]

namespace Anchor
variable (h : Anchor g)
include h

theorem nonempty : Nonempty Z := (Nat.card_pos_iff.1 (by have := h.rigid.four; omega)).1

theorem rigid_border (s : LayerInduction.Sep π C) (s' : LayerInduction.Sep π Cᵀ) : Rigid (border g π C) := by
  refine ⟨h.rigid.four.trans (by simp), fun X h1 h2 th => ?_⟩
  obtain ⟨z⟩ := h.nonempty
  have two {Y : Set Z} (k : ∀ z₀, ¬ ∀ z ≠ z₀, z ∉ Y) : Y.Nontrivial := by
    push Not at k
    obtain ⟨a, -, ha⟩ := k z
    obtain ⟨b, n, hb⟩ := k a
    exact ⟨b, hb, a, ha, n⟩
  refine h.rigid.no_cut (inr ⁻¹' X) (two fun _ k => h.rows.not_thin s h1 k th) (two fun _ k => h.cols.not_thin s' h2 k ?_)
    fun _ a _ a' _ b _ b' => th _ a _ a' _ b _ b'
  convert thin_transpose th using 1
  ext (a | a) (b | b) <;> rfl

theorem exists_gauge_of_pminor_eq_loewy (hM : ∀ z y, M (inr z) (inr y) = g (inr z) (inr y)) (r : Rigid (border g π C)) (e : pminor M = pminor (border g π C)) :
    ∃ d : P → K, (∀ a, d a ≠ 0) ∧ M = ArtinSoluble.G.gauge (Sum.elim d 1) (border g π C) := by
  have ne := h.nonempty
  obtain ⟨d, d0, rfl | rfl⟩ := ArtinSoluble.G.hartfiel_loewy r e
  · obtain ⟨i⟩ := ne
    have (z : Z) : d (inr z) = d (inr i) := by_contra fun n => by
      obtain ⟨a, ha, b, hb, k⟩ := h.rigid.irred {z | d (inr z) = d (inr i)} ⟨i, rfl⟩ ⟨z, n⟩
      exact hb ((mul_left_cancel₀ k (((div_eq_iff (d0 _)).1 (hM a b)).symm.trans (mul_comm _ _))).trans ha)
    have i0 := d0 (inr i)
    generalize d (inr i) = x at *
    refine ⟨fun a => d (inl a) / x, by simp [d0, i0], ?_⟩
    ext (a | a) (b | b) <;> simp [ArtinSoluble.G.gauge, this] <;> field_simp
  · exact (h.isNotDiagonallySymmetrizable₂.ne (d := d ∘ inr) (fun _ => d0 _) (Matrix.ext fun z y => (hM z y).symm)).elim

theorem unique (s : LayerInduction.Sep π C) (s' : LayerInduction.Sep π Cᵀ) {C'} (e : pminor (border g π C') = pminor (border g π C)) : C' = C := by
  obtain ⟨d, -, k⟩ := h.exists_gauge_of_pminor_eq_loewy (M := border g π C') (fun _ _ => rfl) (h.rigid_border s s') e
  obtain rfl : d = 1 := funext fun w => by
    obtain ⟨z, -, n⟩ := h.rows.ne h.nonempty.some (π w)
    simpa [ArtinSoluble.G.gauge, border, n] using congrFun₂ k (inl w) (inr z)
  ext w x
  simpa [ArtinSoluble.G.gauge, border] using congrFun₂ k (inl w) (inl x)

theorem off_fibre {C'} (e : pminor (border g π C') = pminor (border g π C)) {w x} (n : π w ≠ π x) : C' w x = C w x := by
  have i : Function.Injective (π ∘ ![w, x]) := by simp [Function.Injective, Fin.forall_fin_two, n, n.symm]
  refine congrFun₂ (h.unique (C := C.submatrix ![w, x] ![w, x]) (C' := C'.submatrix ![w, x] ![w, x])
    (fun _ _ k _ => i k) (fun _ _ k _ => i k) ?_) 0 1
  simp only [← keep_border, pminor_keep i.of_comp, e]

theorem indep {b b'} (n : b ≠ b') {x y c : K} (e : ∀ t, (den g t).det ≠ 0 → x * sl g t b' b + y * sl g t b b' = c) : x = 0 := by
  have i : Function.Injective ![b, b'] := by simp [Function.Injective, Fin.forall_fin_two, n, n.symm]
  have e0 : x * g (inl b') (inl b) + y * g (inl b) (inl b') = c := by simpa [den, sl, TwistRankBound.mid, toBlocks₁₁] using e 0
  refine CharZero.eq_neg_self_iff.1 (congrFun₂ (h.unique (C := !![0, -x; -y, 0]) (C' := !![0, x; y, 0])
    (fun _ _ k _ => i k) (fun _ _ k _ => i k) (pminor_of_sl (fun _ => rfl) fun t ht s => ?_)) 0 1)
  simp [det_fin_two, sl_border]
  linear_combination 2 * s 0 * s 1 * (e t ht - e0)

theorem exists_border [Nonempty P] (h0 : ∀ t, (den M t).det = (den g t).det)
    (h1 : ∀ w, ∃ k, ∀ t, (den g t).det ≠ 0 → sl M t w w = k + sl g t (π w) (π w)) : ∃ C, pminor (border g π C) = pminor M := by
  have loc (w) : ∃ C, pminor (keep M fun _ : Unit => w) = pminor (border g (fun _ => π w) C) := by
    obtain ⟨k, hk⟩ := h1 w
    exact ⟨of fun _ _ => k + g (inl (π w)) (inl (π w)), pminor_of_sl h0 fun t ht s => by simp [sl_keep, sl_border, hk t ht]⟩
  choose C eC using loc
  have r (w) : Rigid (border g (fun _ => π w) (C w)) := h.rigid_border (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  obtain ⟨N, eN, hN⟩ : ∃ N : Matrix (P ⊕ Z) (P ⊕ Z) K, pminor N = pminor M ∧ ∀ z y, N (inr z) (inr y) = g (inr z) (inr y) := by
    obtain ⟨w⟩ := ‹Nonempty P›
    obtain ⟨d, d0, e | e⟩ := ArtinSoluble.G.hartfiel_loewy (r w) (eC w)
    on_goal 1 => refine ⟨ArtinSoluble.G.gauge (Sum.elim 1 fun z => (d (inr z))⁻¹) M, pminor_gauge (by simp [d0]) _, fun z y => ?_⟩
    on_goal 2 => refine ⟨ArtinSoluble.G.gauge (Sum.elim 1 fun z => d (inr z)) Mᵀ, (pminor_gauge (by simp [d0]) _).trans (ArtinSoluble.G.pminor_transpose _), fun y z => ?_⟩
    all_goals
      have e' : M (inr z) (inr y) = _ := congrFun₂ e (inr z) (inr y)
      simp [ArtinSoluble.G.gauge, e', border]; field_simp [d0]
  choose d d0 hd using fun w => h.exists_gauge_of_pminor_eq_loewy (M := keep N fun _ => w) hN (r w)
    (.trans (by simp only [pminor_keep (Function.injective_of_subsingleton fun _ : Unit => w), eN]) (eC w))
  let c : P ⊕ Z → K := Sum.elim (fun w => (d w ())⁻¹) 1
  refine ⟨(ArtinSoluble.G.gauge c N).toBlocks₁₁, (congrArg _ ?_).trans ((pminor_gauge (d := c) (by simp [c, d0]) _).trans eN)⟩
  have e1 (w z) : N (inl w) (inr z) = _ := congrFun₂ (hd w) (inl ()) (inr z)
  have e2 (w z) : N (inr z) (inl w) = _ := congrFun₂ (hd w) (inr z) (inl ())
  ext (a | a) (b | b) <;> simp [ArtinSoluble.G.gauge, border, toBlocks₁₁, c, e1, e2, hN, d0]

theorem exists_normal [Nonempty P] {m : ℕ} (m0 : m ≠ 0) (hm : ∀ q, (Finset.univ.filter (π · = q)).card = m) {b : σ → Finset B → K}
    (one : ∀ i, b i ∅ = 1) (artin : ∀ s t, ev (pminor M) (Sum.elim (s ∘ π) t) = ev (pminor g) (Sum.elim ((m : K) • s) t) * ∏ i, ev (b i) s)
    (inv : ∀ w x, π x = π w → ∃ ρ, Function.Injective ρ ∧ part (Sum.map ρ id) (pminor M) = pminor M ∧ ρ w = x) :
    ∃ C, pminor (border g π C) = pminor M ∧ ∀ q q', q ≠ q' → ∑ w with π w = q, ∑ x with π x = q', C w x = m * (m * g (inl q) (inl q')) := by
  have h0 {N} (e : pminor N = pminor M) (t) : (den N t).det = (den g t).det := by
    simpa [← e, ev_at_zero, one, TwistRankBound.ev_eq] using artin 0 t
  have jet {N} (e : pminor N = pminor M) (t) (ht : (den g t).det ≠ 0) :=
    artin_jet (a' := pminor (sl N t)) (a := pminor ((m : K) • sl g t)) (π := π) det_isEmpty one fun s => by
      have := artin s t
      rw [← e, ev_sl ((h0 e t).trans_ne ht), ev_sl ht, h0 e, mul_assoc] at this
      simp only [mul_left_cancel₀ ht this, ev_pminor _ s, ev_pminor (sl g t), diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨C, e⟩ := h.exists_border (π := π) (h0 rfl) fun w => ⟨(∑ i, b i {π w}) / m, fun t ht => by
    have := (jet rfl t ht (π w) (π w)).1
    rw [Finset.sum_eq_card_nsmul (b := sl M t w w), hm, pminor_single] at this
    · simp only [nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul] at this
      field_simp; linear_combination this
    intro x hx
    obtain ⟨ρ, i, e, rfl⟩ := inv w x (Finset.mem_filter.1 hx).2
    rw [← pminor_keep i] at e
    rw [pminor_single, ← sl_keep, ← pminor_single (sl (keep M ρ) t), TwistRankBound.pminor_sl ((h0 e t).trans_ne ht), e, ← TwistRankBound.pminor_sl ((h0 rfl t).trans_ne ht), pminor_single]⟩
  refine ⟨C, e, fun q q' n => sub_eq_zero.1 (h.indep n (y := ∑ w with π w = q, ∑ x with π x = q', C x w - m * (m * g (inl q') (inl q)))
    (c := -∑ w with π w = q, ∑ x with π x = q', (C w x - g (inl q) (inl q')) * (C x w - g (inl q') (inl q)) - ∑ i, br (b i) q q') fun t ht => ?_)⟩
  have := (jet e t ht q q').2 n
  rw [Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl (g := fun x => -((C w x - g (inl q) (inl q') + sl g t q q') *
    (C x w - g (inl q') (inl q) + sl g t q' q))) fun x hx => ?_, bracket_principalMinor _ n] at this
  · simp only [add_mul, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, hm, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul] at this
    linear_combination -this
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hw
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hx
  rw [bracket_principalMinor _ (ne_of_apply_ne π n), sl_border, sl_border]

theorem scale {x y : K} (x0 : x ≠ 0) (y0 : y ≠ 0) : Anchor (of fun a b => g a b * Sum.elim (fun _ => x) (fun _ => y) b) := by
  set v : B ⊕ Z → K := Sum.elim (fun _ => x) fun _ => y
  have v0 : ∀ a, v a ≠ 0 := by simp [v, x0, y0]
  have k {a b c d x y : K} (x0 : x ≠ 0) (y0 : y ≠ 0) (e : a * x * (b * y) = c * x * (d * y)) : a * b = c * d :=
    mul_left_cancel₀ (mul_ne_zero x0 y0) (by linear_combination e)
  exact ⟨⟨h.rigid.four, fun X h1 h2 th => h.rigid.no_cut X h1 h2 fun _ a _ a' _ b _ b' => k y0 y0 (th _ a _ a' _ b _ b')⟩,
    fun d hd => h.isNotDiagonallySymmetrizable₂ d fun a b => mul_right_cancel₀ y0 ((mul_right_comm _ _ _).trans ((hd a b).trans (mul_assoc _ _ _).symm)),
    fun z₀ a a' e => h.rows z₀ a a' fun _ i _ j => k y0 y0 (e _ i _ j), fun z₀ a a' e => h.cols z₀ a a' fun _ i _ j => k (v0 a) (v0 a') (e _ i _ j)⟩

end Anchor

theorem Good.anchor {H : Type} [Group H] [Fintype H] [DecidableEq H] {G : Matrix ((B ⊕ Z) × H) ((B ⊕ Z) × H) K} (h : Good g G)
    (lg : GaugeRigidity.large (Fintype.card H) ≤ Fintype.card Z) :
    Anchor (G.submatrix (Equiv.sumProdDistrib B Z H).symm (Equiv.sumProdDistrib B Z H).symm) := by
  have r := h.restrict .inr lg
  set e := (Equiv.sumProdDistrib B Z H).symm
  have rows {g : Matrix _ _ K} {G} (hg : Base g) (hs : Can.Sums g G) (sep : Can.Sep G) : Rows (G.submatrix e e) := fun z₀ a a' k => by
    obtain ⟨q, a1, a2, -⟩ := r.new z₀.1 (Sum.elim (fun _ => z₀.1) id (e a).1) z₀.1
    obtain ⟨q', b1, b2, n⟩ := r.new z₀.1 (Sum.elim (fun _ => z₀.1) id (e a).1) q
    exact e.injective (eq_of_rows hg hs sep (inr_injective.ne n) (fun i => b2 (by rw [i]; rfl)) (fun i => a2 (by rw [i]; rfl))
      fun y y' => k (q', y) (ne_of_apply_ne Prod.fst b1) (q, y') (ne_of_apply_ne Prod.fst a1))
  exact ⟨r.rigid, r.not_symmetrizable_of_good, rows h.base h.toSums h.sep, rows h.base.transpose h.toSums.transpose h.sepT⟩

end ArtinSoluble.L.GaugeRigidity
