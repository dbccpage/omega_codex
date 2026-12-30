import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.HodgeEliasWilliamson

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Soergel
open Matrix Cartan Satake Finsupp
open Classical
variable {ι M : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [AddCommGroup M] {n : ℤ} {u u' : List C.Node} {s : C.Node} {w y : C.AffWeyl}

def std (w : C.AffWeyl) : Std w := (soergel w).1.some

theorem exists_hodge (w : C.AffWeyl) : ∃ B : Std w, B.proj.graded.Hodge := ⟨std w, ((soergel w).2 _).1.1⟩

inductive Splits (e : Mat u u) : Mat u u → (C.AffWeyl × ℤ →₀ ℤ) → Prop
  | zero : Splits e 0 0
  | add {x x' m m'} : Splits e x m → Splits e x' m' → Splits e (x + x') (m + m')
  | piece {y : C.AffWeyl} {n : ℤ} {a b} : Maps (std y).e e n a → Maps e (std y).e (-n) b → b * a = (std y).e → Splits e (a * b) (.single (y, n) 1)

structure IsGraded (t : ∀ u : List C.Node, Mat u u → ℤ → M) : Prop where
  add {u : List C.Node} {a b : Mat u u} : Deg 0 a → Deg 0 b → ∀ k, t u (a + b) k = t u a k + t u b k
  cyclic {u u' : List C.Node} {n : ℤ} {a : Mat u u'} {b : Mat u' u} : Deg n a → Deg (-n) b → ∀ k, t u' (a * b) k = t u (b * a) (k + n)

variable {t : ∀ u : List C.Node, Mat u u → ℤ → M} {e x : Mat u u} {m : C.AffWeyl × ℤ →₀ ℤ} {c : List C.Node →₀ ℤ}

theorem IsGraded.zero (h : IsGraded t) (k) : t u 0 k = 0 := by simpa using h.add (u := u) ⟨0, .zero, rfl⟩ ⟨0, .zero, rfl⟩ k

protected theorem IsGraded.wh (h : IsGraded t) (s) : IsGraded fun u a => t (s :: u) (wh s a) :=
  ⟨fun p q => by simpa using h.add (p.wh s) (q.wh s), fun p q => by simpa [whisker_mul₂] using h.cyclic (p.wh s) (q.wh s)⟩

variable (t) in
def value (k : ℤ) : (C.AffWeyl × ℤ →₀ ℤ) →ₗ[ℤ] M := linearCombination ℤ fun p => t _ (std p.1).e (k + p.2)

def reflect : (C.AffWeyl × ℤ →₀ ℤ) ≃ₗ[ℤ] (C.AffWeyl × ℤ →₀ ℤ) := Finsupp.domLCongr (.prodCongr (.refl _) (.neg _))

namespace Splits

theorem deg (h : Splits e x m) : Deg 0 x := by
  induction h with
  | zero => exact ⟨0, .zero, rfl⟩
  | add _ _ p q => exact p.add q
  | piece p q => exact p.deg.mul q.deg

theorem map (h : Splits e x m) {e' : Mat u' u'} {a b} (p : Maps e e' n a) (q : Maps e' e (-n) b) (k : b * a = e) : ∃ m, Splits e' (a * x * b) m := by
  induction h with
  | zero => exact ⟨0, by simpa using zero⟩
  | add _ _ p q => obtain ⟨⟨_, p⟩, _, q⟩ := And.intro p q; exact ⟨_, by simpa only [Matrix.mul_add, Matrix.add_mul] using p.add q⟩
  | piece f g l => exact ⟨_, by simpa only [Matrix.mul_assoc] using piece (p.mul f rfl) (g.mul q) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, k, f.left, l])⟩

protected theorem adj (h : Splits e x m) (p : IsProj e) : Splits e (adj x) (reflect m) := by
  induction h with
  | zero => simpa using zero
  | add _ _ p q => simpa using p.add q
  | piece f g l =>
    simpa [adj_mul, reflect] using piece (g.adj p (std _).proj) (by rw [neg_neg]; exact f.adj (std _).proj p) (by rw [← adj_mul, l, (std _).proj.adj])

theorem trace (h : Splits e x m) (g : IsGraded t) (k) : t u x k = value t k m := by
  induction h with
  | zero => simp [g.zero]
  | add a b p q => simp [g.add a.deg b.deg, p, q]
  | piece p q l => simp [g.cyclic p.deg q.deg, l, value]

end Splits

theorem parts_induction {P : Mat u u → Prop} {n} (h : x ∈ parts n e) (p : IsProj e) (zero : P 0) (add : ∀ {a b}, P a → P b → P (a + b))
    (mem : ∀ {y : C.AffWeyl} {a b}, y.length < n → Maps (std y).e e 0 a → Maps e (std y).e 0 b → b * a = (std y).e → P (a * b)) : P x := by
  refine AddSubmonoid.closure_induction ?_ zero (fun _ _ _ _ => add) h
  rintro _ ⟨y, B, a, lt, m, k, rfl⟩
  obtain ⟨g, q, i, j⟩ := (std y).exists_iso B
  convert mem lt (m.mul q) ((m.mul q).adj (std y).proj p) ?_ using 1
  · rw [adj_mul, ← Matrix.mul_assoc, Matrix.mul_assoc a, j, m.right]
  · rw [adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (adj a), k, q.left, i]

theorem splits_down (l : ¬birkhoff.Low s w) : Splits (wh s (std w).e) (wh s (std w).e) (.single (w, 1) 1 + .single (w, -1) 1) := by
  obtain ⟨_, _, _, _, a, b, a', b', p, q, e⟩ := (std w).descent l
  simpa only [← e] using (Splits.piece a b p).add (.piece a' b' q)

theorem exists_splits : ∀ u : List C.Node, ∃ m, Splits (1 : Mat u u) 1 m
  | [] => by
    let B : Std (1 : C.AffWeyl) := ⟨[], 1, .nil, ⟨.one, by simp, by simp⟩, by simp, by simp⟩
    obtain ⟨a, p, i, j⟩ := (std 1).exists_iso B
    exact ⟨_, by simpa only [j] using Splits.piece p (p.adj (std _).proj B.proj) i⟩
  | s :: u => by
    suffices ∀ x m, Splits (1 : Mat u u) x m → ∃ m, Splits (wh s 1) (wh s x) m from let ⟨_, h⟩ := exists_splits u; by simpa using this _ _ h
    intro x m h
    induction h with
    | zero => exact ⟨0, by simpa using .zero⟩
    | add _ _ p q => obtain ⟨⟨_, p⟩, _, q⟩ := And.intro p q; exact ⟨_, by simpa only [map_add] using p.add q⟩
    | @piece y _ _ _ p q k =>
      obtain ⟨_, h⟩ : ∃ m, Splits (wh s (std y).e) (wh s (std y).e) m := by
        by_cases l : birkhoff.Low s y
        swap; exact ⟨_, splits_down l⟩
        exact parts_induction (P := fun x => ∃ m, Splits (wh s (std y).e) x m)
          ((std y).whisker_mem_parts l (((soergel y).2 _).2 s l) (fun y _ => exists_hodge y) (Nat.lt_succ_self _)) ((std y).proj.wh s)
          ⟨_, .zero⟩ (fun ⟨_, p⟩ ⟨_, q⟩ => ⟨_, p.add q⟩) fun _ p q k => ⟨_, .piece p q k⟩
      simpa only [← whisker_mul₂, p.right] using h.map (p.wh s) (q.wh s) (by rw [← whisker_mul₂, k])

def mult (u : List C.Node) : C.AffWeyl × ℤ →₀ ℤ := (exists_splits u).choose

theorem splits_mult (u : List C.Node) : Splits (1 : Mat u u) 1 (mult u) := (exists_splits u).choose_spec

def IsTraceWordCombination (x : Mat u u) : Prop := Deg 0 x ∧ ∃ c ∈ supported ℤ ℤ {v : List C.Node | v.length % 2 = u.length % 2},
  ∀ t, IsGraded (M := ℂ) t → ∀ k, t u x k = linearCombination ℤ (t · 1 k) c

theorem isTraceWordCombination_std (w : C.AffWeyl) : IsTraceWordCombination (std w).e := by
  induction e : w.length using Nat.strong_induction_on generalizing w with | _ n ih
  subst e
  have len := (std w).red.length
  refine ⟨(std w).proj.deg, ?_⟩
  obtain rfl | ne := eq_or_ne w 1
  · obtain ⟨a, p, i, j⟩ := (std (1 : C.AffWeyl)).exists_iso ⟨[], 1, .nil, ⟨.one, by simp, by simp⟩, by simp, by simp⟩
    exact ⟨.single [] 1, single_mem_supported _ _ (by simp [len]), fun t g k => by simpa [i, j] using (g.cyclic p.deg p.deg.adj k).symm⟩
  obtain ⟨s, x, l, rfl⟩ := exists_low ne
  have up := (cell_up l).2; have len' := (std x).red.length
  obtain ⟨a, p, i, m⟩ := ((std x).exists_next l (((soergel x).2 _).2 s l) fun y _ => exists_hodge y).2 (std _)
  obtain ⟨-, c, mc, ec⟩ := ih _ (by omega) x rfl
  obtain ⟨d, c', mc', ec'⟩ := parts_induction (P := IsTraceWordCombination) m ((std x).proj.wh s) ⟨⟨0, .zero, rfl⟩, 0, zero_mem _, fun t g => by simp [g.zero]⟩
    (fun ⟨p, c, m, e⟩ ⟨q, c', m', e'⟩ => ⟨p.add q, _, add_mem m m', fun t g k => by simp [g.add p q, e t g, e' t g]⟩) fun lt p q k => by
      obtain ⟨-, c, m, e⟩ := ih _ lt _ rfl
      obtain ⟨_, -, _⟩ := p.deg
      exact ⟨p.deg.mul q.deg, c, supported_mono (fun v h => Eq.trans h (by omega)) m, fun t g n => by simp [g.cyclic p.deg q.deg, k, e t g]⟩
  refine ⟨c.mapDomain (s :: ·) - c', sub_mem (supported_comap_lmapDomain ℤ ℤ _ _ (supported_mono (fun v h => by simp at h ⊢; omega) mc))
    (by simpa [len, len', up] using mc'), fun t g k => ?_⟩
  have := g.add d (p.deg.mul p.deg.adj) k
  rw [sub_add_cancel, ec' t g, g.cyclic p.deg p.deg.adj, i, add_zero, ec _ (g.wh s)] at this
  rw [map_sub, linearCombination_mapDomain]; simp only [whisker_one] at this; exact eq_sub_of_add_eq' this.symm

def χ (y : C.AffWeyl) (u : List C.Node) (a : Mat u u) (n : ℤ) : ℂ := ∑ j : Sub u with walk u j.1 = y,
  (if u.length - y.length - 2 * excess j = n then 1 else 0) * origin (integral u ((stalks u).c j * a *ᵥ (stalks u).P j))

theorem isGraded_χ (y : C.AffWeyl) : IsGraded (χ y) := by
  have mem {u w : List C.Node} {d a} (h : IsHom (H u) (H w) d a) (j k) := integral_mem (mul_mem_word ((stalks w).c_mem j) (h.maps ((stalks u).P_mem k)) rfl)
  have key {u w : List C.Node} {i j n a b} (p : IsHom (H u) (H w) i a) (h : IsHom (H w) (H u) j b) : χ y w (a * b) n = ∑ j : Sub w with walk w j.1 = y,
      ∑ k : Sub u with walk u k.1 = y, (if w.length - y.length - 2 * excess j = n then 1 else 0) *
        (origin (integral u ((stalks u).c k * b *ᵥ (stalks w).P j)) * origin (integral w ((stalks w).c j * a *ᵥ (stalks u).P k))) := by
    refine Finset.sum_congr rfl fun j e => ?_
    simp only [← origin_mul (mem h ..) (mem p ..), ← Finset.mul_sum, ← map_sum, ← mulVec_mulVec, ← smul_eq_mul (integral u _), ← map_smul]
    congr 3; ext x
    by_cases z : (stalks w).c j x = 0
    · simp [z]
    generalize b *ᵥ _ = v
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, mulVec, dotProduct, Finset.mul_sum, smul_eq_mul]; rw [Finset.sum_comm]; congr! 1 with x'
    by_cases z' : a x x' = 0
    · simp [z']
    rw [(stalks u).expand v x', show walk u x'.1 = y by rw [← (Finset.mem_filter.1 e).2, ← (stalks w).supp j x z]; simpa [wordOf_endpoint] using (p.ep x x' z').symm]
    simp only [Finset.mul_sum]; congr! 1; ring
  refine ⟨fun _ _ k => by simp only [χ, add_mulVec, mul_add, map_add, Finset.sum_add_distrib], fun {u w n a b} ⟨i, p, _⟩ ⟨_, h, _⟩ m => ?_⟩
  rw [key p h, key h p, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : excess j = i + excess k
  · exact congrArg₂ _ (if_congr (by omega) rfl rfl) (mul_comm ..)
  · simp [origin_eq_zero (mem p j k) (by omega)]

def coeff (y : C.AffWeyl) (n : ℤ) : Hecke C →+ ℂ := .mk' (fun h => ((h y).coeff n : ℤ)) (by simp)

theorem coeff_ext {f g : Hecke C} (h : ∀ y n, coeff y n f = coeff y n g) : f = g := by ext y n; exact Int.cast_injective (h y n)

theorem coeff_single : coeff y n (.single w 1) = if y = w ∧ n = 0 then 1 else 0 := by
  obtain rfl | e := eq_or_ne y w
  exacts [by simp [coeff, AddMonoidAlgebra.one_def, -LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, eq_comm], by simp [coeff, e]]

theorem coeff_T (k) (h : Hecke C) : coeff y n ((.T k : LaurentPolynomial ℤ) • h) = coeff y (n - k) h := by
  simp only [coeff, AddMonoidHom.mk'_apply, Finsupp.smul_apply, smul_eq_mul, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

theorem refl_mul_eq {x : C.AffWeyl} : s.aff.refl * x = y ↔ x = s.aff.refl * y := by rw [← eq_inv_mul_iff_mul_eq, AffRoot.refl_inv]

theorem coeff_mulC (h : Hecke C) : coeff y n (mulC s h) = coeff (s.refl * y) n h + coeff y (n - rise s y) h := by
  have : mulC s h y = h (s.refl * y) + .T (rise s y) * h y := by
    induction h using induction_linear with
    | zero => simp
    | add _ _ p q => simp only [map_add, Finsupp.add_apply, p, q]; ring
    | single x r => simp +contextual [mulC, Finsupp.single_apply, refl_mul_eq]
  rw [← coeff_T]; simp [coeff, this]

theorem χ_one : χ y u 1 n = coeff y n (kazhdanLusztigWordProduct u) := by
  have : χ y u 1 n = ∑ j : Sub u with walk u j.1 = y, if u.length - y.length - 2 * excess j = n then 1 else 0 := by
    simp only [χ, one_mulVec, Stalks.dual, ite_true, origin_one, mul_one]
  rw [this, Finset.sum_filter]; clear this
  induction u generalizing y n with
  | nil => obtain rfl | e := eq_or_ne y 1 <;> simp [kazhdanLusztigWordProduct, coeff_single, excess, Half.codim, eq_comm, *]
  | cons s u ih =>
    have : (s.refl * y).length = y.length + rise s y ∧ (birkhoff.Low s y ∧ rise s y = 1 ∨ ¬birkhoff.Low s y ∧ rise s y = -1) := by
      unfold rise; split_ifs with l
      · exact ⟨mod_cast (cell_up l).2, .inl ⟨l, rfl⟩⟩
      · exact ⟨by have := (cell_up (birkhoff.low_mul.2 l)).2; rw [refl_mul_refl] at this; omega, .inr ⟨l, rfl⟩⟩
    rw [kazhdanLusztigWordProduct, coeff_mulC, ← ih, ← ih, Sub.sum_cons, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => if_ctx_congr (by simp [refl_mul_eq]) (fun e => if_congr ?_ rfl rfl) fun _ => rfl
    all_goals obtain ⟨k, l | l⟩ := this <;> simp [excess, Half.codim, e, l.1] <;> omega

theorem χ_std (ne : χ y _ (std w).e n ≠ if y = w ∧ n = 0 then 1 else 0) : y.length < w.length ∧ 0 < n := by
  generalize std w = B at ne
  obtain rfl | ne' := eq_or_ne y w
  · have ep (j) : walk B.D j.1 = y ↔ j = top B.D := by simpa [wordOf_endpoint] using B.red.endpoint_eq_iff_top j
    have {y D} (h : Reduced (C := C) y D) : birkhoff.codim D (top D).1 = y.length := by
      induction h with
      | nil => simp [Half.codim]
      | cons l h ih => have := h.ep_top_eq; rw [wordOf_endpoint] at this; simp [top_cons, Half.codim, ih, this, l, (cell_up l).2]
    have fix (v) : (stalks B.D).c (top _) * B.e *ᵥ v = (stalks B.D).c (top _) * v := funext fun i => mul_eq_mul_left_iff.2 <| or_iff_not_imp_right.2 fun ne => by
      obtain rfl := (ep i).1 ((Stalks.supp _ _ _ ne).trans ((ep _).2 rfl))
      exact (Fintype.sum_eq_single (top _) fun j ne => mul_eq_zero_of_left
        (by_contra fun z => ne ((B.red.endpoint_eq_iff_top j).1 ((B.proj.deg.ep z).symm.trans B.red.ep_top_eq))) _).trans (by simp [B.top])
    simp only [χ, ep, Finset.sum_filter, Fintype.sum_ite_eq', fix] at ne
    simp [Stalks.dual, excess, this B.red, (ep _).2, B.red.length, eq_comm] at ne
  obtain ⟨j, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show χ y _ B.e n ≠ 0 by simpa [ne'] using ne)
  have m := (Finset.mem_filter.1 m).2
  have := (ite_ne_right_iff.1 (left_ne_zero_of_mul ne)).1
  refine ⟨(shorter (by simpa [wordOf_endpoint, m] using B.red.le j)).resolve_left ne', by_contra fun le => ?_⟩
  have z := (B.gap ne').eq_zero B.proj (compactConj_mem_word ((stalks _).c_mem j)) (fun k ne => by rw [wordOf_endpoint]; exact ((stalks _).supp j k (by simpa using ne)).trans m) (by omega)
  have f : Satake.flip B.e = B.e.map cj := by rw [← flip_flip (B.e.map cj), ← adj_eq, B.proj.adj]
  have : Satake.flip B.e *ᵥ (stalks _).c j = 0 := funext fun k => by simpa [f, mulVec, dotProduct] using congr(cj ($z k))
  rw [← integral_flip B.proj.hom.keeps, this] at ne; simp at ne

theorem coeff_classOf : coeff y n (classOf c) = linearCombination ℤ (χ y · 1 n) c := by
  simp [classOf, linearCombination_apply, map_finsuppSum, χ_one]

theorem IsKazhdanLusztigElement.coeff_eq (h : IsKazhdanLusztigElement c w) (k : ¬(y.length < w.length ∧ 0 < n)) : coeff y n (classOf c) = χ y _ (std w).e n := by
  rw [of_not_not (mt χ_std k), ← coeff_single, ← sub_eq_zero, ← map_sub]
  exact Int.cast_eq_zero.2 (of_not_not (mt (h.lower y n) k))

theorem IsKazhdanLusztigElement.mult_eq (h : IsKazhdanLusztigElement c w) : linearCombination ℤ mult c = .single (w, 0) 1 := by
  have top {m : _ →₀ ℤ} {y : C.AffWeyl} (le : ∀ p, m p ≠ 0 → p.1.length ≤ y.length) (k) : value (χ y) (-k) m = m (y, k) := by
    have {p} (ne : m p ≠ 0) (n) : χ y _ (std p.1).e n = _ := of_not_not (mt χ_std fun h => h.1.not_ge (le p ne))
    refine (Finsupp.sum_eq_single (y, k) (fun p ne z => ?_) (by simp)).trans ?_
    · simp [this ne]; exact fun a b => (z (Prod.ext a.symm (by dsimp; omega))).elim
    · by_cases z : m (y, k) = 0
      exacts [by simp [z], by simp [this z]]
  have (y n) (le : n ≤ 0) : value (χ y) n (linearCombination ℤ mult c - .single (w, 0) 1) = 0 ∧
      value (χ y) n (reflect (linearCombination ℤ mult c - .single (w, 0) 1)) = 0 := by
    have a (u) := ((splits_mult u).trace (isGraded_χ y) n).symm
    have b (u) := (((splits_mult u).adj ⟨.one, by simp, by simp⟩).trace (isGraded_χ y) n).symm
    have := h.coeff_eq (y := y) (n := n) (by omega)
    rw [coeff_classOf, linearCombination_apply] at this
    simp only [map_sub, linearCombination_apply, map_finsuppSum, map_smul, a, b, adj_one, this]; simp [value, reflect]
  rw [← sub_eq_zero]; generalize linearCombination ℤ mult c - _ = m at this
  by_contra ne
  obtain ⟨⟨y, k⟩, ne, max⟩ := m.support.exists_max_image (·.1.length) (support_nonempty_iff.2 ne)
  simp only [mem_support_iff] at ne max
  obtain le | le := le_total 0 k
  · simpa [top max, ne] using (this y (-k) (by omega)).1
  · have := (this y (- -k) (by omega)).2
    rw [top fun p ne => max (p.1, -p.2) ne] at this; simp [reflect, ne] at this

theorem IsKazhdanLusztigElement.value_eq (h : IsKazhdanLusztigElement c w) (g : IsGraded t) (k) : t _ (std w).e k = c.sum fun u m => m • t u 1 k := by
  have := congr(value t k $h.mult_eq)
  simp only [linearCombination_apply, map_finsuppSum, map_smul, ← (splits_mult _).trace g] at this
  simp [this, value]

theorem IsKazhdanLusztigElement.coeff_classOf (h : IsKazhdanLusztigElement c w) : coeff y n (classOf c) = χ y _ (std w).e n := by
  rw [h.value_eq (isGraded_χ y), Soergel.coeff_classOf]; rfl

end ArthurParameters.Soergel
