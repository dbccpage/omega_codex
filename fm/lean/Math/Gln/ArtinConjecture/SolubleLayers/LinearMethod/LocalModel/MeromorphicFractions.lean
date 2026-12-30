import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open Filter Topology Function
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] {ι κ X Y V V' : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {Z Z' : Set X}
  {g g' w : X → ℂ_[p]}

theorem hol_le_ratOn : D.hol ≤ D.ratOn Z := fun _ h => ⟨1, one_mem _, by simp, by simpa⟩
theorem IsDen.mono (h : D.IsDen Z' g w) (l : Z ⊆ Z') : D.IsDen Z g w := ⟨h.mem, fun x k => h.ne x (l k), h.num⟩
theorem IsDen.mul {w' : X → ℂ_[p]} (h : D.IsDen Z g w) (h' : D.IsDen Z g' w') : D.IsDen Z g (w * w') :=
  ⟨mul_mem h.mem h'.mem, fun x k => mul_ne_zero (h.ne x k) (h'.ne x k), by rw [← mul_assoc]; exact mul_mem h.num h'.mem⟩
theorem ratOn_mono (h : Z ⊆ Z') : D.ratOn Z' ≤ D.ratOn Z := fun _ ⟨w, k⟩ => ⟨w, k.mono h⟩
theorem inv_mem_ratOn (hg : g ∈ D.ratOn Z) (h : ∀ x ∈ Z, g x ≠ 0) : g⁻¹ ∈ D.ratOn Z := by
  obtain ⟨w, k⟩ := hg
  refine ⟨(g * w) ^ 2, pow_mem k.num _, fun x hx => by simp [h x hx, k.ne x hx], ?_⟩
  rw [show g⁻¹ * (g * w) ^ 2 = g * w * w by ext x; simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]; field_simp]
  exact mul_mem k.num k.mem
theorem zpow_mem_ratOn (hg : g ∈ D.ratOn Z) (h : ∀ x ∈ Z, g x ≠ 0) (n : ℤ) : g ^ n ∈ D.ratOn Z := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using pow_mem hg n
  · simpa using pow_mem (inv_mem_ratOn hg h) n
theorem IsMor.comp_mem_ratOn {E : Disc p κ Y} {φ : Y → X} (h : E.IsMor D ⊤ φ) (hg : g ∈ D.ratOn Z) :
    g ∘ φ ∈ E.ratOn (φ ⁻¹' Z) :=
  let ⟨w, k⟩ := hg; ⟨w ∘ φ, h.comp_mem k.mem, fun _ => k.ne _, h.comp_mem k.num⟩

variable [DecidableEq ι] [TopologicalSpace V] [TopologicalSpace V'] {f : ι → X → ℂ_[p]} {v : V → X} {Ψ Ψ' : V → ℂ_[p]}

theorem RF.congr {u u' w' : X → ℂ_[p]} (h : D.FractionHypotheses f v Ψ u w) (h' : D.FractionHypotheses f v Ψ u' w') (e : u' * w - u * w' ∈ D.ideal f) :
    D.frac f v Ψ u' w' = D.frac f v Ψ u w := by
  simpa using h.frac_congr (A := 1) (u' := u') (w' := w') (by simp [Matrix.one_apply, ite_mem]) (by simpa) (by simpa)

theorem FractionHypotheses.isDen {u : X → ℂ_[p]} (h : D.FractionHypotheses f v Ψ u w) (e : ∀ x, w x ≠ 0 → g x * w x = u x) :
    g * (w * w) = u * w ∧ D.IsDen (v '' support Ψ) g (w * w) := by
  have : g * (w * w) = u * w := by ext x; by_cases c : w x = 0 <;> simp [c, ← mul_assoc, e]
  exact ⟨this, mul_mem h.den h.den, Set.forall_mem_image.2 fun a k => mul_ne_zero (h.ne a k) (h.ne a k), this ▸ mul_mem h.num h.den⟩

theorem RF.ok (h : D.IsRationalFractionData f v Ψ g') (k : D.IsDen (v '' support Ψ) g w) : D.FractionHypotheses f v Ψ (g * w) w :=
  ⟨h.zeros, h.smooth, h.compact, k.num, k.mem, fun a e => k.ne _ ⟨a, e, rfl⟩⟩

theorem FractionHypotheses.rationalFractionSymbol_eq {u : X → ℂ_[p]} (h : D.FractionHypotheses f v Ψ u w) (e : ∀ x, w x ≠ 0 → g x * w x = u x) :
    D.rationalFractionSymbol f v Ψ g = D.frac f v Ψ u w := by
  obtain ⟨a, b⟩ := h.isDen e
  have r : D.IsRationalFractionData f v Ψ g := ⟨h.zeros, h.smooth, h.compact, _, b⟩
  exact (RF.congr (RF.ok r b) (RF.ok r (Classical.epsilon_spec r.rat)) (ReciprocityFractions.ofEq (zero_mem _) (by ring))).trans
    (RF.congr h (RF.ok r b) (ReciprocityFractions.ofEq (zero_mem _) (by rw [a]; ring)))

namespace RF
theorem fin_smul {α : M p ι} (h : D.IsFin α) (c : ℂ_[p]) : D.IsFin (c • α) := by
  rw [← Disc.mul_const (D := D)]; exact h.mul (ReciprocityFractions.cmem c)

theorem mul_smul' {α : M p ι} (h : D.IsFin α) (hw : w ∈ D.hol) (c : ℂ_[p]) : D.mul w (c • α) = c • D.mul w α := by
  simp only [← Disc.mul_const (D := D)]
  rw [← h.mul_mul hw (ReciprocityFractions.cmem c), ← h.mul_mul (ReciprocityFractions.cmem c) hw, _root_.mul_comm]

theorem ultra : IsUltrametricDist (M p ι) := inferInstance

theorem norm_near {ε : ℝ} {α β : M p ι} (h1 : ε < 1) (h : dist α β ≤ ε * ‖β‖) : ‖α‖ = ‖β‖ := by
  have := ultra (p := p) (ι := ι)
  rcases eq_or_ne β 0 with rfl | c
  · simpa using h
  have : ‖α - β‖ < ‖β‖ := by rw [← dist_eq_norm]; nlinarith [norm_pos_iff.2 c]
  simpa [this.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne

variable (h : D.IsRationalFractionData f v Ψ g)
include h

theorem to' (k : g' ∈ D.ratOn (v '' support Ψ)) : D.IsRationalFractionData f v Ψ g' := { h with rat := k }
theorem ratOk_hol_mul (hw : w ∈ D.hol) : D.IsRationalFractionData f v Ψ (w * g) := to' h (mul_mem (hol_le_ratOn hw) h.rat)
theorem isRationalFractionData_pow (m : ι →₀ ℕ) : D.IsRationalFractionData (fun i => f i ^ (m i + 1)) v Ψ g := { h with zeros := h.zeros.pow (by simp) }
theorem eq (k : D.IsDen (v '' support Ψ) g' w) : D.rationalFractionSymbol f v Ψ g' = D.frac f v Ψ (g' * w) w := (ok h k).rationalFractionSymbol_eq fun _ _ => rfl
theorem fin : D.IsFin (D.rationalFractionSymbol f v Ψ g) := let ⟨_, k⟩ := h.rat; eq h k ▸ (ok h k).isFin

theorem mul' (hw : w ∈ D.hol) : D.mul w (D.rationalFractionSymbol f v Ψ g) = D.rationalFractionSymbol f v Ψ (w * g) := by
  obtain ⟨t, k⟩ := h.rat
  rw [eq h k, (ok h k).mul_frac hw, eq h (g' := w * g) ⟨k.mem, k.ne, by rw [mul_assoc]; exact mul_mem hw k.num⟩, mul_assoc]

theorem smul (c : ℂ_[p]) : D.rationalFractionSymbol f v Ψ (c • g) = c • D.rationalFractionSymbol f v Ψ g := (mul' h (ReciprocityFractions.cmem c)).symm.trans (Disc.mul_const _ _)

theorem kill (i : ι) : D.rationalFractionSymbol f v Ψ (f i * g) = 0 := by
  obtain ⟨t, k⟩ := h.rat
  have d {u} (hu : u ∈ D.hol) : D.IsDen _ (u * g) t := ⟨k.mem, k.ne, by rw [mul_assoc]; exact mul_mem hu k.num⟩
  rw [eq h (d (h.zeros.mem i)), RF.congr (ok h (d (zero_mem _))) (ok h (d (h.zeros.mem i)))
    (ReciprocityFractions.ofEq (ReciprocityFractions.lmul (mul_mem k.num k.mem) (ReciprocityFractions.gen i)) (by ring)), ← eq h (d (zero_mem _))]
  simpa using smul h 0

theorem transform {A : Matrix ι ι (X → ℂ_[p])} {f' : ι → X → ℂ_[p]} (hA : ∀ i j, A i j ∈ D.hol) (z : D.IsZeros f' v)
    (e : A.mulVec f = f') : D.rationalFractionSymbol f' v Ψ (A.det * g) = D.rationalFractionSymbol f v Ψ g := by
  subst e
  obtain ⟨t, k⟩ := h.rat
  have d : D.IsDen _ (A.det * g) t := ⟨k.mem, k.ne, by rw [mul_assoc]; exact mul_mem (ReciprocityFractions.det_hol hA) k.num⟩
  have h' : D.IsRationalFractionData (A.mulVec f) v Ψ g := { h with zeros := z }
  rw [eq h k, eq h' d]
  exact (ok h k).frac_congr hA (ok h' d) (ReciprocityFractions.ofEq (zero_mem _) (by ring))

theorem cancel (m b : ι →₀ ℕ) : D.rationalFractionSymbol (fun i => f i ^ ((m + b) i + 1)) v Ψ ((∏ i, f i ^ b i) * g) =
    D.rationalFractionSymbol (fun i => f i ^ (m i + 1)) v Ψ g := by
  rw [← Matrix.det_diagonal]
  exact transform (isRationalFractionData_pow h m) (by simp [Matrix.diagonal_apply, ite_mem, pow_mem (h.zeros.mem _)]) (isRationalFractionData_pow h _).zeros
    (funext fun i => by rw [Matrix.mulVec_diagonal, Finsupp.add_apply]; ring)

theorem congr' (hw : w ∈ D.hol) (h0 : ∀ a, Ψ a ≠ 0 → w (v a) ≠ 0) (e : ∀ x, w x ≠ 0 → g' x = g x) :
    D.rationalFractionSymbol f v Ψ g' = D.rationalFractionSymbol f v Ψ g := by
  obtain ⟨t, k⟩ := h.rat
  have k := k.mul (g' := 1) ⟨hw, Set.forall_mem_image.2 h0, by simpa⟩
  rw [eq h k]
  exact (ok h k).rationalFractionSymbol_eq fun x c => by rw [e x (right_ne_zero_of_mul c)]; rfl

theorem inv_cancel (hw : w ∈ D.ratOn (v '' support Ψ)) (h0 : ∀ a, Ψ a ≠ 0 → w (v a) ≠ 0) :
    D.rationalFractionSymbol f v Ψ (w * (w⁻¹ * g)) = D.rationalFractionSymbol f v Ψ g :=
  let ⟨_, k⟩ := hw
  congr' h k.num (fun a c => mul_ne_zero (h0 a c) ((ok h k).ne a c)) fun x c => mul_inv_cancel_left₀ (left_ne_zero_of_mul c) (g x)

theorem exists_inv (hw : w ∈ D.hol) (h0 : ∀ a, Ψ a ≠ 0 → w (v a) ≠ 0) :
    ∃ t ∈ D.hol, ∀ g' ∈ D.ratOn (v '' support Ψ), D.rationalFractionSymbol f v Ψ (t * w * g') = D.rationalFractionSymbol f v Ψ g' := by
  obtain ⟨e, e1, rfl⟩ := h.zeros.exists_step h.smooth h.compact
  obtain ⟨t, t1, t2⟩ := h.zeros.exists_inverse e1 hw h0
  refine ⟨t, t1, fun g' hg => ?_⟩
  have m := mul_mem t1 hw
  rw [← mul' (to' h hg) m]
  obtain ⟨_, k⟩ := hg
  obtain ⟨e', u, u1, s, ev, -, r⟩ := (ok h k).isFrac
  rw [eq h k]
  exact (r.mul m).unique (r.congr (ReciprocityFractions.ofEq (ReciprocityFractions.lmul u1 (add_mem t2 (ReciprocityFractions.lmul (sub_mem m (one_mem _))
    (h.zeros.step_unique s e1 ev)))) (by ring)))

theorem exists_hol : ∃ u ∈ D.hol, D.rationalFractionSymbol f v Ψ g = D.rationalFractionSymbol f v Ψ u ∧
    ∀ g' ∈ D.ratOn (v '' support Ψ), D.rationalFractionSymbol f v Ψ (g * g') = D.rationalFractionSymbol f v Ψ (u * g') := by
  obtain ⟨w, k⟩ := h.rat
  obtain ⟨t, t1, t2⟩ := exists_inv h k.mem (ok h k).ne
  have H (g') (hg : g' ∈ D.ratOn (v '' support Ψ)) : D.rationalFractionSymbol f v Ψ (g * g') = D.rationalFractionSymbol f v Ψ (t * (g * w) * g') :=
    (t2 _ (mul_mem h.rat hg)).symm.trans (congrArg _ (by ring))
  exact ⟨_, mul_mem t1 k.num, by simpa using H 1 (one_mem _), H⟩

theorem add (hg : g' ∈ D.ratOn (v '' support Ψ)) : D.rationalFractionSymbol f v Ψ (g + g') = D.rationalFractionSymbol f v Ψ g + D.rationalFractionSymbol f v Ψ g' := by
  obtain ⟨⟨w, k⟩, w', k'⟩ := And.intro h.rat hg
  obtain ⟨t, t1, t2⟩ := exists_inv h (k.mul k').mem (ok h (k.mul k')).ne
  have a := mul_mem t1 (k.mul k').num
  have b := mul_mem t1 (k'.mul k).num
  have o := to' h (one_mem _)
  have := (fin o).add_mul a b
  rw [mul' o a, mul' o b, mul' o (add_mem a b)] at this
  rw [← t2 _ h.rat, ← t2 _ hg, ← t2 _ (add_mem h.rat hg)]
  exact (congrArg _ (by ring)).trans (this.trans (congrArg₂ _ (congrArg _ (by ring)) (congrArg _ (by ring))))

theorem den_union (h' : D.IsRationalFractionData f v Ψ' g) : ∃ w, D.IsDen (v '' (support Ψ ∪ support Ψ')) g w := by
  obtain ⟨⟨w, k⟩, w', k'⟩ := And.intro h.rat h'.rat
  obtain ⟨e, e1, e2⟩ := h.zeros.exists_step (h.smooth.comp fun x => x / x) (h.compact.comp_left (g := fun x : ℂ_[p] => x / x) (by simp))
  have m := sub_mem (one_mem _) e1.mem
  refine ⟨w * e + w' * (1 - e), add_mem (mul_mem k.mem e1.mem) (mul_mem k'.mem m), Set.forall_mem_image.2 fun a ha => ?_, ?_⟩
  · have : e (v a) = Ψ a / Ψ a := congrFun e2 a
    by_cases c : Ψ a = 0
    · simpa [this, c] using (ok h' k').ne a (ha.resolve_left (not_not.2 c))
    · simpa [this, c] using (ok h k).ne a c
  · rw [_root_.mul_add, ← mul_assoc, ← mul_assoc]; exact add_mem (mul_mem k.num e1.mem) (mul_mem k'.num m)

theorem add_left (h' : D.IsRationalFractionData f v Ψ' g) : D.rationalFractionSymbol f v (Ψ + Ψ') g = D.rationalFractionSymbol f v Ψ g + D.rationalFractionSymbol f v Ψ' g := by
  obtain ⟨w, k⟩ := den_union h h'
  have a := k.mono (Set.image_mono Set.subset_union_left)
  have b := k.mono (Set.image_mono Set.subset_union_right)
  rw [eq h a, eq h' b, ← (ok h a).frac_add (ok h' b)]
  exact eq (Ψ := Ψ + Ψ') ⟨h.zeros, h.smooth.add h'.smooth, h.compact.add h'.compact, one_mem _⟩ (k.mono (Set.image_mono (support_add Ψ Ψ')))

omit h in
theorem perturb {P r : ι → X → ℂ_[p]} (hP : D.IsSys P) (hr : ∀ i, r i ∈ D.int) : D.IsSys (P + (p : ℂ_[p]) • r) := by
  obtain ⟨h1, ε, hε, a, A, -, n1, n2⟩ := hP
  refine ⟨fun i => add_mem (h1 i) (Div.smul_mem (natCast_mem _ _) (hr i)), max ε ‖(p : ℂ_[p])‖, max_lt hε Div.p_lt, a, A, by positivity, n1, fun i x => ?_⟩
  have : ‖A.mulVec r i x‖ ≤ 1 := Div.le_one (sum_mem fun j _ => mul_mem (n1 i j) (hr j)) x
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
  rw [← sub_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (n2 i x) (by simpa using mul_le_of_le_one_right (norm_nonneg (p : ℂ_[p])) this))

theorem model : ∃ Q, ∃ d ∈ D.hol, D.IsSys Q ∧ (∀ a, Ψ a ≠ 0 → d (v a) ≠ 0 ∧ ∀ i, Q i (v a) = 0) ∧
    ∀ u ∈ D.hol, D.rationalFractionSymbol f v Ψ u = D.mul (u * d) (D.inv Q) := by
  have o : D.FractionHypotheses f v Ψ 1 1 := ⟨h.zeros, h.smooth, h.compact, one_mem _, one_mem _, by simp⟩
  obtain ⟨e, t, -, -, ev, et, r⟩ := o.isFrac
  have e0 (a) (ha : Ψ a ≠ 0) : (e * t) (v a) ≠ 0 := by
    have := ReciprocityFractions.vanish et (h.zeros.zero · a)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply] at this ⊢
    exact fun c => ha (by rw [← ev, comp_apply]; linear_combination c - this)
  generalize e * t = s at r e0
  obtain ⟨-, hs, P, k, A, hP, hA, hk, E, sP, -⟩ := id r
  choose n r' r1 r2 using fun i => (hP.pow fun _ => 2).exists_rem (hP.pow _).1 (h.zeros.mem i) fun _ => Div.exists_pow_mul_mem_integers₂ _
  choose q q1 q2 using fun i => Div.mem_ideal.1 (sub_mem (Div.ideal_gen i) (Div.ideal_smul (p : ℂ_[p]) (r2 i)))
  have hQ := perturb (hP.pow fun _ => 2) r1
  have eQ (i) : ((fun i => P i ^ 2) + (p : ℂ_[p]) • r') i = (p : ℂ_[p]) ^ (n i + 1) • f i + ∑ j, q i j * P j ^ 2 := by
    rw [← q2, Pi.add_apply, Pi.smul_apply]; module
  generalize (fun i => P i ^ 2) + (p : ℂ_[p]) • r' = Q at hQ eQ
  have kh := Div.cut_hol hP hk
  let B : Matrix ι ι (X → ℂ_[p]) := .diagonal (fun i => (p : ℂ_[p]) ^ (n i + 1) • k) + Matrix.of (fun i j => q i j * P j) * A
  have hB (i j) : B i j ∈ D.hol := add_mem (by simp [Matrix.diagonal_apply, ite_mem, Div.smul_hol _ kh])
    (Div.mat_mul (fun i j => mul_mem (q1 i j) (Div.sys_hol hP j)) hA i j)
  have c : Div.Cut D f Q k B := ⟨hQ, kh, hB, fun i => by
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec, ← funext E, eQ, _root_.mul_add,
      Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by simp only [Matrix.of_apply]; ring)⟩
  have hd := mul_mem hs (ReciprocityFractions.det_hol hB)
  refine ⟨Q, _, hd, hQ, fun a ha => ?_, fun u hu => ?_⟩
  · have P0 (i) : P i (v a) = 0 := (mul_eq_zero.1 (ReciprocityFractions.vanish (sP i) (h.zeros.zero · a))).resolve_left (e0 a ha)
    have k1 : k (v a) = 1 := sub_eq_zero.1 (ReciprocityFractions.vanish hk P0)
    refine ⟨mul_ne_zero (e0 a ha) ?_, by simp [eQ, P0, h.zeros.zero]⟩
    have : (Pi.evalRingHom _ (v a)).mapMatrix B = .diagonal fun i => (p : ℂ_[p]) ^ (n i + 1) := by
      ext i j; simp [B, Matrix.diagonal_apply, Matrix.mul_apply, P0, k1, ite_apply]
    refine ((Pi.evalRingHom _ (v a)).map_det B).trans_ne ?_
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ Div.p_ne
  · rw [hQ.isFin.mul_mul hu hd, ← Div.res_eq r c (Div.ideal_trans sP hk), ← o.rationalFractionSymbol_eq (g := 1) (by simp),
      mul' (to' h (one_mem _)) hu, _root_.mul_one]

theorem ne_zero {a : V} (hΨ : Ψ a ≠ 0) (hg : g (v a) ≠ 0) : D.rationalFractionSymbol f v Ψ g ≠ 0 := fun z => by
  obtain ⟨Q, d, hd, hQ, v0, H⟩ := model h
  obtain ⟨w, k⟩ := h.rat
  have : D.rationalFractionSymbol f v Ψ (g * w) = 0 := by
    rw [_root_.mul_comm, ← mul' h k.mem, z]; simpa using mul_smul' (fin h) k.mem 0
  obtain ⟨r, -, hr⟩ := (hQ.norm_le_iff (mul_mem k.num hd) 0).1 (by simp [← H _ k.num, this])
  simpa [hg, (v0 a hΨ).1, (ok h k).ne a hΨ] using ReciprocityFractions.vanish hr (v0 a hΨ).2

def nearOne {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : Submonoid (X → ℂ_[p]) where
  carrier := {t | t ∈ D.ratOn (v '' support Ψ) ∧ ∀ g ∈ D.ratOn (v '' support Ψ),
    dist (D.rationalFractionSymbol f v Ψ (t * g)) (D.rationalFractionSymbol f v Ψ g) ≤ ε * ‖D.rationalFractionSymbol f v Ψ g‖}
  one_mem' := ⟨(to' h (one_mem _)).rat, fun _ _ => by simp only [_root_.one_mul, dist_self]; positivity⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun g hg => by
    have := a.2 _ (mul_mem b.1 hg)
    rw [norm_near h1 (b.2 g hg), ← mul_assoc] at this
    exact (ultra.dist_triangle_max _ _ _).trans (max_le this (b.2 g hg))⟩

theorem zpow_near (hw : w ∈ D.hol) (h1 : ∀ a, Ψ a ≠ 0 → ‖w (v a)‖ = 1) {c : ℂ_[p]} (c0 : 0 < ‖c‖) (c1 : ‖c‖ < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℤ, ↑N ∣ n → w ^ n ∈ nearOne h c0.le c1 := by
  obtain ⟨Q, d, hd, hQ, v0, H⟩ := model h
  have d0 (a ha) := (v0 a ha).1
  have R {u} (hu : u ∈ D.hol) : u ∈ D.ratOn (v '' support Ψ) := hol_le_ratOn hu
  have o : D.FractionHypotheses f v Ψ 1 d := ⟨h.zeros, h.smooth, h.compact, one_mem _, hd, d0⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 (o.tendsto_frac hw h1) _ c0).exists
  refine ⟨_, N.factorial_pos, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [zpow_mul, zpow_natCast]
  have t1 := pow_mem hw N.factorial
  have t0 (a) (ha : Ψ a ≠ 0) : (w ^ N.factorial) (v a) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one (h1 a ha)))
  generalize w ^ N.factorial = t at *
  have ti := inv_mem_ratOn (R t1) (Set.forall_mem_image.2 t0)
  have di := inv_mem_ratOn (R hd) (Set.forall_mem_image.2 d0)
  have ts := sub_mem ti (one_mem _)
  have sub {g} (hg : g ∈ D.ratOn (v '' support Ψ)) : dist (D.rationalFractionSymbol f v Ψ (t⁻¹ * g)) (D.rationalFractionSymbol f v Ψ g) = ‖D.rationalFractionSymbol f v Ψ ((t⁻¹ - 1) * g)‖ := by
    rw [show t⁻¹ * g = (t⁻¹ - 1) * g + g by ring, add (to' h (mul_mem ts hg)) hg, dist_eq_norm, add_sub_cancel_right]
  rw [← o.rationalFractionSymbol_eq (g := d⁻¹) fun x => inv_mul_cancel₀, ← FractionHypotheses.rationalFractionSymbol_eq (w := d * t) (g := (d * t)⁻¹)
    { o with den := mul_mem hd t1, ne := fun a k => mul_ne_zero (d0 a k) (t0 a k) } fun x => inv_mul_cancel₀, mul_inv_rev, sub di] at hN
  obtain ⟨s, s1, s2, s3⟩ := exists_hol (to' h (mul_mem ts di))
  rw [s2, H s s1] at hN
  obtain ⟨r, r1, r2⟩ := (hQ.norm_le_iff (mul_mem s1 hd) c).1 hN.le
  have A : t⁻¹ ∈ nearOne h c0.le c1 := ⟨ti, fun g hg => by
    obtain ⟨u, u1, u2, u3⟩ := exists_hol (to' h hg)
    have m := Div.smul_hol c (mul_mem (mem_hol r1) u1)
    rw [sub hg, ← inv_cancel (to' h (mul_mem ts hg)) (R hd) d0, show d * (d⁻¹ * ((t⁻¹ - 1) * g)) = (t⁻¹ - 1) * d⁻¹ * (g * d) by ring,
      s3 _ (mul_mem hg (R hd)), mul_left_comm, u3 _ (R (mul_mem s1 hd)), H _ (mul_mem u1 (mul_mem s1 hd)),
      Div.inv_congr hQ (mul_mem m hd) (ReciprocityFractions.ofEq (ReciprocityFractions.lmul (mul_mem u1 hd) r2) (by simp only [Algebra.smul_def]; ring)), ← H _ m,
      smul (ratOk_hol_mul (to' h (R u1)) (mem_hol r1)), ← mul' (to' h (R u1)) (mem_hol r1), norm_smul, u2]
    exact mul_le_mul_of_nonneg_left (by simpa using Disc.norm_mul_le (mem_hol r1) (Div.le_one r1) _) c0.le⟩
  have B : t ∈ nearOne h c0.le c1 := ⟨R t1, fun g hg => by
    have := A.2 _ (mul_mem (R t1) hg)
    rwa [← norm_near c1 this, mul_left_comm, inv_cancel (to' h hg) (R t1) t0, dist_comm] at this⟩
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using pow_mem B n
  · simpa using pow_mem A n

end RF
end ArtinSoluble.C.Rec.Disc
