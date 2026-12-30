import Gln.GaussianModel.AllRanks.Limit.ToricClasses.ToricDivisors

noncomputable section

namespace Grand.Limit.Build

open Pointwise
open Chow (of)

variable {E P : Type} [AddCommGroup E] [Divisors P] {n k : ℕ} {D H H' : Val E → ℝ} {C t t' : ℝ} {x y : Chow E}

open Polynomial in
variable (E) in
theorem exists_part (d : ℕ) : ∃ π : Chow E →ₗ[ℝ] Chow E, ∀ k (D : Fin k → Val E → ℝ), π (∏ i, of (D i)) = if d = k then ∏ i, of (D i) else 0 := by
  have h : Chow.Obeys fun D : Val E → ℝ => Polynomial.C (of D) * X :=
    ⟨fun a b => by simp [Chow.of_add a b, add_mul], by simp, fun D _ _ z => by
      rw [Finset.prod_mul_distrib, ← map_prod, Chow.prod_eq_zero (by simpa using z)]; simp⟩
  have e (D : Val E → ℝ) : h.lift (of D) = Polynomial.C (of D) * X := (em (IsToric D)).elim h.lift_of fun t => by simp [Chow.of_eq_zero_of_not_isToric t]
  refine ⟨(lcoeff (Chow E) d).restrictScalars ℝ ∘ₗ h.lift.toLinearMap, fun k D => ?_⟩
  change (h.lift _).coeff d = _
  rw [map_prod, Finset.prod_congr rfl fun i _ => e (D i), Finset.prod_mul_distrib, ← map_prod, Fin.prod_const, coeff_C_mul_X_pow]

def gen (H : Val E → ℝ) : Set (Chow E) := of '' {u | Toric.Dominates H u}

theorem gen_pow_mono (h : IsPolytope (H' - H)) (hy : y ∈ gen H ^ k) : y ∈ gen H' ^ k :=
  Set.pow_subset_pow_left (Set.image_mono fun _ d => Toric.Dominates.mono d h) hy

variable (E) in
def toricNef : Subsemiring (Chow E) := .closure (of '' {H | IsPolytope H})

theorem of_mem_nef (h : IsPolytope H) : of H ∈ toricNef E := Subsemiring.subset_closure ⟨H, h, rfl⟩

theorem num_nef_nonneg {d : ℕ} (Y : Numbers E d) (h : IsPolytope H) (hx : x ∈ toricNef E) : 0 ≤ Y.num (of H * x) := by
  refine AddSubmonoid.closure_induction (motive := fun x _ => 0 ≤ Y.num (of H * x)) (fun y hy => ?_) (by simp)
    (fun x y _ _ a b => by simpa [mul_add] using add_nonneg a b) (Subsemiring.mem_closure_iff.1 hx)
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
  choose Δ a b using fun i : Fin l.length => hl l[i.1] (List.getElem_mem _)
  obtain ⟨φ, -, v⟩ := h.exists_vertex 0
  simpa [b, Chow.of_sub_unit h.toric] using Y.nonneg (D := fun G => H G - G φ) (fun G => sub_nonneg.2 (v G)) a

namespace Model

variable (m : Model E n P)

def HodgeSumLeCost (H : Val E → ℝ) (x : Chow E) (t : ℝ) : Prop := ∃ (A : Type) (_ : Fintype A) (α : A → ℝ) (D : A → Val E → ℝ) (y : A → Chow E),
  (∀ a, 0 ≤ D a ∧ Toric.Dominates H (D a) ∧ y a ∈ gen H ^ n) ∧ x = ∑ a, α a • (of (D a) * y a) ∧ ∑ a, |α a| * √(m.deg H (D a)) ≤ t

def Small (C : ℝ) (x : Chow E) (t : ℝ) : Prop :=
  ∃ H', IsPolytope H' ∧ m.ToricDivisorBoundedBy H' (C * t) ∧ ∀ H M, IsPolytope (H - H') → 1 ≤ M → m.ToricDivisorBoundedBy H M → m.HodgeSumLeCost H x (M ^ n * (C * t))

variable {m}

theorem HodgeSumLeCost.mono (h : m.HodgeSumLeCost H x t) (l : t ≤ t') : m.HodgeSumLeCost H x t' := let ⟨A, i, α, D, y, a, b, c⟩ := h; ⟨A, i, α, D, y, a, b, c.trans l⟩

theorem HodgeSumLeCost.add (h : m.HodgeSumLeCost H x t) (h' : m.HodgeSumLeCost H y t') : m.HodgeSumLeCost H (x + y) (t + t') :=
  let ⟨A, _, α, D, y, a, b, c⟩ := h; let ⟨A', _, α', D', y', a', b', c'⟩ := h'
  ⟨A ⊕ A', inferInstance, Sum.elim α α', Sum.elim D D', Sum.elim y y', Sum.forall.2 ⟨a, a'⟩, by simp [b, b'], by simpa using add_le_add c c'⟩

theorem Small.zero (h : 0 ≤ C * t) : m.Small C 0 t :=
  ⟨0, .zero, .zero h, fun _ M _ _ _ => ⟨Empty, inferInstance, 0, 0, 0, nofun, rfl, mul_nonneg (by positivity) h⟩⟩

theorem Small.add (h : m.Small C x t) (h' : m.Small C y t') : m.Small C (x + y) (t + t') :=
  let ⟨_, a, b, c⟩ := h; let ⟨_, a', b', c'⟩ := h'
  ⟨_, a.add a', mul_add C t t' ▸ b.add b', fun H M p o l => ((c H M (by convert p.add a' using 1; abel) o l).add
    (c' H M (by convert p.add a using 1; abel) o l)).mono (by linarith)⟩

variable (m) [Module ℚ E]

theorem exists_dominates (hy : y ∈ m.ball ^ k) : ∃ H, IsPolytope H ∧ m.ToricDivisorBoundedBy H (2 * k) ∧ y ∈ gen H ^ k := by
  induction k generalizing y with
  | zero => exact ⟨0, .zero, .zero (by simp), hy⟩
  | succ k ih =>
    obtain ⟨y, hy, _, ⟨D, h, rfl⟩, rfl⟩ := hy
    obtain ⟨H, p, l, g⟩ := ih hy
    obtain ⟨H', l', d⟩ := Dom.dominates h
    exact ⟨H' + H, d.isPolytope.add p, (l'.add l).mono (by push_cast; linarith),
      Set.mul_mem_mul (gen_pow_mono (by simpa using d.isPolytope) g) ⟨D, d.add_right p, rfl⟩⟩

theorem small_term : ∃ C ≥ 1, ∀ {D y} {c J t : ℝ}, 0 ≤ D → 1 ≤ J → m.Dom D 1 → m.ToricDivisorBoundedBy D (J ^ (2 * n + 2))⁻¹ → y ∈ m.ball ^ n → 0 < t → t ≤ 1 →
    |c| ≤ t ^ (2 * n + 2) * J ^ (n + 1) → m.Small C (c • (of D * y)) t := by
  obtain ⟨C, o, hC⟩ := m.deg_le
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨2 * C + 4 * (n + 1), by linarith, fun {D y c J t} pos hJ d l hy t0 t1 hc => ?_⟩
  obtain ⟨H₁, l₁, d₁⟩ := d.dominates
  obtain ⟨H₂, p₂, l₂, g⟩ := m.exists_dominates hy
  obtain ⟨u, du, rfl⟩ := mem_image_pow.1 g
  obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_two_mul_self t0)
  have q0 := t0.trans a
  have q1 : 0 ≤ q := mod_cast q0.le
  have dD := (d₁.add_right p₂).smul q1
  refine ⟨_, dD.isPolytope, ((l₁.add l₂).smul q0.le).mono (by nlinarith), fun H M p hM lH => ?_⟩
  refine ⟨Unit, inferInstance, fun _ => c / q ^ (n + 1), fun _ => (q : ℝ) • D, fun _ => ∏ i, of ((q : ℝ) • u i), fun _ => ⟨smul_nonneg q0.le pos, dD.mono p,
    mem_image_pow.2 ⟨_, fun i => ((add_comm H₂ H₁ ▸ Toric.Dominates.add_right (du i) d₁.isPolytope).smul q1).mono p, rfl⟩⟩, ?_, ?_⟩
  · simp only [Chow.of_ratCast_smul d.toric, Chow.of_ratCast_smul (Toric.Dominates.toric (du _)), Finset.prod_smul, Fin.prod_const, smul_mul_smul, smul_smul,
      ← pow_succ', div_mul_cancel₀ _ (pow_pos q0 _).ne', Fintype.sum_unique]
  have e := hC (r := 2 / J ^ (n + 1)) (by simpa only [sub_add_cancel] using p.add dD.isPolytope) hM lH (by positivity) <| (l.smul q0.le).mono <|
    (mul_le_mul_of_nonneg_right (by linarith : (q : ℝ) ≤ 4) (by positivity)).trans_eq (by ring)
  have f : |c / q ^ (n + 1)| ≤ t * J ^ (n + 1) := by
    rw [abs_div, abs_of_pos (pow_pos q0 _), div_le_iff₀ (pow_pos q0 _)]
    calc _ ≤ t ^ (n + 1) * J ^ (n + 1) * t ^ (n + 1) := hc.trans_eq (by ring)
      _ ≤ _ := by gcongr; exact pow_le_of_le_one t0.le t1 n.succ_ne_zero
  rw [Fintype.sum_unique]
  calc _ ≤ t * J ^ (n + 1) * (C * M ^ n * (2 / J ^ (n + 1))) := by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, e⟩
    _ = M ^ n * (2 * C * t) := by field_simp
    _ ≤ _ := by gcongr; linarith

theorem small : ∃ C ≥ 1, ∀ x ∈ Submodule.span ℝ (Set.range fun D : Fin (n + 1) → Val E → ℝ => ∏ i, of (D i)), ∀ δ ≤ 1, ‖m.gauge.inc x‖ < δ →
    ∃ t ≤ δ, m.Small C x t := by
  obtain ⟨C, o, hC⟩ := m.small_term
  obtain ⟨π, hπ⟩ := exists_part E (n + 1)
  refine ⟨2 * C, by linarith, fun x hx δ hδ l => ?_⟩
  rw [← show π x = x from LinearMap.eqOn_span (g := .id) (Set.forall_mem_range.2 fun D => by simp [hπ]) hx]
  refine m.gauge.price_gauge_induction_of_norm_lt (Q := fun x t => m.Small (2 * C) (π x) t) ?_ (fun x y t t' a b => map_add π x y ▸ a.add b) l hδ
  intro s hs c t t0 t1 hc
  have z : m.Small (2 * C) 0 t := .zero (by positivity)
  obtain rfl | ⟨k, c', J, D, y, hJ, d, l, hy, b, rfl⟩ := hs
  · simpa [show π 1 = 0 by simpa using hπ 0 0]
  have e : π (of D * y) = if n = k then of D * y else 0 := by
    obtain ⟨F, -, rfl⟩ := mem_image_pow.1 hy
    simpa [Fin.prod_univ_succ] using hπ _ (Fin.cons D F)
  obtain rfl | ne := eq_or_ne n k
  swap
  · simpa [e, ne]
  obtain rfl | t0 := t0.eq_or_lt
  · simpa [show c = 0 by simpa [m.gauge.e_pos.ne'] using hc]
  have key {D : Val E → ℝ} {a : ℝ} (d : m.Dom D 1) (l : m.ToricDivisorBoundedBy D (J ^ (2 * n + 2))⁻¹) (ha : |a| = |c| * |c'|) : m.Small C (a • (of (D ⊔ 0) * y)) t :=
    hC le_sup_right hJ (by simpa using d.sup (.zero le_rfl)) (l.sup (.zero (by positivity))) hy t0 t1
      (ha.trans_le (mul_le_mul hc (b (by omega)) (abs_nonneg _) (by positivity)))
  have s := (key (a := c * c') d l (abs_mul ..)).add (key (a := -(c * c')) d.neg l.neg (by simp))
  rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, ← sub_mul, ← Chow.of_sub (d.toric.sup .zero) (d.neg.toric.sup .zero),
    show D ⊔ 0 - -D ⊔ 0 = D from posPart_sub_negPart D] at s
  simpa only [Small, map_smul, e, ite_true, smul_smul, show 2 * C * t = C * (t + t) by ring] using s

theorem deg_add_le (d : Toric.Dominates H D) (p : IsPolytope H') : m.deg (H + H') D ≤ m.deg H D + 2 * n * m.deg (H + H') H' := by
  have a := of_mem_nef d.isPolytope
  have b := of_mem_nef p
  have c := Chow.of_sub d.isPolytope.toric d.toric ▸ of_mem_nef d.2
  have key (k : ℕ) : ∃ w ∈ toricNef E, of D * (of H + of H') ^ k + of H' * w = of D * of H ^ k + k • (of H' * (of H + of H') ^ k) := by
    induction k with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, e⟩ := ih
      exact ⟨_, add_mem (mul_mem a hw) (mul_mem (pow_mem (add_mem a b) k) (add_mem c (nsmul_mem b (k + 1)))), by linear_combination of H * e⟩
  obtain ⟨w, hw, e⟩ := key (2 * n - 1)
  have e := congrArg m.Y.num e
  rw [map_add, map_add, map_nsmul, nsmul_eq_mul] at e
  simp only [deg, Chow.of_add d.isPolytope.toric p.toric]
  have l : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := mod_cast Nat.sub_le ..
  linarith [num_nef_nonneg m.Y p hw, mul_le_mul_of_nonneg_right l (num_nef_nonneg m.Y p (pow_mem (add_mem a b) (2 * n - 1)))]

theorem toric_sign : ∃ c ≥ 0, ∀ {A B : Type} [Fintype A] [Fintype B] {H : Val E → ℝ} {α : A → ℝ} {D : A → Val E → ℝ} {u : A → Fin n → Val E → ℝ}
    {β : B → ℝ} {v : B → Fin n → Val E → ℝ} {L δ : ℝ}, 1 ≤ L → ∑ a, |α a| ≤ L → ∑ b, |β b| ≤ L → 0 < δ → δ ≤ 1 → IsPolytope H → m.ToricDivisorBoundedBy H L →
    (∀ a, 0 ≤ D a) → (∀ a, Toric.Dominates H (D a)) → (∀ a i, Toric.Dominates H (u a i)) → (∀ b i, Toric.Dominates H (v b i)) →
    ‖m.gauge.inc (of H * (∑ b, β b • ∏ i, of (v b i)) - ∑ a, α a • (of (D a) * ∏ i, of (u a i)))‖ < δ ^ 2 →
    -(c * (∑ a, |α a| * √(m.deg H (D a)) + δ * L ^ (n + 1)) ^ 2) ≤ (-1) ^ n * m.Y.num ((∑ b, β b • ∏ i, of (v b i)) ^ 2) := by
  obtain ⟨c, sign⟩ := m.signed
  obtain ⟨C, o, hC⟩ := m.small
  obtain ⟨K, k1, hK⟩ := m.deg_le
  have n1 : (1 : ℝ) ≤ n := mod_cast m.pos
  obtain ⟨W, hW⟩ : ∃ W, W = (2 * C) ^ n * ((2 * n + 1) * K * C + C) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨|c| * (1 + W) ^ 2, by positivity, fun {A B _ _ H α D u β v L δ} hL hα hβ δ0 δ1 p l pos dD du dv small => ?_⟩
  have mem (D : Val E → ℝ) (F : Fin n → Val E → ℝ) : of D * ∏ i, of (F i) ∈ Submodule.span ℝ (Set.range fun D : Fin (n + 1) → Val E → ℝ => ∏ i, of (D i)) :=
    Submodule.subset_span ⟨Fin.cons D F, by simp [Fin.prod_univ_succ]⟩
  have δ2 : δ ^ 2 ≤ 1 := pow_le_one₀ δ0.le δ1
  obtain ⟨t, ht, H', p', l', cost⟩ := hC _ (by
    simp only [Finset.mul_sum, mul_smul_comm]
    exact sub_mem (sum_mem fun _ _ => Submodule.smul_mem _ _ (mem _ _)) (sum_mem fun _ _ => Submodule.smul_mem _ _ (mem _ _))) _ δ2 small
  have o₁ : 1 ≤ 2 * C * L := by nlinarith
  have l₁ : m.ToricDivisorBoundedBy (H + H') (2 * C * L) := (l.add l').mono (by nlinarith)
  have r := hK (r := C * δ) (p.add p') o₁ l₁ (by positivity) <| l'.mono <|
    calc C * t ≤ C * δ ^ 2 := by gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_self_pow₀ o two_ne_zero
  obtain ⟨ε, hε⟩ : ∃ ε, ε = K * (2 * C * L) ^ n * (C * δ) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hε] at r
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, |α a| * √(m.deg H (D a)) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have c₁ : m.HodgeSumLeCost (H + H') (∑ a, α a • (of (D a) * ∏ i, of (u a i))) (S + L * (2 * n * ε)) := by
    refine ⟨A, ‹_›, α, D, _, fun a => ⟨pos a, (dD a).add_right p', mem_image_pow.2 ⟨u a, fun i => (du a i).add_right p', rfl⟩⟩, rfl, ?_⟩
    calc _ ≤ ∑ a, |α a| * (√(m.deg H (D a)) + 2 * n * ε) := by
          gcongr with a
          refine Real.sqrt_le_iff.2 ⟨by positivity, (m.deg_add_le (dD a) p').trans ?_⟩
          have x : m.deg H (D a) ≤ √(m.deg H (D a)) ^ 2 := (Real.sqrt_le_iff.1 le_rfl).2
          have y : 0 ≤ √(m.deg H (D a)) * (2 * n * ε) := by positivity
          have z : 2 * n * m.deg (H + H') H' ≤ (2 * n) ^ 2 * ε ^ 2 :=
            (mul_le_mul_of_nonneg_left r (by positivity)).trans (by gcongr; exact le_self_pow₀ (by linarith) two_ne_zero)
          linarith
      _ ≤ _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hS]; gcongr
  have c₂ : m.HodgeSumLeCost (H + H') (of H' * ∑ b, β b • ∏ i, of (v b i)) (L * ε) := by
    obtain ⟨φ, -, hφ⟩ := p'.exists_vertex 0
    refine ⟨B, ‹_›, β, fun _ G => H' G - G φ, _, fun b => ⟨fun G => sub_nonneg.2 (hφ G), add_comm H' H ▸ (Toric.Dominates.self p').sub (.unit p φ),
      mem_image_pow.2 ⟨v b, fun i => (dv b i).add_right p', rfl⟩⟩, by simp [Chow.of_sub_unit p'.toric, Finset.mul_sum], ?_⟩
    rw [← Finset.sum_mul, deg, Chow.of_sub_unit p'.toric]; gcongr; exact Real.sqrt_le_iff.2 ⟨ε0, r⟩
  obtain ⟨A', _, α', D', y, h, e, le⟩ := (((cost _ _ (by simpa) o₁ l₁).add c₁).add c₂).mono (t' := (1 + W) * (S + δ * L ^ (n + 1))) <|
    calc _ ≤ (2 * C * L) ^ n * (C * (δ * L)) + (S + L * (2 * n * ε)) + L * ε := by gcongr; nlinarith
      _ = 1 * S + W * (δ * L ^ (n + 1)) := by rw [hε, hW]; ring
      _ ≤ _ := by rw [mul_add]; gcongr <;> linarith
  choose u' du' eu using fun a => mem_image_pow.1 (h a).2.2
  refine le_trans ?_ (sign (H + H') _ A' α' D' u' (p.add p') (sum_mem fun b _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨v b, fun i => (dv b i).add_right p', rfl⟩)) (fun a => (h a).1) (fun a => (h a).2.1) du' ?_)
  · rw [neg_mul, neg_le_neg_iff, mul_assoc, ← mul_pow, ← hS]; gcongr; exacts [le_abs_self c, le]
  · simp only [eu, ← e, sub_add_cancel, Chow.of_add p.toric p'.toric, add_mul]

end Model

end Grand.Limit.Build
