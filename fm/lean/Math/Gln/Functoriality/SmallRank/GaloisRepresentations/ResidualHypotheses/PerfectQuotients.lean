import Mathlib
section
open scoped MatrixGroups
open Finset Matrix
noncomputable section
namespace ModularityOverCMFields.ResidualHypothesesTransfer
theorem frac {D Q : Type} [Group D] [Group Q] [Fintype D] [Fintype Q] [DecidableEq Q]
    (p : D →* Q) (hp : Function.Surjective p) (B : Finset Q) (c : 2 * B.card < Fintype.card Q) :
    2 * (univ.filter fun d => p d ∈ B).card < Fintype.card D := by
  classical
  set k := (univ.filter fun d => p d = 1).card with hk
  have fib : ∀ q, (univ.filter fun d => p d = q).card = k := fun q =>
    MonoidHom.card_fiber_eq_of_mem_range p (hp q) (hp 1)
  have k0 : 0 < k := Finset.card_pos.2 ⟨1, by simp⟩
  have e1 : Fintype.card D = Fintype.card Q * k := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))
    simp only [fib, sum_const, smul_eq_mul, card_univ] at this
    exact this
  have e2 : (univ.filter fun d => p d ∈ B).card = B.card * k := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ.filter fun d => p d ∈ B) (t := B)
      (fun d hd => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)
    rw [this, Finset.sum_congr rfl (g := fun _ => k), sum_const, smul_eq_mul]
    intro q hq
    rw [← fib q, Finset.filter_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  rw [e1, e2, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right c k0
theorem avoid {Γ Q₁ Q₂ : Type} [Group Γ] [Group Q₁] [Group Q₂] [Finite Q₁] [Finite Q₂] (f₁ : Γ →* Q₁) (f₂ : Γ →* Q₂)
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂) (B₁ : Finset Q₁) (B₂ : Finset Q₂)
    (c₁ : 2 * B₁.card < Nat.card Q₁) (c₂ : 2 * B₂.card < Nat.card Q₂) : ∃ x, f₁ x ∉ B₁ ∧ f₂ x ∉ B₂ := by
  classical
  have := Fintype.ofFinite Q₁
  have := Fintype.ofFinite Q₂
  rw [Nat.card_eq_fintype_card] at c₁ c₂
  let D := (f₁.prod f₂).range
  have := Fintype.ofFinite D
  let p₁ : D →* Q₁ := (MonoidHom.fst Q₁ Q₂).comp D.subtype
  let p₂ : D →* Q₂ := (MonoidHom.snd Q₁ Q₂).comp D.subtype
  have s₁ : Function.Surjective p₁ := fun q => by
    obtain ⟨x, rfl⟩ := h₁ q
    exact ⟨⟨_, x, rfl⟩, rfl⟩
  have s₂ : Function.Surjective p₂ := fun q => by
    obtain ⟨x, rfl⟩ := h₂ q
    exact ⟨⟨_, x, rfl⟩, rfl⟩
  have a₁ := frac p₁ s₁ B₁ c₁
  have a₂ := frac p₂ s₂ B₂ c₂
  have : ∃ d : D, p₁ d ∉ B₁ ∧ p₂ d ∉ B₂ := by
    by_contra hc
    push Not at hc
    have : (univ : Finset D) ⊆ (univ.filter fun d => p₁ d ∈ B₁) ∪ (univ.filter fun d => p₂ d ∈ B₂) := fun d _ => by
      by_cases h : p₁ d ∈ B₁
      · simp [h]
      · simp [hc d h]
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    rw [card_univ] at this
    omega
  obtain ⟨⟨_, x, rfl⟩, hd⟩ := this
  exact ⟨x, hd⟩
theorem avoid2 {Γ Q : Type} [Group Γ] [Group Q] [Finite Q] (f₁ f₂ : Γ →* Q)
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂) (hQ : commutator Q = ⊤) (B : Finset Q)
    (c : 2 * B.card < Nat.card Q) : ∃ x ∈ commutator Γ, f₁ x ∉ B ∧ f₂ x ∉ B := by
  have sur : ∀ f : Γ →* Q, Function.Surjective f → Function.Surjective (f.comp (commutator Γ).subtype) := fun f h q => by
    have : q ∈ (commutator Γ).map f := by
      rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 h, ← commutator_def, hQ]
      trivial
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨x, a, b⟩ := avoid _ _ (sur f₁ h₁) (sur f₂ h₂) B B c c
  exact ⟨x.1, x.2, a, b⟩
variable {l : ℕ} [Fact l.Prime]
def bad (l : ℕ) [Fact l.Prime] : Finset SL(2, ZMod l) := by
  classical exact univ.filter fun g => ((g : Matrix (Fin 2) (Fin 2) (ZMod l)) - 1).det = 0
theorem bad_card_le : (bad l).card ≤ 2 * l ^ 2 := by
  classical
  let f : SL(2, ZMod l) → ZMod l × ZMod l × Bool := fun g =>
    if g.1 0 1 = 0 then (g.1 1 0, 0, true) else (g.1 0 0, g.1 0 1, false)
  have key : ∀ g ∈ bad l, g.1 0 0 + g.1 1 1 = 2 ∧ g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := fun g hg => by
    have h1 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have := g.2
      rwa [Matrix.det_fin_two] at this
    have h2 := (Finset.mem_filter.1 hg).2
    rw [Matrix.det_fin_two] at h2
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, sub_zero] at h2
    exact ⟨by linear_combination h1 - h2, h1⟩
  have inj : Set.InjOn f (bad l : Set _) := fun g hg g' hg' e => by
    obtain ⟨a1, a2⟩ := key g hg
    obtain ⟨b1, b2⟩ := key g' hg'
    have ext4 : g.1 0 0 = g'.1 0 0 → g.1 0 1 = g'.1 0 1 → g.1 1 0 = g'.1 1 0 → g.1 1 1 = g'.1 1 1 → g = g' :=
      fun e1 e2 e3 e4 => Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
    by_cases h : g.1 0 1 = 0 <;> by_cases h' : g'.1 0 1 = 0
    · simp only [f, h, h', if_true, Prod.mk.injEq, and_true] at e
      have u : ∀ x y : ZMod l, x + y = 2 → x * y = 1 → x = 1 ∧ y = 1 := fun x y s m => by
        have : (x - 1) ^ 2 = 0 := by linear_combination (x) * s - m
        have x1 : x = 1 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
        exact ⟨x1, by subst x1; linear_combination s⟩
      have p := u _ _ a1 (by rw [h] at a2; simpa using a2)
      have p' := u _ _ b1 (by rw [h'] at b2; simpa using b2)
      exact ext4 (p.1.trans p'.1.symm) (h.trans h'.symm) e (p.2.trans p'.2.symm)
    · simp [f, h, h'] at e
    · simp [f, h, h'] at e
    · simp only [f, h, h', if_false, Prod.mk.injEq, and_true] at e
      have d : g.1 1 1 = g'.1 1 1 := by linear_combination a1 - b1 - e.1
      refine ext4 e.1 e.2 ?_ d
      have : g.1 0 1 * (g.1 1 0 - g'.1 1 0) = 0 := by
        have e1 := e.1
        have e2 := e.2
        rw [e2, e1, d] at a2
        rw [e2]
        linear_combination b2 - a2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h)
  have := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (mem_univ _)) inj (t := univ)
  simp only [card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool] at this
  nlinarith
theorem sl_card_ge : (l - 1) * l ^ 2 ≤ Nat.card SL(2, ZMod l) := by
  classical
  let f : (ZMod l)ˣ × ZMod l × ZMod l → SL(2, ZMod l) := fun x =>
    ⟨!![(x.1 : ZMod l), x.2.1; x.2.2, (1 + x.2.1 * x.2.2) * ((x.1⁻¹ : (ZMod l)ˣ) : ZMod l)], by
      rw [Matrix.det_fin_two_of, mul_comm _ (((x.1⁻¹ : (ZMod l)ˣ) : ZMod l)), ← mul_assoc, Units.mul_inv, one_mul]; ring⟩
  have inj : Function.Injective f := fun x y e => by
    have e00 := congrArg (fun g : SL(2, ZMod l) => g.1 0 0) e
    have e01 := congrArg (fun g : SL(2, ZMod l) => g.1 0 1) e
    have e10 := congrArg (fun g : SL(2, ZMod l) => g.1 1 0) e
    simp only [f, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] at e00 e01 e10
    exact Prod.ext (Units.ext (by simpa using e00)) (Prod.ext (by simpa using e01) (by simpa using e10))
  have := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
    Nat.card_zmod] at this
  calc (l - 1) * l ^ 2 = (l - 1) * (l * l) := by ring
    _ ≤ _ := this
theorem bad_small (h : 5 < l) : 2 * (bad l).card < Nat.card SL(2, ZMod l) := by
  have a := bad_card_le (l := l)
  have b := sl_card_ge (l := l)
  have : 5 * l ^ 2 ≤ (l - 1) * l ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have : 0 < l ^ 2 := by positivity
  omega
theorem sl_perfect (h : 5 < l) : commutator SL(2, ZMod l) = ⊤ := by
  have h2 : ((2 : ZMod l)) ≠ 0 := fun e => by
    have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (2 : ZMod l) ^ 2 ≠ 1 := fun e => by
    have : ((3 : ℕ) : ZMod l) = 0 := by push_cast; linear_combination e
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  exact SL2.commutator_eq_top h2 h3
end ModularityOverCMFields.ResidualHypothesesTransfer
end
end
section
open scoped MatrixGroups
open Finset Matrix
noncomputable section
namespace ModularityOverCMFields.CyclotomicRegularElement
theorem dens {D Q : Type} [Group D] [Group Q] [Fintype D] [Fintype Q] [DecidableEq Q]
    (p : D →* Q) (hp : Function.Surjective p) (B : Finset Q) :
    (univ.filter fun d => p d ∈ B).card * Fintype.card Q = B.card * Fintype.card D := by
  classical
  set k := (univ.filter fun d => p d = 1).card with hk
  have fib : ∀ q, (univ.filter fun d => p d = q).card = k := fun q =>
    MonoidHom.card_fiber_eq_of_mem_range p (hp q) (hp 1)
  have e1 : Fintype.card D = Fintype.card Q * k := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))
    simp only [fib, sum_const, smul_eq_mul, card_univ] at this
    exact this
  have e2 : (univ.filter fun d => p d ∈ B).card = B.card * k := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ.filter fun d => p d ∈ B) (t := B)
      (fun d hd => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)
    rw [this, Finset.sum_congr rfl (g := fun _ => k), sum_const, smul_eq_mul]
    intro q hq
    rw [← fib q, Finset.filter_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  rw [e1, e2]
  ring
theorem avoidS {Γ Q : Type} [Group Γ] [Group Q] [Finite Q] (f₁ f₂ : Γ →* Q)
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂) (B₁ B₂ : Finset Q)
    (c : B₁.card + B₂.card < Nat.card Q) : ∃ x, f₁ x ∉ B₁ ∧ f₂ x ∉ B₂ := by
  classical
  have := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card] at c
  let D := (f₁.prod f₂).range
  have := Fintype.ofFinite D
  let p₁ : D →* Q := (MonoidHom.fst Q Q).comp D.subtype
  let p₂ : D →* Q := (MonoidHom.snd Q Q).comp D.subtype
  have s₁ : Function.Surjective p₁ := fun q => by
    obtain ⟨x, rfl⟩ := h₁ q
    exact ⟨⟨_, x, rfl⟩, rfl⟩
  have s₂ : Function.Surjective p₂ := fun q => by
    obtain ⟨x, rfl⟩ := h₂ q
    exact ⟨⟨_, x, rfl⟩, rfl⟩
  have a₁ := dens p₁ s₁ B₁
  have a₂ := dens p₂ s₂ B₂
  have : ∃ d : D, p₁ d ∉ B₁ ∧ p₂ d ∉ B₂ := by
    by_contra hc
    push Not at hc
    have sub : (univ : Finset D) ⊆ (univ.filter fun d => p₁ d ∈ B₁) ∪ (univ.filter fun d => p₂ d ∈ B₂) := fun d _ => by
      by_cases h : p₁ d ∈ B₁
      · simp [h]
      · simp [hc d h]
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [card_univ] at le
    have q0 : 0 < Fintype.card D := Fintype.card_pos
    have m1 := Nat.mul_le_mul_right (Fintype.card Q) le
    have m2 := Nat.mul_lt_mul_of_pos_right c q0
    nlinarith
  obtain ⟨⟨_, x, rfl⟩, hd⟩ := this
  exact ⟨x, hd⟩
variable {l : ℕ} [Fact l.Prime]
theorem two_roots (δ : ZMod l) : ∃ T : Finset (ZMod l), T.card ≤ 2 ∧ ∀ t, t ^ 2 = 4 * δ → t ∈ T := by
  classical
  by_cases h : ∃ t₀ : ZMod l, t₀ ^ 2 = 4 * δ
  · obtain ⟨t₀, h0⟩ := h
    refine ⟨{t₀, -t₀}, Finset.card_le_two, fun t ht => ?_⟩
    have : t ^ 2 = t₀ ^ 2 := ht.trans h0.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e <;> simp [e]
  · exact ⟨∅, by simp, fun t ht => (h ⟨t, ht⟩).elim⟩
def matTr (δ : ZMod l) (x : ZMod l × ZMod l × ZMod l) : Matrix (Fin 2) (Fin 2) (ZMod l) :=
  !![x.2.1, x.2.2; (x.2.1 * (x.1 - x.2.1) - δ) / x.2.2, x.1 - x.2.1]
def matLo (x : ZMod l × ZMod l × ZMod l) : Matrix (Fin 2) (Fin 2) (ZMod l) := !![x.2.1, 0; x.2.2, x.1 - x.2.1]
theorem nr_mats (δ : ZMod l) : ∃ S : Finset (Matrix (Fin 2) (Fin 2) (ZMod l)), S.card ≤ 4 * l ^ 2 ∧
    ∀ m : Matrix (Fin 2) (Fin 2) (ZMod l), m.det = δ → m.trace ^ 2 - 4 * m.det = 0 → m ∈ S := by
  classical
  obtain ⟨T, hT, mem⟩ := two_roots δ
  let W := T ×ˢ (univ : Finset (ZMod l)) ×ˢ (univ : Finset (ZMod l))
  have cW : W.card ≤ 2 * l ^ 2 := by
    simp only [W, card_product, card_univ, ZMod.card]
    calc T.card * (l * l) ≤ 2 * (l * l) := Nat.mul_le_mul_right _ hT
      _ = 2 * l ^ 2 := by ring
  refine ⟨W.image (matTr δ) ∪ W.image matLo, ?_, fun m d e => ?_⟩
  · have a1 := card_image_le (s := W) (f := matTr δ)
    have a2 := card_image_le (s := W) (f := matLo (l := l))
    exact (card_union_le _ _).trans (by omega)
  · have tr : m.trace = m 0 0 + m 1 1 := Matrix.trace_fin_two m
    have de : m.det = m 0 0 * m 1 1 - m 0 1 * m 1 0 := Matrix.det_fin_two m
    have tT : m.trace ∈ T := mem _ (by rw [← d]; linear_combination e)
    by_cases b : m 0 1 = 0
    · refine mem_union_right _ (mem_image.2 ⟨(m.trace, m 0 0, m 1 0), by simp [W, tT], ?_⟩)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matLo, tr, b]
    · refine mem_union_left _ (mem_image.2 ⟨(m.trace, m 0 0, m 0 1), by simp [W, tT], ?_⟩)
      have c : (m 0 0 * m 1 1 - δ) / m 0 1 = m 1 0 := by
        rw [div_eq_iff b, ← d, de]
        ring
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matTr, c, tr]
theorem nr_set (u : SL(2, ZMod l) → GL (Fin 2) (ZMod l)) (inj : Function.Injective u) (δ : ZMod l)
    (hd : ∀ x, (u x).val.det = δ) : ∃ B : Finset SL(2, ZMod l), B.card ≤ 4 * l ^ 2 ∧
      ∀ x, (u x).val.trace ^ 2 - 4 * (u x).val.det = 0 → x ∈ B := by
  classical
  obtain ⟨S, c, h⟩ := nr_mats δ
  exact ⟨univ.filter fun x => (u x).val ∈ S, (card_le_card_of_injOn (fun x => (u x).val)
    (fun x hx => (mem_filter.1 hx).2) (fun x _ y _ e => inj (Units.ext e))).trans c,
    fun x e => mem_filter.2 ⟨mem_univ _, h _ (hd x) e⟩⟩
theorem exists_finset_isSquare_sq_sub_four (two : (2 : ZMod l) ≠ 0) : ∃ S : Finset (ZMod l), 2 * S.card ≤ l + 4 ∧
    ∀ t, IsSquare (t ^ 2 - 4) → t ∈ S := by
  classical
  let s := univ.filter fun u : ZMod l => u ≠ 0 ∧ u ^ 2 ≠ 1
  let f : ZMod l → ZMod l := fun u => u + u⁻¹
  have h2 : 2 * (s.image f).card ≤ s.card := by
    refine mul_card_image_le_card s 2 fun b hb => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
    obtain ⟨u0, u1⟩ := (mem_filter.1 hu).2
    have i0 : u⁻¹ ≠ 0 := inv_ne_zero u0
    have i1 : u⁻¹ ^ 2 ≠ 1 := fun e => u1 (by
      have : (u ^ 2)⁻¹ = 1 := by rw [← inv_pow]; exact e
      exact inv_eq_one.1 this)
    refine Finset.one_lt_card.2 ⟨u, mem_filter.2 ⟨hu, rfl⟩, u⁻¹, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, i0, i1⟩, ?_⟩, ?_⟩
    · simp [f, add_comm]
    · intro e
      refine u1 ?_
      rw [pow_two]
      nth_rw 2 [e]
      exact mul_inv_cancel₀ u0
  refine ⟨insert 2 (insert (-2) (s.image f)), ?_, fun t ⟨w, hw⟩ => ?_⟩
  · have c1 := card_insert_le (2 : ZMod l) (insert (-2) (s.image f))
    have c2 := card_insert_le (-2 : ZMod l) (s.image f)
    have c3 : s.card ≤ l := (card_le_univ s).trans (by rw [ZMod.card])
    omega
  · by_cases w0 : w = 0
    · have : (t - 2) * (t + 2) = 0 := by rw [w0] at hw; linear_combination hw
      rcases mul_eq_zero.1 this with e | e
      · exact mem_insert.2 (Or.inl (sub_eq_zero.1 e))
      · exact mem_insert_of_mem (mem_insert.2 (Or.inl (eq_neg_of_add_eq_zero_left e)))
    · have e : ((t + w) / 2) * ((t - w) / 2) = 1 := by
        field_simp
        linear_combination hw
      have u0 : (t + w) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one e
      have iv : ((t + w) / 2)⁻¹ = (t - w) / 2 := inv_eq_of_mul_eq_one_right e
      have u1 : ((t + w) / 2) ^ 2 ≠ 1 := fun q => w0 (by
        have : (t + w) / 2 * ((t + w) / 2 - (t - w) / 2) = 0 := by linear_combination q - e
        have := (mul_eq_zero.1 this).resolve_left u0
        have h3 : (t + w) / 2 - (t - w) / 2 = w := by field_simp; ring
        rwa [h3] at this)
      refine mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨(t + w) / 2, mem_filter.2 ⟨mem_univ _, u0, u1⟩, ?_⟩))
      simp only [f]
      rw [iv]
      field_simp
      ring
theorem exists_set_discriminant_not_isSquare (hl : 100 < l) : ∃ B : Finset SL(2, ZMod l), B.card + 4 * l ^ 2 < Nat.card SL(2, ZMod l) ∧
    ∀ x, x ∉ B → ¬ IsSquare (x.1.trace ^ 2 - 4 * x.1.det) := by
  classical
  have two : (2 : ZMod l) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨S, cS, hS⟩ := exists_finset_isSquare_sq_sub_four (l := l) two
  let B : Finset SL(2, ZMod l) := univ.filter fun x => IsSquare (x.1.trace ^ 2 - 4 * x.1.det)
  refine ⟨B, ?_, fun x hx h => hx (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  let W := Sᶜ ×ˢ (univ : Finset (ZMod l)) ×ˢ (univ.erase (0 : ZMod l))
  have inj : Set.InjOn (matTr (1 : ZMod l)) W := fun x _ y _ e => by
    have e0 := congrFun (congrFun e 0) 0
    have e1 := congrFun (congrFun e 0) 1
    have e3 := congrFun (congrFun e 1) 1
    simp only [matTr, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1 e3
    refine Prod.ext ?_ (Prod.ext e0 e1)
    rw [e0] at e3
    exact sub_left_injective e3
  have sub : W.image (matTr 1) ⊆ Bᶜ.image (fun x : SL(2, ZMod l) => x.1) := fun m hm => by
    obtain ⟨⟨t, a, b⟩, hx, rfl⟩ := mem_image.1 hm
    obtain ⟨h1, h3⟩ : t ∉ S ∧ b ≠ 0 := by simpa [W] using hx
    have dt : (matTr (1 : ZMod l) (t, a, b)).det = 1 := by
      rw [matTr, Matrix.det_fin_two_of]
      field_simp
      ring
    refine mem_image.2 ⟨⟨_, dt⟩, mem_compl.2 fun q => ?_, rfl⟩
    have := (mem_filter.1 q).2
    have tr : (matTr (1 : ZMod l) (t, a, b)).trace = t := by
      rw [matTr, Matrix.trace_fin_two_of]; ring
    simp only [dt, tr, mul_one] at this
    exact h1 (hS t this)
  have c1 := card_le_card sub
  rw [card_image_of_injOn inj] at c1
  have c2 : (Bᶜ.image (fun x : SL(2, ZMod l) => x.1)).card ≤ Bᶜ.card := card_image_le
  have c3 : B.card + Bᶜ.card = Nat.card SL(2, ZMod l) := by
    rw [Finset.card_add_card_compl, Nat.card_eq_fintype_card]
  have c4 : W.card = (l - S.card) * (l * (l - 1)) := by
    simp only [W, card_product, card_compl, card_univ, ZMod.card, card_erase_of_mem (mem_univ _)]
  have c5 : 48 ≤ l - S.card := by omega
  have c6 : 4 * l ^ 2 < W.card := by
    rw [c4]
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc 4 * (n + 1) ^ 2 < 48 * ((n + 1) * n) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ c5
  omega
theorem cen_reg (two : (2 : ZMod l) ≠ 0) (a : GL (Fin 2) (ZMod l)) (h : a.val.trace ^ 2 - 4 * a.val.det ≠ 0)
    (d : (ZMod l)ˣ) : ∃ X : GL (Fin 2) (ZMod l), X.val.det = d ∧ X * a = a * X := by
  have lp : l.Prime := Fact.out
  have hl : l ≠ 2 := fun e => two (by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 l).2 (by simp [e]))
  have hcard : Fintype.card (ZMod l) % 2 = 1 := by
    rw [ZMod.card]; exact Nat.odd_iff.1 (lp.odd_of_ne_two hl)
  obtain ⟨c, h2⟩ : ∃ c : ZMod l, 2 * c = 1 := ⟨2⁻¹, mul_inv_cancel₀ two⟩
  have c0 : c ≠ 0 := right_ne_zero_of_mul_eq_one h2
  have hc : -(a.val.trace ^ 2 - 4 * a.val.det) * c * c ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h) c0) c0
  obtain ⟨u, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
    (g := Polynomial.C (-(a.val.trace ^ 2 - 4 * a.val.det) * c * c) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
      Polynomial.C (-(d : ZMod l)))
    (Polynomial.degree_quadratic one_ne_zero) (Polynomial.degree_quadratic hc) hcard
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hxy
  obtain ⟨x, hx⟩ : ∃ x, x = u - a.val.trace * y * c := ⟨_, rfl⟩
  have e : (x • 1 + y • a.val).det = d := by
    have t2 : a.val.trace = a.val 0 0 + a.val 1 1 := Matrix.trace_fin_two _
    have d2 : a.val.det = a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0 := Matrix.det_fin_two _
    have q : (x • 1 + y • a.val).det = x ^ 2 + x * y * a.val.trace + y ^ 2 * a.val.det := by
      rw [Matrix.det_fin_two, t2, d2]
      simp
      ring
    rw [q, hx]
    linear_combination hxy - (u * y * a.val.trace - a.val.trace ^ 2 * y ^ 2 * c + y ^ 2 * a.val.det * (1 + 2 * c)) * h2
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (e ▸ d.ne_zero), e, Units.ext ?_⟩
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, add_mul, mul_add]
end ModularityOverCMFields.CyclotomicRegularElement
end
end
section
open scoped Matrix MatrixGroups
open Finset Matrix ModularityOverCMFields.ResidualHypothesesTransfer
noncomputable section
namespace DerivedPatching.AdjointCohomologySL2
variable {l : ℕ} [Fact l.Prime]
theorem fib {D Q : Type} [Group D] [Group Q] [Fintype D] [Fintype Q] [DecidableEq Q]
    (p : D →* Q) (hp : Function.Surjective p) (B : Finset Q) :
    (univ.filter fun d => p d ∈ B).card * Fintype.card Q = B.card * Fintype.card D := by
  classical
  set k := (univ.filter fun d => p d = 1).card with hk
  have fb : ∀ q, (univ.filter fun d => p d = q).card = k := fun q =>
    MonoidHom.card_fiber_eq_of_mem_range p (hp q) (hp 1)
  have e1 : Fintype.card D = Fintype.card Q * k := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ) (fun _ _ => Finset.mem_coe.2 (mem_univ _))
    simp only [fb, sum_const, smul_eq_mul, card_univ] at this
    exact this
  have e2 : (univ.filter fun d => p d ∈ B).card = B.card * k := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := univ.filter fun d => p d ∈ B) (t := B)
      (fun d hd => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)
    rw [this, Finset.sum_congr rfl (g := fun _ => k), sum_const, smul_eq_mul]
    intro q hq
    rw [← fb q, Finset.filter_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  rw [e1, e2]; ring
def negIdentitySL2 (l : ℕ) [Fact l.Prime] : SL(2, ZMod l) := ⟨-1, by simp [Matrix.det_fin_two]⟩
def bd (l : ℕ) [Fact l.Prime] : Finset SL(2, ZMod l) := by
  classical exact bad l ∪ (bad l).image (negIdentitySL2 l * ·)
theorem bd_card : (bd l).card ≤ 4 * l ^ 2 := by
  classical
  have a := bad_card_le (l := l)
  have b := Finset.card_union_le (bad l) ((bad l).image (negIdentitySL2 l * ·))
  have c : ((bad l).image (negIdentitySL2 l * ·)).card ≤ (bad l).card := Finset.card_image_le
  have : (bd l).card = (bad l ∪ (bad l).image (negIdentitySL2 l * ·)).card := by
    unfold bd; congr
  omega
theorem bad_of {x : SL(2, ZMod l)} (h : x.1.trace = 2) : x ∈ bad l := by
  classical
  have d := x.2
  rw [Matrix.det_fin_two] at d
  rw [Matrix.trace_fin_two] at h
  refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  change (x.1 0 0 - 1) * (x.1 1 1 - 1) - (x.1 0 1 - 0) * (x.1 1 0 - 0) = 0
  linear_combination d - h
theorem negOne_mul_val (y : SL(2, ZMod l)) : (negIdentitySL2 l * y).1 = - y.1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  show (-1) * y.1 = _
  simp
theorem bd_tr {x : SL(2, ZMod l)} (h : x ∉ bd l) : x.1.trace ^ 2 ≠ 4 := fun e => by
  classical
  have hb : ∀ y, y ∈ bad l ∪ (bad l).image (negIdentitySL2 l * ·) → y ∈ bd l := fun y hy => by
    unfold bd; convert hy
  have : (x.1.trace - 2) * (x.1.trace + 2) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with t | t
  · exact h (hb _ (Finset.mem_union_left _ (bad_of (by linear_combination t))))
  · refine h (hb _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨negIdentitySL2 l * x, bad_of ?_, ?_⟩)))
    · rw [negOne_mul_val, Matrix.trace_neg]; linear_combination -t
    · apply Subtype.ext; rw [negOne_mul_val, negOne_mul_val, neg_neg]
theorem avoid3 (hl : 11 < l) {Γ : Type} [Group Γ] [Fintype Γ] (f₁ f₂ : Γ →* SL(2, ZMod l))
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂) (C : Finset Γ)
    (hC : l * C.card ≤ Fintype.card Γ) : ∃ x, x ∉ C ∧ f₁ x ∉ bd l ∧ f₂ x ∉ bd l := by
  classical
  by_contra hn
  push Not at hn
  set B₁ := univ.filter fun d => f₁ d ∈ bd l
  set B₂ := univ.filter fun d => f₂ d ∈ bd l
  have cov : (univ : Finset Γ) ⊆ (B₁ ∪ B₂) ∪ C := fun x _ => by
    by_cases a : x ∈ C
    · exact Finset.mem_union_right _ a
    by_cases b : f₁ x ∈ bd l
    · simp [B₁, b]
    · simp [B₂, hn x a b]
  have c1 := (Finset.card_le_card cov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [card_univ] at c1
  have e1 := fib f₁ h₁ (bd l)
  have e2 := fib f₂ h₂ (bd l)
  have hq := sl_card_ge (l := l)
  rw [Nat.card_eq_fintype_card] at hq
  have hb := bd_card (l := l)
  set q := Fintype.card SL(2, ZMod l)
  set n := Fintype.card Γ
  set b := (bd l).card
  have n0 : 0 < n := Fintype.card_pos
  have m : l * q * n ≤ (2 * l * b + q) * n := by
    calc l * q * n ≤ l * q * (B₁.card + B₂.card + C.card) := Nat.mul_le_mul_left _ c1
      _ = l * (B₁.card * q) + l * (B₂.card * q) + q * (l * C.card) := by ring
      _ ≤ l * (b * n) + l * (b * n) + q * n := by
        rw [e1, e2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hC) _
      _ = _ := by ring
  have m2 := Nat.le_of_mul_le_mul_right m n0
  obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
  have t11 : 11 ≤ t := by omega
  simp only [Nat.add_sub_cancel] at hq
  have m3 : t * q ≤ 2 * (t + 1) * b := by nlinarith
  have m4 : t * (t * (t + 1) ^ 2) ≤ 8 * (t + 1) ^ 3 := by
    calc _ ≤ t * q := Nat.mul_le_mul_left _ hq
      _ ≤ 2 * (t + 1) * b := m3
      _ ≤ 2 * (t + 1) * (4 * (t + 1) ^ 2) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have m5 : t * t ≤ 8 * (t + 1) := by
    have : 0 < (t + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ this
    calc _ = t * (t * (t + 1) ^ 2) := by ring
      _ ≤ _ := m4
      _ = _ := by ring
  nlinarith
end DerivedPatching.AdjointCohomologySL2
end
end
