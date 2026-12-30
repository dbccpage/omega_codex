import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (v) in
def UniformizerDiagonal (μ : ι → ℤ) : Matrix ι ι (Fv F v) := diagonal fun a => (unif v ^ μ a).val
theorem DG_add_eq_mul (μ ν : ι → ℤ) : UniformizerDiagonal v (μ + ν) = UniformizerDiagonal v μ * UniformizerDiagonal v ν := by
  simp [UniformizerDiagonal, _root_.zpow_add, diagonal_mul_diagonal]
theorem DG_zero_eq_one : UniformizerDiagonal v (0 : ι → ℤ) = 1 := by simp [UniformizerDiagonal]
theorem norm_det_DG (μ : ι → ℤ) : ‖(UniformizerDiagonal v μ).det‖ = qv v ^ (-∑ a, μ a) := by
  rw [UniformizerDiagonal, det_diagonal, norm_prod, ← sum_neg_distrib]
  simp only [norm_unif_zpow]
  induction (univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s h ih => rw [prod_insert h, sum_insert h, ih, zpow_add₀ (residueCard_ne_zero₄ v)]
theorem transvection_mul_uniformizerDiagonal {a b : ι} (μ : ι → ℤ) (r : Fv F v) :
    transvection a b r * UniformizerDiagonal v μ = UniformizerDiagonal v μ * transvection a b (r * (unif v ^ (μ b - μ a)).val) := by
  ext i j
  rw [UniformizerDiagonal, mul_diagonal, diagonal_mul]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    have : (unif v ^ μ b).val = (unif v ^ μ a).val * (unif v ^ (μ b - μ a)).val := by
      rw [← Units.val_mul, ← _root_.zpow_add]; simp
    by_cases e : a = b
    · subst e; simp [transvection, mul_comm]
    · simp only [transvection, Matrix.add_apply, one_apply_ne e, single_apply_same, zero_add]
      rw [this]; ring_nf
  · simp only [transvection, Matrix.add_apply, single_apply, if_neg h, add_zero, one_apply]
    split_ifs with e
    · rw [e, mul_comm]
    · simp
def HasIwasawaExponent (w : ι → ℤ) (g : Matrix ι ι (Fv F v)) (μ : ι → ℤ) : Prop :=
  ∃ u k, Rad w u ∧ IsIntegralMatrix₃ v k ∧ ‖k.det‖ = 1 ∧ g = u * UniformizerDiagonal v μ * k
theorem rad_T {w : ι → ℤ} {a b : ι} (h : w b < w a) (r : Fv F v) : Rad w (transvection a b r) := fun i j e => by
  have : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; omega
  simp [transvection, this]
theorem int_T {a b : ι} {r : Fv F v} (hr : ‖r‖ ≤ 1) : IsIntegralMatrix₃ v (transvection a b r) :=
  IsIntegralMatrix₃.one.add fun i j => by by_cases e : a = i ∧ b = j <;> simp [e, hr]
theorem hasIwasawaExponent_of_swap {w : ι → ℤ} (hw : Function.Injective w) {a b : ι} (h : w b < w a)
    (adj : ∀ c, w b < w c → w a ≤ w c) {g : Matrix ι ι (Fv F v)} {μ} (H : HasIwasawaExponent (w ∘ Equiv.swap a b) g μ) :
    ∃ m : ℕ, HasIwasawaExponent w g (μ + (Pi.single a (m : ℤ) - Pi.single b (m : ℤ))) := by
  obtain ⟨u, k, h1, h2, h3, rfl⟩ := H
  have ab : a ≠ b := fun e => by rw [e] at h; omega
  have sw : ∀ c, c ≠ a → c ≠ b → (w ∘ Equiv.swap a b) c = w c := fun c x y => by
    simp [Equiv.swap_apply_of_ne_of_ne x y]
  have sa : (w ∘ Equiv.swap a b) a = w b := by simp
  have sb : (w ∘ Equiv.swap a b) b = w a := by simp
  have ne : ∀ {c d}, c ≠ d → w c ≠ w d := fun x y => x (hw y)
  have r1 : Rad w (u * transvection b a (-u b a)) := fun c d e => by
    by_cases da : d = a
    · subst da
      rw [mul_transvection_apply_same]
      by_cases c1 : c = d
      · subst c1; rw [h1 c c le_rfl, h1 c b (by omega), one_apply_ne ab]; simp
      by_cases c2 : c = b
      · subst c2; rw [h1 c c le_rfl, one_apply_ne c1]; simp
      have := adj c; have := ne c1; have := ne c2; have := sw c c1 c2
      rw [h1 c d (by omega), h1 c b (by omega), one_apply_ne c2]; simp
    rw [mul_transvection_apply_of_ne _ _ _ _ da]
    refine h1 c d ?_
    by_cases c1 : c = a
    · subst c1
      by_cases d2 : d = b
      · subst d2; omega
      · rw [sw d da d2]; omega
    by_cases c2 : c = b
    · subst c2
      by_cases d2 : d = c
      · rw [d2]
      · have := adj d; have := ne d2; rw [sw d da d2]; omega
    by_cases d2 : d = b
    · subst d2; rw [sw c c1 c2]; omega
    · rw [sw c c1 c2, sw d da d2]; exact e
  set r := u b a * (unif v ^ (μ a - μ b)).val
  have e1 : u * UniformizerDiagonal v μ * k = u * transvection b a (-u b a) * UniformizerDiagonal v μ * (transvection b a r * k) := by
    have t := transvection_mul_uniformizerDiagonal (a := b) (b := a) μ (u b a)
    calc _ = u * (transvection b a (-u b a) * transvection b a (u b a)) * UniformizerDiagonal v μ * k := by
          rw [transvection_mul_transvection_same _ _ ab.symm]; simp
      _ = u * transvection b a (-u b a) * (transvection b a (u b a) * UniformizerDiagonal v μ) * k := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [t]; simp only [Matrix.mul_assoc]; rfl
  by_cases hr : ‖r‖ ≤ 1
  · exact ⟨0, _, transvection b a r * k, r1, (int_T hr).mul h2, by simp [det_transvection_of_ne _ _ ab.symm, h3],
      by simpa using e1⟩
  have r0 : r ≠ 0 := fun e => hr (by simp [e])
  obtain ⟨m, hm⟩ := exists_norm_zpow r0
  have m0 : 0 < m := (one_lt_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 (hm ▸ not_le.1 hr)
  lift m to ℕ using m0.le
  set δ : ι → ℤ := Pi.single a (m : ℤ) - Pi.single b (m : ℤ)
  have δa : δ a = m := by simp [δ, ab]
  have δb : δ b = -m := by simp [δ, ab.symm]
  refine ⟨m, u * transvection b a (-u b a) * transvection a b (r⁻¹ * (unif v ^ (μ a - μ b)).val),
    UniformizerDiagonal v (-δ) * (transvection a b (-r⁻¹) * transvection b a r) * k, r1.mul (rad_T h _), IsIntegralMatrix₃.mul (fun i j => ?_) h2, ?_, ?_⟩
  · rw [UniformizerDiagonal, diagonal_mul, norm_mul, norm_unif_zpow, Pi.neg_apply, neg_neg]
    have q0 := residueCard_pos₃ v
    by_cases i1 : i = a
    · subst i1
      rw [transvection_mul_apply_same, δa]
      by_cases j1 : j = i
      · subst j1; simp [transvection, ab.symm, r0]
      by_cases j2 : j = b
      · subst j2; simp [transvection, ab, ab.symm, hm, (pow_pos q0 m).ne']
      · simp [transvection, ab.symm, one_apply, Ne.symm j1, Ne.symm j2]
    rw [transvection_mul_apply_of_ne _ _ _ _ i1]
    by_cases i2 : i = b
    · subst i2
      rw [δb]
      by_cases j1 : j = a
      · subst j1; simp [transvection, ab.symm, hm, (pow_pos q0 m).ne']
      · refine mul_le_one₀ (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by omega)) (norm_nonneg _) ?_
        simpa [transvection, Ne.symm j1] using IsIntegralMatrix₃.one (v := v) i j
    · simpa [δ, i1, i2, transvection, Ne.symm i2] using IsIntegralMatrix₃.one (v := v) i j
  · have : ∑ c, (-δ) c = 0 := by simp [δ, sum_sub_distrib]
    simp only [det_mul, norm_mul, norm_det_DG, this, det_transvection_of_ne _ _ ab, det_transvection_of_ne _ _ ab.symm, h3]
    simp
  · have t : transvection a b (r⁻¹ * (unif v ^ (μ a - μ b)).val) * UniformizerDiagonal v μ = UniformizerDiagonal v μ * transvection a b r⁻¹ := by
      rw [transvection_mul_uniformizerDiagonal, mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; simp
    have d : UniformizerDiagonal v δ * UniformizerDiagonal v (-δ) = 1 := by rw [← DG_add_eq_mul, add_neg_cancel, DG_zero_eq_one]
    have s : transvection a b r⁻¹ * transvection a b (-r⁻¹) = 1 := by
      rw [transvection_mul_transvection_same _ _ ab]; simp
    rw [e1, DG_add_eq_mul]
    calc _ = u * transvection b a (-u b a) * UniformizerDiagonal v μ * (transvection a b r⁻¹ * (UniformizerDiagonal v δ * UniformizerDiagonal v (-δ)) *
          transvection a b (-r⁻¹)) * (transvection b a r * k) := by rw [d, Matrix.mul_one, s, Matrix.mul_one]
      _ = u * transvection b a (-u b a) * (UniformizerDiagonal v μ * transvection a b r⁻¹) * (UniformizerDiagonal v δ * UniformizerDiagonal v (-δ) *
          transvection a b (-r⁻¹) * (transvection b a r * k)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← t]; simp only [Matrix.mul_assoc]; rfl
def inv2 (w w' : ι → ℤ) : Finset (ι × ι) := univ.filter fun p => w p.2 < w p.1 ∧ w' p.1 < w' p.2
theorem exists_iwasawaExponent_gallery_bound {w' : ι → ℤ} (hw' : Function.Injective w') {g : Matrix ι ι (Fv F v)} (hg : Rad w' g) (N : ℕ) :
    ∀ w : ι → ℤ, Function.Injective w → (inv2 w w').card = N → ∃ (μ : ι → ℤ) (M : ℕ), HasIwasawaExponent w g μ ∧
      (∀ a, |μ a| ≤ M) ∧ ∀ (y : ι → ℝ) (X : ℝ), 0 ≤ X → (∀ a b, w b < w a → w' a < w' b → X ≤ y a - y b) →
        X * M ≤ ∑ a, μ a * y a := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro w hw hN
    rcases (inv2 w w').eq_empty_or_nonempty with e | e
    · refine ⟨0, 0, ⟨g, 1, fun a b h => hg a b (not_lt.1 fun k => ?_), IsIntegralMatrix₃.one, by simp, by simp [DG_zero_eq_one]⟩,
        by simp, by simp⟩
      have : (b, a) ∈ inv2 w w' := mem_filter.2 ⟨mem_univ _,
        lt_of_le_of_ne h fun x => by rw [show a = b from hw x] at k; omega, k⟩
      simp [e] at this
    obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : ι × ι => w p.1 - w p.2) e
    obtain ⟨h3, h4⟩ : w b < w a ∧ w' a < w' b := (mem_filter.1 h1).2
    have adj : ∀ c, w b < w c → w a ≤ w c := fun c hc => not_lt.1 fun k => by
      rcases lt_trichotomy (w' c) (w' b) with x | x | x
      · have := h2 (c, b) (mem_filter.2 ⟨mem_univ _, hc, x⟩); simp only at this; omega
      · rw [hw' x] at hc; omega
      · have := h2 (a, c) (mem_filter.2 ⟨mem_univ _, k, h4.trans x⟩); simp only at this; omega
    have sub : ∀ c d, (w ∘ Equiv.swap a b) d < (w ∘ Equiv.swap a b) c → w' c < w' d → w d < w c := by
      intro c d x y
      have cs : ∀ c, (c = a ∧ (w ∘ Equiv.swap a b) c = w b) ∨ (c = b ∧ (w ∘ Equiv.swap a b) c = w a) ∨
          ((w c < w b ∨ w a < w c) ∧ (w ∘ Equiv.swap a b) c = w c) := fun c => by
        by_cases p : c = a
        · exact .inl ⟨p, by simp [p]⟩
        by_cases q : c = b
        · exact .inr (.inl ⟨q, by simp [q]⟩)
        have n1 : w c ≠ w a := fun z => p (hw z)
        have n2 : w c ≠ w b := fun z => q (hw z)
        have := adj c
        exact .inr (.inr ⟨by omega, by simp [Equiv.swap_apply_of_ne_of_ne p q]⟩)
      rcases cs c with ⟨rfl, p⟩ | ⟨rfl, p⟩ | ⟨p', p⟩ <;> rcases cs d with ⟨rfl, q⟩ | ⟨rfl, q⟩ | ⟨q', q⟩ <;> omega
    have lt : (inv2 (w ∘ Equiv.swap a b) w').card < N := hN ▸ card_lt_card ⟨fun p hp => mem_filter.2 ⟨mem_univ _,
      sub _ _ (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2, (mem_filter.1 hp).2.2⟩, fun hs => by
        have := (mem_filter.1 (hs h1)).2.1
        simp at this; omega⟩
    obtain ⟨μ, M, a1, a2, a3⟩ := ih _ lt _ (hw.comp (Equiv.swap a b).injective) rfl
    obtain ⟨m, hm⟩ := hasIwasawaExponent_of_swap hw h3 adj a1
    refine ⟨_, M + m, hm, fun c => ?_, fun y X X0 hy => ?_⟩
    · have := a2 c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      rw [abs_le] at this ⊢
      split_ifs <;> push_cast <;> omega
    · have p := a3 y X X0 fun c d x z => hy c d (sub c d x z) z
      have q := mul_le_mul_of_nonneg_left (hy a b h3 h4) (Nat.cast_nonneg (α := ℝ) m)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
        sum_add_distrib, sum_sub_distrib, Int.cast_ite, ite_mul, Int.cast_zero, zero_mul, sum_ite_eq', mem_univ,
        if_true, Int.cast_natCast]
      push_cast; linarith
end WhittakerFunctionals
