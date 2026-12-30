import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShuffleTensor
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Lagrangian
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function Module

variable {ι K : Type} [Fintype ι] [Field K] {c : ι → ι} {d d' : ι → K} {Ω Ω' Ω'' : (ι ⊕ ι → ι ⊕ ι) → K}

def fl (c : ι → ι) (e : ℤˣ) : ι → ι := if e = 1 then id else c

omit [Fintype ι] in
theorem flipPerm_eq (e) : flipPerm c e = Sum.map (fl c e) (fl c e) := by unfold flipPerm fl; split_ifs <;> simp

def formPreservingAction (c : ι → ι) (d : ι → K) (e : ℤˣ) (Ω : (ι ⊕ ι → ι ⊕ ι) → K) := ((∏ z, d z) ^ 2)⁻¹ • monomialTensorAction (flipPerm c e) (flipCoef d e) Ω

def Eqv (c : ι → ι) (Ω Ω' : (ι ⊕ ι → ι ⊕ ι) → K) : Prop := ∃ (d : ι → K) (e u : ℤˣ), (∀ z, d z ≠ 0) ∧ Ω' = ((u : ℤ) : K) • formPreservingAction c d e Ω

theorem formPreservingAction_smul (k : K) (e) : formPreservingAction c d e (k • Ω) = k • formPreservingAction c d e Ω := by simp only [formPreservingAction, monomialTensorAction_smul, smul_comm k]

theorem gaugeAction_signs {P : Type} {lab : ι → P} {k : K} (n : k ≠ 0) (s : P → ℤˣ) (e u : ℤˣ) :
    ((u : ℤ) : K) • formPreservingAction c (fun z => k * (s (lab z) : ℤ)) e Ω = Sym.act c lab (u, e, s) Ω := by
  have a (x) : flipCoef (fun z => k * (s (lab z) : ℤ)) e x = k * flipCoef (fun z => ((s (lab z) : ℤ) : K)) e x := by
    cases x <;> simp [flipCoef, mul_left_comm]
  have b : (∏ z, ((s (lab z) : ℤ) : K)) ^ 2 = 1 := by rw [← Finset.prod_pow]; simp [sq, sign_mul_self]
  ext; simp only [formPreservingAction, Sym.act, Pi.smul_apply, smul_eq_mul, monomialTensorAction, a, Finset.prod_mul_distrib, mul_pow, b, Finset.prod_const,
    Finset.card_univ, Fintype.card_sum, pow_add]
  field_simp

theorem Eqv.map (h : Eqv c Ω Ω') (σ : K →+* K) : Eqv c (σ ∘ Ω) (σ ∘ Ω') := by
  obtain ⟨d, e, u, n, rfl⟩ := h
  have a (x) : σ (flipCoef d e x) = flipCoef (σ ∘ d) e x := by cases x <;> simp [flipCoef]
  exact ⟨σ ∘ d, e, u, by simpa, by ext; simp [formPreservingAction, monomialTensorAction, a]⟩

def dual (c : ι → ι) : ι ⊕ ι → ι ⊕ ι := Sum.elim (.inr ∘ c) (.inl ∘ c)

variable (hc : Involutive c)
include hc

section
omit [Fintype ι]
theorem fl_involutive (e) : Involutive (fl c e) := by unfold fl; split_ifs; exacts [fun _ => rfl, hc]
theorem dual_invol : Involutive (dual c) := fun k => by cases k <;> simp [dual, hc _]

omit hc in
theorem flipCoef_mul (e e' k) : flipCoef d e k * flipCoef d' e' (flipPerm c e k) = flipCoef (fun z => d z * d' (fl c e z)) (e * e') k := by
  cases k <;> simp [flipCoef, flipPerm_eq]; ring

theorem move_move (e e' v) : move c d e (move c d' e' v) = move c (fun z => d z * d' (fl c e z)) (e * e') v := by
  ext; simp only [mono_apply, ← mul_assoc, flipCoef_mul, flipPerm_flipPerm hc]

theorem move_inv (n : ∀ z, d z ≠ 0) (e v) : move c (fun z => (d (fl c e z))⁻¹) e (move c d e v) = v := by
  rw [move_move hc]; ext k; cases k <;> simp [flipCoef, n]
end

theorem gaugeAction_gaugeAction (e e') : formPreservingAction c d e (formPreservingAction c d' e' Ω) = formPreservingAction c (fun z => d z * d' (fl c e z)) (e * e') Ω := by
  simp only [formPreservingAction, monomialTensorAction_smul, monomialTensorAction_comp, flipCoef_mul, comp_def, flipPerm_flipPerm hc, smul_smul, Finset.prod_mul_distrib,
    (fl_involutive hc e).bijective.prod_comp d', mul_pow, mul_inv]

theorem Eqv.trans (h : Eqv c Ω Ω') (k : Eqv c Ω' Ω'') : Eqv c Ω Ω'' := by
  obtain ⟨d', e', u', n', rfl⟩ := h
  obtain ⟨d, e, u, n, rfl⟩ := k
  exact ⟨_, e * e', u * u', fun z => mul_ne_zero (n z) (n' (fl c e z)), by simp [formPreservingAction_smul, gaugeAction_gaugeAction hc, smul_smul]⟩

theorem Eqv.symm (h : Eqv c Ω Ω') : Eqv c Ω' Ω := by
  obtain ⟨d, e, u, n, rfl⟩ := h
  refine ⟨_, e, u, fun z => inv_ne_zero (n (fl c e z)), ?_⟩
  rw [formPreservingAction_smul, gaugeAction_gaugeAction hc, smul_smul, sign_mul_self]
  ext; simp [formPreservingAction, n, monomialTensorAction, flipCoef]

theorem form_eq (v v' : ι ⊕ ι → K) : form c v v' = ∑ k, v k * v' (dual c k) := by
  rw [form, Fintype.sum_sum_type, Finset.sum_add_distrib]
  exact congrArg _ (Fintype.sum_bijective c hc.bijective _ _ (by simp [dual, hc _]))

theorem form_move (e v v') : form c (move c d e v) (move c d e v') = (e : ℤ) * form c v (move c (fun z => d z * d (c z)) 1 v') := by
  simp only [form, Finset.mul_sum]
  refine Fintype.sum_bijective _ (fl_involutive hc e).bijective _ _ fun z => ?_
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [fl, flipPerm, flipCoef, hc _] <;> ring

variable [DecidableEq ι] {w w' : Pair ι K} (h : ∀ t, IsVec (w t))
include h

theorem exists_eq_sign_smul_gaugeAction (h' : ∀ t, IsPluckerVector (w' t)) (n : ∀ z, d z ≠ 0) {e} (hs : ∀ t, space (w' t) = (space (w t)).map (move c d e))
    (hf : ∀ t J, w' t (sel J) = w t (sel J)) (ne : ∀ t, ∃ J, w t (sel J) ≠ 0) : ∃ u : ℤˣ,
      both w' = ((u : ℤ) : K) • formPreservingAction c d e (both w) ∧ ∀ X, tensor w' X = ((u : ℤ) : K) • formPreservingAction c d e (tensor w X) := by
  have key (t) : ∃ u : ℤˣ, w' t = (((u : ℤ) : K) / ∏ z, d z) • monomialTensorAction (flipPerm c e) (flipCoef d e) (w t) := by
    obtain ⟨J, hJ⟩ := ne t
    obtain ⟨v, s⟩ := (h t).isVec_and_space_monomialTensorAction (flipPerm_invol hc e).surjective (isUnit_flipCoef (fun z => (n z).isUnit) e)
    obtain ⟨k, hk⟩ := v.eq_smul ⟨h' t, ne_iff.2 ⟨_, (hf t J).trans_ne hJ⟩⟩ ((hs t).trans s.symm).le
    have i := fl_involutive hc e
    have step (J : Finset ι) : w t (sel J) =
        (k * ∏ z, d z) * ((e ^ J.card * i.toPerm.sign : ℤˣ) : ℤ) * w t (sel (J.image (fl c e))) := by
      have a : flipPerm c e ∘ sel J = sel (J.image (fl c e)) ∘ i.toPerm := by
        ext z; by_cases m : z ∈ J <;> simp [flipPerm_eq, sel, m, i.injective.eq_iff]
      have b (z) : flipCoef d e (sel J z) = (if z ∈ J then ((e : ℤ) : K) else 1) * d z := by unfold sel; split_ifs <;> simp [flipCoef]
      rw [← hf t J, hk]
      simp only [Pi.smul_apply, monomialTensorAction, a, (h t).perm, smul_eq_mul, b, Finset.prod_mul_distrib]
      simp; ring
    have x := step (J.image (fl c e))
    rw [Finset.image_image, i.comp_self, Finset.image_id, Finset.card_image_of_injective _ i.injective] at x
    have y := (step J).symm
    rw [x, ← mul_assoc, mul_eq_right₀ hJ, mul_mul_mul_comm, sign_mul_self, mul_one, mul_self_eq_one_iff] at y
    simp only [← eq_div_iff (Finset.prod_ne_zero_iff.2 fun z _ => n z)] at y
    rcases y with rfl | rfl
    exacts [⟨1, by simpa using hk⟩, ⟨-1, by simpa using hk⟩]
  choose u hu using key
  have : ((u true : ℤ) : K) / (∏ z, d z) * ((u false : ℤ) / ∏ z, d z) = ((u true * u false : ℤˣ) : ℤ) * ((∏ z, d z) ^ 2)⁻¹ := by
    push_cast; ring
  rw [show w' = _ from funext hu]
  exact ⟨u true * u false, by simp only [both_smul, both_monomialTensorAction, formPreservingAction, this, mul_smul], by simp only [tensor_smul, tensor_monomialTensorAction, formPreservingAction, this, mul_smul, implies_true]⟩

variable (iso : ∀ t, ∀ v ∈ space (w t), ∀ v' ∈ space (w t), form c v v' = 0)
include iso

theorem mem_flag_iff {y} : y ∈ flag w true ↔ ∀ z ∈ flag w false, form c z y = 0 := by
  let B : LinearMap.BilinForm K (ι ⊕ ι → K) := (dotProductBilin K K).compl₂ (LinearMap.funLeft K K (dual c))
  have e (v v') : form c v v' = B v v' := form_eq hc v v'
  have nd : B.Nondegenerate := .ofSeparatingLeft fun v z => funext fun k => by
    simpa [← e, form_eq hc, dual_invol hc _, Pi.single_apply] using z (Pi.single k 1 ∘ dual c)
  simp only [e] at iso ⊢
  rw [Submodule.eq_of_le_of_finrank_le (S₁ := flag w true) (S₂ := B.orthogonal (flag w false))
    (sup_le (fun y hy z hz => iso _ z hz.1 y hy) fun y hy z hz => iso _ z hz.2 y hy)
    (by have := finrank_flag h; rw [B.finrank_orthogonal nd]; simp; omega)]
  rfl

variable {r : ℕ} {X : ι ⊕ ι → Bool} (hr : finrank K (flag w true) ≤ Fintype.card ι + r) (hX : Fits r X) (V : ValuationSubring K)
include hr hX

theorem exists_balanced (ne : tensor w X ≠ 0) : ∃ a, (∀ b, V.valuation (tensor w X b) ≤ V.valuation (tensor w X a)) ∧
    Injective fun j => if X j then dual c (a j) else a j := by
  classical
  have : Nonempty (ι ⊕ ι → ι ⊕ ι) := ⟨id⟩
  obtain ⟨a₀, h₀⟩ := Finite.exists_max fun a => V.valuation (tensor w X a)
  let I (k) := ∃ i, X i ∧ dual c (a₀ i) = k
  obtain ⟨a, ⟨mx, eq⟩, mn⟩ := Set.exists_min_image {a | (∀ b, V.valuation (tensor w X b) ≤ V.valuation (tensor w X a)) ∧ ∀ i, X i → a₀ i = a i}
    (fun a => Finset.card {j | I (a j)}) (Set.toFinite _) ⟨a₀, h₀, fun _ _ => rfl⟩
  have ha : tensor w X a ≠ 0 := fun z => ne (funext fun b => by simpa [z] using mx b)
  have pos := (V.valuation.pos_iff).2 ha
  have alt := alt_tensor h X
  have di := dual_invol hc
  have col (j) := (flag_eq_cut h hr hX ha _).ge (alt.col_mem a j)
  have key (i j) (hi : X i = true) (hj : X j = false) : dual c (a i) ≠ a j := fun e => by
    have z := (mem_flag_iff hc h iso).1 (hi ▸ col i) _ (hj ▸ col j)
    rw [form_eq hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ (a j)), update_eq_self, ← di.eq_iff.1 e, update_eq_self,
      add_eq_zero_iff_neg_eq] at z
    refine (V.valuation.map_sum_lt (g := V.valuation (tensor w X a) * V.valuation (tensor w X a)) (mul_pos pos pos).ne' fun k hk => ?_).ne
      ((congrArg V.valuation z.symm).trans (by simp))
    by_cases m : I k
    · obtain ⟨i', x, rfl⟩ := m
      rw [eq _ x] at hk ⊢
      have n : i' ≠ i := by rintro rfl; simp [e] at hk
      rw [di, alt (update a i (a i')) i' i n (x.trans hi.symm) (by simp [n]), mul_zero, map_zero]
      exact mul_pos pos pos
    rw [map_mul]
    refine (mul_le_mul' le_rfl (mx _)).trans_lt (mul_lt_mul_of_pos_right (not_le.1 fun le => ?_) pos)
    refine (mn (update a j k) ⟨fun b => (mx b).trans le, fun i x => ?_⟩).not_gt (Finset.card_lt_card ⟨fun x => ?_, fun s => m ?_⟩)
    · rw [update_of_ne (by rintro rfl; simp [hj] at x), eq i x]
    · by_cases n : x = j <;> simp [n, m]
    · simpa using @s j (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, by rw [eq i hi, e]⟩)
  refine ⟨a, mx, fun i j e => by_contra fun n => ?_⟩
  cases hi : X i <;> cases hj : X j <;> simp only [hi, hj, Bool.false_eq_true, if_false, if_true] at e
  exacts [ha (alt a i j n (hi.trans hj.symm) e), key j i hj hi e.symm, key i j hi hj e, ha (alt a i j n (hi.trans hj.symm) (di.injective e))]

theorem mem_of_eqv {G : Type} [Group G] [Fintype G] (ρ : G →* Equiv.Perm ι) (tr : ∀ z, ∃ g, ρ g z = c z)
    (inv : ∀ g a, tensor w X (Sum.map (ρ g) (ρ g) ∘ a) = tensor w X a) (eq : Eqv c (tensor w X) Ω) {P : K}
    (hΩ : ∀ a, P * Ω a ∈ V) (b) : P * tensor w X b ∈ V := by
  by_cases ne : tensor w X = 0
  · simp [ne]
  obtain ⟨a, mx, inj⟩ := exists_balanced hc h iso hr hX V ne
  obtain ⟨d, e, u, n, rfl⟩ := eq
  let δ (z) := V.valuation (d (fl c e z))
  let pl : ι ⊕ ι → ι := Sum.elim id id
  have vs (u : ℤˣ) : V.valuation ((u : ℤ) : K) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have le (g) : ((∏ z, δ z) ^ 2)⁻¹ * ((∏ j, δ (ρ g (pl (a j)))) * (V.valuation P * V.valuation (tensor w X a))) ≤ 1 := by
    have x (k) : V.valuation (flipCoef d e (flipPerm c e (Sum.map (ρ g) (ρ g) k))) = δ (ρ g (pl k)) := by
      cases k <;> simp [flipCoef, flipPerm_eq, vs, δ, pl]
    have := (V.valuation_le_one_iff _).2 (hΩ (flipPerm c e ∘ Sum.map (ρ g) (ρ g) ∘ a))
    rw [(fl_involutive hc e).bijective.prod_comp fun z => V.valuation (d z)]
    simpa only [formPreservingAction, Pi.smul_apply, smul_eq_mul, monomialTensorAction, map_mul, vs, one_mul, map_inv₀, map_pow, map_prod, comp_apply, x,
      ← comp_assoc (flipPerm c e) (flipPerm c e), (flipPerm_invol hc e).comp_self, id_comp, inv, mul_left_comm (V.valuation P)] using this
  have av (z) : ∏ g, δ (ρ g (c z)) = ∏ g, δ (ρ g z) := by
    obtain ⟨x, hx⟩ := tr z
    exact Fintype.prod_equiv (.mulRight x) _ _ (by simp [hx])
  have wt : ∏ g, ∏ j, δ (ρ g (pl (a j))) = ∏ _g : G, (∏ z, δ z) ^ 2 := by
    rw [Finset.prod_comm, Fintype.prod_bijective _ inj.bijective_of_finite _ (fun k => ∏ g, δ (ρ g (pl k))), Finset.prod_comm]
    · simp [pl, Equiv.prod_comp _ δ, sq]
    · intro j; split_ifs; swap; rfl
      cases a j <;> exact (av _).symm
  have := Finset.prod_le_one' (s := .univ) fun g _ => le g
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, wt, Finset.prod_inv_distrib,
    inv_mul_cancel_left₀ (by simp [Finset.prod_eq_zero_iff, δ, n]), Finset.prod_const] at this
  exact (V.valuation_le_one_iff _).1 (((map_mul ..).trans_le (mul_le_mul' le_rfl (mx b))).trans ((pow_le_one_iff Fintype.card_ne_zero).1 this))

end ArtinSoluble.L.LagrangianBundles
