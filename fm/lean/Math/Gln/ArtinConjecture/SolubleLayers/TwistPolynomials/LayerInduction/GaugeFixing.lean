import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.ZariskiClosure
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F F' R P B Z Δ σ : Type} [Field F] [Field F'] [CommRing R] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]

theorem reg_ev {x : σ → F} (a : Finset P → F) (τ : (σ → F) → P → F) (h : ∀ i, (τ · i) ∈ reg x) : (fun y => ev a (τ y)) ∈ reg x := by
  convert (reg x).sum_mem (t := .univ) fun J _ => (reg x).smul_mem ((reg x).prod_mem (t := J) fun i _ => h i) (a J)
  simp [ev]

theorem near_inter [Infinite F] {x x' : σ → F} {Q Q' : (σ → F) → Prop} (h : ∀ᶠ y in near x, Q y) (h' : ∀ᶠ y in near x', Q' y) :
    ∃ y, Q y ∧ Q' y := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨q', h3, h4⟩ := h'
  by_contra! H
  have : q * q' = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, map_zero]; by_contra h; rw [← Ne, mul_ne_zero_iff] at h; exact H y (h2 y h.1) (h4 y h.2)
  obtain rfl | rfl := mul_eq_zero.1 this <;> simp at h1 h3

theorem ev_add_single (a : Finset P → R) (t : P → R) (i : P) (s : R) : ev a (t + Pi.single i s) = ev a t + s * shift a t {i} := by
  rw [← ev_shift, ev, Fintype.sum_eq_add ∅ {i} (by simp)]
  · simp [shift, ev, mul_comm]
  · intro J hJ
    obtain ⟨j, h1, h2⟩ := Finset.not_subset.1 (show ¬ J ⊆ {i} by simpa using hJ)
    rw [Finset.prod_eq_zero h1 (Pi.single_eq_of_ne (by simpa using h2) _), mul_zero]

def one (G : Matrix (P ⊕ Z) (P ⊕ Z) F) (w : P) : Matrix (Unit ⊕ Z) (Unit ⊕ Z) F := G.submatrix (Sum.map (fun _ => w) id) (Sum.map (fun _ => w) id)

theorem ev_one (G : Matrix (P ⊕ Z) (P ⊕ Z) F) (w : P) (t : Unit ⊕ Z → F) : ev (pminor (one G w)) t =
    ev (pminor G) (Sum.elim 0 fun z => t (inr z)) + t (inl ()) * shift (pminor G) (Sum.elim 0 fun z => t (inr z)) {inl w} := by
  have hf : Function.Injective (Sum.map (fun _ : Unit => w) (id : Z → Z)) := Function.Injective.sumMap (fun _ _ _ => rfl) fun _ _ h => h
  rw [← ev_add_single, ← ev_part hf (pminor G) (by simp +contextual [Pi.single_apply]), part_pminor_eq_pminor_submatrix hf, one]
  congr 1; ext (i | i) <;> simp

theorem ev_corner (G : Matrix P P F) (i : P) (k : F) (t : P → F) :
    ev (pminor (G + single i i k)) t = ev (pminor G) t + t i * k * ev (pminor G) (Function.update t i 0) := by
  simp only [ev_pminor]
  have := det_updateRow_add (1 + diagonal t * G) i ((1 + diagonal t * G) i) ((t i * k) • (1 : Matrix P P F) i)
  rw [updateRow_eq_self, det_updateRow_smul] at this
  refine .trans (congrArg det ?_) (this.trans (congrArg (fun M : Matrix P P F => (1 + diagonal t * G).det + t i * k * M.det) ?_)) <;> ext a b <;> by_cases h : a = i
  · subst h; simp [single_apply, one_apply]; split_ifs <;> ring
  · simp [h, Ne.symm h]
  · simp [h]
  · simp [h]

structure Generic (g : Matrix (B ⊕ Z) (B ⊕ Z) F) : Prop where
  card : 4 ≤ Fintype.card Z
  qz : ∀ q z, g (inl q) (inr z) ≠ 0
  zq : ∀ q z, g (inr z) (inl q) ≠ 0
  minor : ∀ a a' b b', a ≠ a' → b ≠ b' → g a b * g a' b' ≠ g a b' * g a' b
  link : ∀ z z', ∃ y, g (inr z) (inr y) ≠ 0 ∧ g (inr z') (inr y) ≠ 0
  cycle : ∃ i j k, g (inr i) (inr j) * g (inr j) (inr k) * g (inr k) (inr i) ≠ g (inr j) (inr i) * g (inr k) (inr j) * g (inr i) (inr k)
  two : ∀ q q', q ≠ q' → ∃ z y, g (inr z) (inl q) * g (inl q') (inr z) * (g (inr y) (inl q') * g (inl q) (inr y)) ≠
    g (inr y) (inl q) * g (inl q') (inr y) * (g (inr z) (inl q') * g (inl q) (inr z))

theorem invol_sum {c : P → P} {c' : Z → Z} (h : Function.Involutive c) (h' : Function.Involutive c') : Function.Involutive (Sum.map c c') := by
  rintro (a | a) <;> simp [h _, h' _]

theorem generic_of_spec {cB : B → B} {cZ : Z → Z} (hB : Function.Involutive cB) (hZ : Function.Involutive cZ) (sp : ∀ z, cZ z ≠ z)
    (big : 5 ≤ Fintype.card Z) (h2 : (2 : F') ≠ 0) {r : ℕ} {g : Pair (B ⊕ Z) F} {U : Pair (B ⊕ Z) F'} (hU : IsUniv (Sum.map cB cZ) r U)
    (s : Spec (ents g) (ents U)) (e) : Generic (g e) := by
  have hc := invol_sum hB hZ
  let x := fun a b : B ⊕ Z => (MvPolynomial.X (e, a, b) : MvPolynomial _ ℤ)
  have back : ∀ {U : Pair (B ⊕ Z) F'}, Spec (ents g) (ents U) → ∀ f f' : MvPolynomial _ ℤ,
      f.aeval (ents U) ≠ f'.aeval (ents U) → f.aeval (ents g) ≠ f'.aeval (ents g) :=
    fun s f f' => by simpa [sub_eq_zero] using mt (s (f - f'))
  have n0 : ∀ a b, b ≠ Sum.map cB cZ a → g e a b ≠ 0 := fun a b h => by
    have := back s (x a b) 0
    simp only [x, MvPolynomial.aeval_X, map_zero] at this
    exact this (hU.ne_zero hc e h)
  have new : ∀ z z', ∃ y, y ≠ z ∧ y ≠ cZ z ∧ y ≠ z' ∧ y ≠ cZ z' := fun z z' => by
    simpa using Finset.exists_mem_notMem_of_card_lt_card (s := {z, cZ z, z', cZ z'}) (t := .univ) (Finset.card_le_four.trans_lt big)
  obtain ⟨i⟩ : Nonempty Z := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j, hj⟩ := new i i
  obtain ⟨k, hk⟩ := new i j
  refine ⟨by omega, fun _ _ => n0 _ _ (by simp), fun _ _ => n0 _ _ (by simp), fun a a' b b' h h' => ?_,
    fun z z' => (new z z').imp fun y h => ⟨n0 _ _ (by simp [h]), n0 _ _ (by simp [h])⟩, ⟨i, j, k, ?_⟩, fun q q' h => ⟨i, j, ?_⟩⟩
  · have := back s (x a b * x a' b') (x a b' * x a' b)
    simp only [x, MvPolynomial.aeval_X, map_mul] at this
    exact this (hU.minor_ne hc e h h')
  · have := back s (x (inr i) (inr j) * x (inr j) (inr k) * x (inr k) (inr i)) (x (inr j) (inr i) * x (inr k) (inr j) * x (inr i) (inr k))
    simp only [x, MvPolynomial.aeval_X, map_mul] at this
    exact this (hU.cycle_ne h2 hc e (by simp; clear * - hj hk; grind))
  · let A : Matrix B Z F' := of fun a z => if a = q ∧ z = i then 0 else 1
    have := back (s.trans (hU.spec (fun _ => fromBlocks 0 A (-(A.submatrix cB cZ)ᵀ) 0)
      ⟨by rintro _ (a | a) (b | b) <;> simp [hB _, hZ _], by simp [diff]⟩))
      (x (inr i) (inl q) * x (inl q') (inr i) * (x (inr j) (inl q') * x (inl q) (inr j)))
      (x (inr j) (inl q) * x (inl q') (inr j) * (x (inr i) (inl q') * x (inl q) (inr i)))
    simp only [x, MvPolynomial.aeval_X, map_mul] at this
    exact this (by simp [ents, A, sp, h.symm, hj, show cZ j ≠ i from fun e => hj.2.1 (by rw [← e, hZ j])])

structure Normal (π : P → B) (m : R) (g : Matrix (B ⊕ Z) (B ⊕ Z) R) (G : Matrix (P ⊕ Z) (P ⊕ Z) R) : Prop where
  inrInrEq : ∀ z y, G (inr z) (inr y) = m * g (inr z) (inr y)
  wz : ∀ w z, G (inl w) (inr z) = g (inl (π w)) (inr z)
  zw : ∀ w z, G (inr z) (inl w) = g (inr z) (inl (π w))

variable {g : Matrix (B ⊕ Z) (B ⊕ Z) F} {π : P → B} {m : F}

theorem Generic.loewy_block_diagonal_equiv (h : Generic g) (m0 : m ≠ 0) {G H : Matrix (P ⊕ Z) (P ⊕ Z) F} (hG : ∀ z y, G (inr z) (inr y) = m * g (inr z) (inr y))
    (hH : ∀ z y, H (inr z) (inr y) = m * g (inr z) (inr y)) (r : Rigid H) (e : pminor G = pminor H) :
    ∃ d : P → F, (∀ a, d a ≠ 0) ∧ G = gauge (Sum.elim d 1) H := by
  obtain ⟨i, j, k, hc⟩ := h.cycle
  obtain ⟨d, d0, rfl | rfl⟩ := ArtinSoluble.G.hartfiel_loewy r e
  · have key : ∀ z y, g (inr z) (inr y) ≠ 0 → d (inr z) = d (inr y) := fun z y n => by
      have := hG z y
      simp only [gauge, of_apply, hH, div_eq_iff (d0 _)] at this
      exact mul_left_cancel₀ (mul_ne_zero m0 n) (by linear_combination this)
    have : ∀ z, d (inr z) = d (inr i) := fun z => (h.link z i).elim fun y n => (key _ _ n.1).trans (key _ _ n.2).symm
    have i0 := d0 (inr i)
    generalize d (inr i) = x at *
    refine ⟨fun a => d (inl a) / x, by simp [d0, i0], ?_⟩
    ext (a | a) (b | b) <;> simp [gauge, this] <;> field_simp
  · have key : ∀ z y, g (inr z) (inr y) = d (inr z) * g (inr y) (inr z) / d (inr y) := fun z y => by
      have := hG z y
      simp only [gauge, of_apply, hH, transpose_apply] at this
      exact mul_left_cancel₀ m0 (by linear_combination -this)
    refine (hc ?_).elim
    rw [key i j, key j k, key k i]
    have := d0 (inr i); have := d0 (inr j); have := d0 (inr k); field_simp

theorem Generic.exists_normal [Infinite F] [Nonempty P] (h : Generic g) (m0 : m ≠ 0) (G₀ : Matrix (P ⊕ Z) (P ⊕ Z) F)
    (h0 : ∀ t : Z → F, ev (pminor G₀) (Sum.elim 0 t) = ev (pminor g) (Sum.elim 0 fun z => m * t z))
    (h1 : ∀ w, ∃ k, ∀ t : Z → F, ev (pminor G₀) (Sum.elim 0 t) ≠ 0 →
      m * slope (pminor G₀) (Sum.elim 0 t) {inl w} = slope (pminor g) (Sum.elim 0 fun z => m * t z) {inl (π w)} + k) :
    ∃ G, pminor G = pminor G₀ ∧ Normal π m g G := by
  have loc : ∀ w, ∃ M, Rigid M ∧ Normal (fun _ : Unit => π w) m g M ∧ pminor (one G₀ w) = pminor M := fun w => by
    obtain ⟨k, hk⟩ := h1 w
    let u : Unit ⊕ Z → F := Sum.elim (fun _ => m⁻¹) 1
    let v : Unit ⊕ Z → F := Sum.elim 1 fun _ => m
    refine ⟨of fun a b => u a * (one g (π w) + single (inl ()) (inl ()) k : Matrix (Unit ⊕ Z) (Unit ⊕ Z) F) a b * v b, ⟨?_, ?_⟩, ?_, ev_injective fun t => ?_⟩
    · have := h.card; simp; omega
    · rintro X ⟨a, ha, a', ha', n⟩ ⟨b, hb, b', hb', n'⟩ th
      have hf : Function.Injective (Sum.map (fun _ : Unit => π w) (id : Z → Z)) := Function.Injective.sumMap (fun _ _ _ => rfl) fun _ _ h => h
      have z : ∀ a ∈ X, ∀ b ∈ Xᶜ, single (inl ()) (inl ()) k a b = 0 := fun a ha b hb => if_neg (by rintro ⟨rfl, rfl⟩; exact hb ha)
      have u0 : ∀ a, u a ≠ 0 ∧ v a ≠ 0 := by simp [u, v, m0]
      have := th a ha a' ha' b hb b' hb'
      simp only [of_apply, Matrix.add_apply, z, ha, ha', hb, hb', one, submatrix_apply] at this
      exact h.minor _ _ _ _ (hf.ne n) (hf.ne n') (mul_left_cancel₀ (a := u a * u a' * v b * v b') (by simp [u0]) (by linear_combination this))
    · constructor <;> intros <;> simp [u, v, one] <;> field_simp
    · by_contra hn
      obtain ⟨t, n1, n2⟩ := near_inter (reg_inv (sub_mem (reg_ev _ id reg_apply) (reg_ev _ id reg_apply)) (sub_ne_zero.2 hn)).2
        (reg_inv (reg_ev (x := 0) (pminor G₀) (fun t : Unit ⊕ Z → F => Sum.elim 0 fun z => t (inr z))
          (Sum.forall.2 ⟨fun _ => zero_mem _, fun z => reg_apply (inr z)⟩)) (by
            change ev _ (Sum.elim 0 0) ≠ 0; rw [Sum.elim_zero_zero, ev_pminor]; simp)).2
      refine n1 (sub_eq_zero.2 ?_)
      have sc : ∀ M : Matrix _ _ F, ev (pminor (of fun a b => u a * M a b * v b)) t = ev (pminor M) fun a => u a * v a * t a := fun M => by
        simp only [ev, pminor_scale, Finset.prod_mul_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have := hk _ n2
      simp only [slope, Ring.inverse_eq_inv', ← h0] at this
      simp only [id, sc, ev_corner, ev_one]
      simp [u, v, ← h0]
      generalize ev (pminor G₀) _ = A at *
      generalize shift (pminor G₀) _ _ = S at *
      generalize shift (pminor g) _ _ = S' at *
      field_simp at this ⊢
      linear_combination t (inl ()) * this
  choose M rM nM eM using loc
  obtain ⟨G, eG, hG⟩ : ∃ G : Matrix (P ⊕ Z) (P ⊕ Z) F, pminor G = pminor G₀ ∧ ∀ z y, G (inr z) (inr y) = m * g (inr z) (inr y) := by
    obtain ⟨w⟩ := ‹Nonempty P›
    obtain ⟨d, d0, e | e⟩ := ArtinSoluble.G.hartfiel_loewy (rM w) (eM w)
    on_goal 1 => refine ⟨gauge (Sum.elim 1 fun z => (d (inr z))⁻¹) G₀, pminor_gauge (by simp [d0]) _, fun z y => ?_⟩
    on_goal 2 => refine ⟨gauge (Sum.elim 1 fun z => d (inr z)) G₀ᵀ, (pminor_gauge (by simp [d0]) _).trans (pminor_transpose _), fun y z => ?_⟩
    all_goals
      have e' : G₀ (inr z) (inr y) = _ := congrFun₂ e (inr z) (inr y)
      have := d0 (inr z); have := d0 (inr y)
      simp [gauge, e', (nM w).inrInrEq]; field_simp
  choose d d0 hd using fun w => h.loewy_block_diagonal_equiv m0 (G := one G w) hG (nM w).inrInrEq (rM w) (.trans (ev_injective fun t => by simp only [ev_one, eG]) (eM w))
  refine ⟨gauge (Sum.elim (fun w => (d w ())⁻¹) 1) G, (pminor_gauge (by simp [d0]) _).trans eG, by simp [gauge, hG], fun w z => ?_, fun w z => ?_⟩
  · have e : G (inl w) (inr z) = _ := congrFun₂ (hd w) (inl ()) (inr z)
    simp [gauge, e, d0, (nM w).wz]
  · have e : G (inr z) (inl w) = _ := congrFun₂ (hd w) (inr z) (inl ())
    simp [gauge, e, d0, (nM w).zw]

theorem Generic.solve (h : Generic g) {q q' : B} (n : q ≠ q') {x y x' y' : F}
    (e : ∀ z, g (inr z) (inl q) * g (inl q') (inr z) * (x - x') + g (inr z) (inl q') * g (inl q) (inr z) * (y - y') = 0) : x = x' := by
  obtain ⟨z, w, n⟩ := h.two q q' n
  exact mul_left_cancel₀ (sub_ne_zero.2 n) (by
    linear_combination g (inr w) (inl q') * g (inl q) (inr w) * e z - g (inr z) (inl q') * g (inl q) (inr z) * e w)

theorem Normal.off_fibre {G H} (hG : Normal π m g G) (hH : Normal π m g H) (h : Generic g) (e : pminor G = pminor H) {w x : P}
    (n : π w ≠ π x) : G (inl w) (inl x) = H (inl w) (inl x) := h.solve n (y := G (inl x) (inl w)) (y' := H (inl x) (inl w)) fun z => by
  have := congrArg (tripleBracket · (inr z) (inl w) (inl x)) e
  simp only [tripleBracket_principalMinor _ inr_ne_inl inr_ne_inl (inl_injective.ne (ne_of_apply_ne π n)), hG.wz, hG.zw, hH.wz, hH.zw] at this
  linear_combination this

def Sep (π : P → B) (G : Matrix P P F) : Prop := ∀ w x, π w = π x → (∀ y, π y ≠ π w → G w y = G x y) → w = x

theorem Normal.rigid {G} (hG : Normal π m g G) (m0 : m ≠ 0) (h : Generic g) (s : Sep π G.toBlocks₁₁) (s' : Sep π G.toBlocks₁₁ᵀ) : Rigid G := by
  classical
  have key : ∀ (g : Matrix (B ⊕ Z) (B ⊕ Z) F) G, Normal π m g G → (∀ q z, g (inl q) (inr z) ≠ 0) →
      (∀ a a' b b', a ≠ a' → b ≠ b' → g a b * g a' b' ≠ g a b' * g a' b) → Sep π G.toBlocks₁₁ →
      ∀ X : Set (P ⊕ Z), X.Nontrivial → 1 < (Finset.univ.filter fun z => inr z ∉ X).card → ¬ Thin G X := by
    rintro g G hG g0 mi s X ⟨a, ha, a', ha', n⟩ hz th
    obtain ⟨z, y, hz, hy, nz⟩ := Finset.one_lt_card_iff.1 hz
    simp only [Finset.mem_filter_univ] at hz hy
    have fib : ∀ a ∈ X, ∀ a' ∈ X, Sum.map π id a = Sum.map π id a' := fun a ha a' ha' => by
      by_contra n
      have := th a ha a' ha' _ hz _ hy
      refine mi _ _ _ _ n (inr_injective.ne nz) ?_
      clear * - this hG m0
      cases a <;> cases a' <;> simp only [hG.wz, hG.inrInrEq, Sum.map_inl, Sum.map_inr, id] at this ⊢ <;> grind
    have e := fib a ha a' ha'
    obtain w | w := a <;> obtain x | x := a' <;> simp at e n
    · refine n (s w x e fun v hv => ?_)
      have := th _ ha _ ha' (inl v) (fun h => hv (by simpa using fib _ h _ ha)) _ hz
      rw [hG.wz, hG.wz, e] at this
      exact mul_right_cancel₀ (g0 _ _) (this.trans (mul_comm _ _))
    · exact n e
  have hc := h.card
  refine ⟨by simp; omega, fun X h1 h2 th => ?_⟩
  refine key gᵀ Gᵀ ⟨fun _ _ => hG.inrInrEq _ _, hG.zw, hG.wz⟩ h.zq (fun a a' b b' n n' e => h.minor b b' a a' n' n (e.trans (mul_comm _ _))) s' Xᶜ h2 ?_
    fun a ha a' ha' b hb b' hb' => (th b (not_not.1 hb) b' (not_not.1 hb') a ha a' ha').trans (mul_comm _ _)
  have h3 := fun n => key g G hG h.qz h.minor s X h1 n th
  have := Finset.card_filter_add_card_filter_not (s := .univ) fun z => inr z ∈ X
  simp at this h3 ⊢; omega

theorem circ_const (hp : (Fintype.card Δ).Prime) (M : Δ → Δ → F) (inv : ∀ h k l, M (h * k) (h * l) = M k l) {k k' : Δ} (n : k ≠ k')
    (e : ∀ l, M k l = M k' l) : ∃ x, ∀ k l, M k l = x := by
  have := Fact.mk hp
  refine ⟨M k 1, fun a b => ?_⟩
  rw [← inv (k / a), div_mul_cancel]
  obtain ⟨j, hj⟩ := mem_powers_of_prime_card (g' := k / a * b) Nat.card_eq_fintype_card (div_ne_one.2 n)
  rw [← hj]; clear hj
  induction j with
  | zero => simp
  | succ j ih => dsimp only at ih ⊢; rw [← ih, e (_ ^ j), ← inv (k / k') k', div_mul_cancel, pow_succ']

theorem circ_sum (M : Δ → Δ → R) (inv : ∀ h k l, M (h * k) (h * l) = M k l) (k k' : Δ) : ∑ l, M l k = ∑ l, M k' l :=
  Fintype.sum_equiv (Equiv.divLeft (k' * k)) _ _ fun l => by rw [← inv (k' / l)]; simp [div_mul_eq_mul_div]

structure Above (g : Matrix B B R) (G : Matrix (B × Δ) (B × Δ) R) : Prop where
  inv : ∀ q q' h k l, G (q, h * k) (q', h * l) = G (q, k) (q', l)
  push : ∀ q q' k, ∑ l, G (q, k) (q', l) = g q q'

def Varies (cB : B → B) (G : Matrix (B × Δ) (B × Δ) F) : Prop :=
  ∀ q q', q' ≠ q → q' ≠ cB q → ∀ x, (¬ ∀ k l, G (q, k) (q', l) = x) ∧ ¬ ∀ k l, G (q', l) (q, k) = x

theorem Normal.unique [CharZero F] {G} {cB : B → B} (hG : Normal (Prod.fst : B × Δ → B) (Fintype.card Δ : F) g G) (h : Generic g)
    (hp : (Fintype.card Δ).Prime) (big : 3 ≤ Fintype.card B)
    (inv : ∀ d : Δ, part (Sum.map (Prod.map id (d * ·)) id) (pminor G) = pminor G)
    (hub : ∀ z w q', ∑ l, (G (inr z) (inl (q', l)) * G (inl (q', l)) (inl w) * G (inl w) (inr z) +
        G (inr z) (inl w) * (G (inl w) (inl (q', l)) * G (inl (q', l)) (inr z))) =
      g (inr z) (inl q') * g (inl q') (inl w.1) * g (inl w.1) (inr z) + g (inr z) (inl w.1) * (g (inl w.1) (inl q') * g (inl q') (inr z)))
    (ne : ∀ q q', q' ≠ q → q' ≠ cB q →
      Fintype.card Δ * ∑ l, br (pminor G) (inl (q, 1)) (inl (q', l)) ≠ br (pminor g) (inl q) (inl q')) :
    Above g.toBlocks₁₁ G.toBlocks₁₁ ∧ Varies cB G.toBlocks₁₁ ∧ ∀ H, Normal Prod.fst (Fintype.card Δ : F) g H → pminor H = pminor G → H = G := by
  have m0 : (Fintype.card Δ : F) ≠ 0 := by simp
  obtain ⟨z, -⟩ := h.cycle
  have tr : ∀ d : Δ, ∃ H, Normal Prod.fst (Fintype.card Δ : F) g H ∧ pminor H = pminor G ∧
      ∀ q q' k l, G (inl (q, d * k)) (inl (q', d * l)) = H (inl (q, k)) (inl (q', l)) := fun d =>
    ⟨G.submatrix (Sum.map (Prod.map id (d * ·)) id) (Sum.map (Prod.map id (d * ·)) id), ⟨hG.inrInrEq, fun _ => hG.wz _, fun _ => hG.zw _⟩,
      (part_pminor_eq_pminor_submatrix ((Function.injective_id.prodMap (mul_right_injective d)).sumMap Function.injective_id) G).symm.trans (inv d), fun _ _ _ _ => rfl⟩
  have inv1 : ∀ q q', q ≠ q' → ∀ d k l, G (inl (q, d * k)) (inl (q', d * l)) = G (inl (q, k)) (inl (q', l)) := fun q q' n d k l => by
    obtain ⟨H, h1, h2, h3⟩ := tr d
    exact (h3 ..).trans (h1.off_fibre hG h h2 n)
  simp only [hG.wz, hG.zw, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hub
  have push1 : ∀ q q', q ≠ q' → ∀ k, ∑ l, G (inl (q, k)) (inl (q', l)) = g (inl q) (inl q') := fun q q' n k =>
    h.solve n (y := ∑ l, G (inl (q', l)) (inl (q, k))) (y' := g (inl q') (inl q)) fun z => by linear_combination hub z (q, k) q'
  have var : Varies cB G.toBlocks₁₁ := fun q q' n n' x => by
    have := ne q q' n n'
    rw [bracket_principalMinor _ (by simpa using n.symm), Finset.sum_congr rfl fun l _ => bracket_principalMinor G (by simp [n.symm]), ← push1 q q' n.symm 1,
      ← push1 q' q n 1, ← circ_sum (fun k l => G (inl (q', k)) (inl (q, l))) (inv1 _ _ n) 1 1] at this
    constructor <;> intro e <;> apply this <;> simp only [toBlocks₁₁, of_apply] at e <;>
      simp [e, ← Finset.sum_mul, ← Finset.mul_sum] <;> ring
  have new : ∀ q, ∃ q', q' ≠ q ∧ q' ≠ cB q := fun q => by
    simpa using Finset.exists_mem_notMem_of_card_lt_card (s := {q, cB q}) (t := .univ) (Finset.card_le_two.trans_lt big)
  have rg : Rigid G := by
    refine hG.rigid m0 h ?_ ?_ <;> rintro ⟨q, k⟩ ⟨q₁, k'⟩ (rfl : q = q₁) e <;> obtain ⟨q', n, n'⟩ := new q <;> by_contra hk
    · obtain ⟨x, hx⟩ := circ_const hp (fun k l => G (inl (q, k)) (inl (q', l))) (inv1 _ _ n.symm) (k := k) (k' := k') (by simpa using hk) fun l => e (q', l) n
      exact (var q q' n n' x).1 hx
    · obtain ⟨x, hx⟩ := circ_const hp (fun k l => G (inl (q', l)) (inl (q, k))) (fun _ _ _ => inv1 _ _ n ..) (k := k) (k' := k') (by simpa using hk) fun l => e (q', l) n
      exact (var q q' n n' x).2 hx
  have uq : ∀ H, Normal Prod.fst (Fintype.card Δ : F) g H → pminor H = pminor G → H = G := fun H hH e => by
    obtain ⟨d, -, rfl⟩ := h.loewy_block_diagonal_equiv m0 hH.inrInrEq hG.inrInrEq rg e
    obtain rfl : d = 1 := funext fun w => by simpa [gauge, hG.wz, h.qz] using hH.wz w z
    ext; simp [gauge]
  have inv2 : ∀ q q' d k l, G (inl (q, d * k)) (inl (q', d * l)) = G (inl (q, k)) (inl (q', l)) := fun q q' d k l => by
    obtain ⟨H, h1, h2, h3⟩ := tr d
    rw [h3, uq H h1 h2]
  refine ⟨⟨inv2, fun q q' k => ?_⟩, var, uq⟩
  obtain rfl | n := eq_or_ne q q'
  · have := hub z (q, k) q
    rw [circ_sum (fun k l => G (inl (q, k)) (inl (q, l))) (inv2 q q) k k] at this
    simp only [toBlocks₁₁, of_apply]
    exact mul_left_cancel₀ (mul_ne_zero (h.qz q z) (h.zq q z)) (by linear_combination this / 2)
  · exact push1 q q' n k

end ArtinSoluble.G.LayerInduction
