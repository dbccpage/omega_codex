import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps

open NumberField MvPolynomial Matrix GaussianFoundations.Integers GaussianVarieties Projectivization
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
variable {E ι V T : Type} [Field E]

theorem finite_pow [Finite ι] {q : ℕ} (l : 1 < q) : {x : Projectivization E (ι → E) | ∃ c, ∀ i, x.rep i ^ q = c * x.rep i}.Finite := by
  have f : {a : E | a ^ q = a}.Finite := ((Polynomial.X ^ q - Polynomial.X : Polynomial E).roots.finite_toSet).subset fun a (h : _ = _) => by
    simp [FiniteField.X_pow_card_sub_X_ne_zero E l, h]
  have : Finite {v : ι → E | v ≠ 0 ∧ ∀ i, v i ^ q = v i} := (Set.Finite.pi' fun _ : ι => f).subset fun _ h => h.2
  refine (Set.finite_range fun v : {v : ι → E | v ≠ 0 ∧ ∀ i, v i ^ q = v i} => mk E v.1 v.2.1).subset fun x ⟨c, h⟩ => ?_
  obtain ⟨i, (n : x.rep i ≠ 0)⟩ := Function.ne_iff.1 x.rep_nonzero
  refine ⟨⟨(x.rep i)⁻¹ • x.rep, smul_ne_zero (inv_ne_zero n) x.rep_nonzero, fun j => ?_⟩, ((mk_eq_mk_iff' ..).2 ⟨_, rfl⟩).trans x.mk_rep⟩
  have : c ≠ 0 := left_ne_zero_of_mul (h i ▸ pow_ne_zero q n)
  rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, h, h]
  field_simp

theorem card_slots [Fintype T] {A : (V → E) → Prop} {B : T → (ι → E) → Prop} (j : T → (ι → E) → V → E) (hom : ∀ t (c : E) x, j t (c • x) = c • j t x)
    (inj : ∀ t t' x x', x ≠ 0 → j t x = j t' x' → t = t' ∧ x = x') (h : ∀ y ≠ 0, A y ↔ ∃ t x, B t x ∧ y = j t x) (sm : ∀ t (c : E) x, B t x → B t (c • x))
    (fin : ∀ t, {x : Projectivization E (ι → E) | B t x.rep}.Finite) :
    {y : Projectivization E (V → E) | A y.rep}.ncard = ∑ t, {x : Projectivization E (ι → E) | B t x.rep}.ncard := by
  have z (t) : j t 0 = 0 := by simpa using hom t 0 0
  have ne (t) {x} (n : x ≠ 0) : j t x ≠ 0 := fun e => n (inj t t x 0 n (e.trans (z t).symm)).2
  have (t : T) : Finite {x : Projectivization E (ι → E) | B t x.rep} := fin t
  refine .trans (Nat.card_eq_of_bijective (α := Σ t, {x : Projectivization E (ι → E) | B t x.rep}) (β := {y : Projectivization E (V → E) | A y.rep})
    (fun x => ⟨mk E _ (ne x.1 x.2.1.rep_nonzero), (h _ (rep_nonzero _)).2 ?_⟩) ⟨?_, ?_⟩).symm Nat.card_sigma
  · obtain ⟨c, k⟩ := exists_smul_eq_mk_rep E _ (ne x.1 x.2.1.rep_nonzero)
    exact ⟨_, _, sm _ c _ x.2.2, k.symm.trans (hom ..).symm⟩
  · rintro ⟨t, x, _⟩ ⟨t', x', _⟩ e
    obtain ⟨c, k⟩ := (mk_eq_mk_iff' ..).1 (congrArg Subtype.val e)
    obtain ⟨rfl, k⟩ := inj _ _ _ _ x.rep_nonzero (k.symm.trans (hom ..).symm)
    obtain rfl : x = x' := x.mk_rep.symm.trans (((mk_eq_mk_iff' ..).2 ⟨c, k.symm⟩).trans x'.mk_rep)
    rfl
  · rintro ⟨y, m⟩
    obtain ⟨t, x, b, e⟩ := (h _ y.rep_nonzero).1 m
    have n : x ≠ 0 := by rintro rfl; exact y.rep_nonzero (e.trans (z t))
    obtain ⟨c, k⟩ := exists_smul_eq_mk_rep E x n
    exact ⟨⟨t, mk E x n, show B t _ from k ▸ sm t c x b⟩, Subtype.ext (((mk_eq_mk_iff' ..).2 ⟨(c : E), by rw [e, ← hom]; exact congrArg (j t) k⟩).trans y.mk_rep)⟩

theorem card_fixed [Fintype T] [Fintype ι] [Fintype V] {W : Matrix (T × ι) V E} {C : Matrix V (T × ι) E} (l : ∀ w, W *ᵥ C *ᵥ w = w) (r : ∀ y, C *ᵥ W *ᵥ y = y)
    {Pt : (V → E) → Prop} {Sol : T → (ι → E) → Prop} (pt : ∀ z ≠ 0, Pt z ↔ ∃ t, (∀ t' ≠ t, ∀ i, (W *ᵥ z) (t', i) = 0) ∧ Sol t fun i => (W *ᵥ z) (t, i))
    (sm : ∀ t (c : E) x, Sol t x → Sol t (c • x)) {q : ℕ} (two : 1 < q) {π : T → T} (inj : Function.Injective π) {G : (V → E) → V → E}
    (g : ∀ y t i, (W *ᵥ G y) (t, i) = (W *ᵥ y) (π t, i) ^ q) : {y : Projectivization E (V → E) | Pt y.rep ∧ ∃ c, ∀ a, G y.rep a = c * y.rep a}.ncard =
      ∑ t with π t = t, {x : Projectivization E (ι → E) | Sol t x.rep ∧ ∃ c, ∀ i, x.rep i ^ q = c * x.rep i}.ncard := by
  have q0 : q ≠ 0 := by omega
  rw [Finset.sum_subtype (p := fun t => π t = t) _ (by simp)]
  refine card_slots (A := fun y => Pt y ∧ ∃ c, ∀ a, G y a = c * y a) (B := fun (t : {t // π t = t}) x => Sol t x ∧ ∃ c, ∀ i, x i ^ q = c * x i)
    (fun t x => C *ᵥ fun s => if s.1 = t then x s.2 else 0) (fun t c x => ?_) (fun t t' x x' n e => ?_) (fun y n => ⟨fun ⟨a, c, b⟩ => ?_, ?_⟩)
    (fun t c x ⟨a, d, b⟩ => ⟨sm _ _ _ a, c ^ (q - 1) * d, fun i => ?_⟩) fun t => (finite_pow two).subset fun _ => And.right
  · rw [← mulVec_smul]
    congr 1 with s
    simp
  · replace e := congrArg (W *ᵥ ·) e
    simp only [l] at e
    obtain rfl : t = t' := by_contra fun k => n (funext fun i => by simpa [Subtype.ext_iff.not.1 k] using congrFun e (t, i))
    exact ⟨rfl, funext fun i => by simpa using congrFun e (t, i)⟩
  · obtain ⟨t, u, v⟩ := (pt y n).1 a
    have k (t i) : (W *ᵥ y) (π t, i) ^ q = c * (W *ᵥ y) (t, i) := by rw [← g, show G y = c • y from funext b, mulVec_smul]; rfl
    have e : W *ᵥ y = fun s => if s.1 = t then (W *ᵥ y) (t, s.2) else 0 := funext fun ⟨t', i⟩ => by
      split_ifs with h
      exacts [congrArg (fun t => (W *ᵥ y) (t, i)) h, u _ h i]
    have f : π t = t := by
      obtain ⟨t', rfl⟩ := Finite.surjective_of_injective inj t
      refine congrArg π (by_contra fun h => n ?_)
      have (i : ι) : (W *ᵥ y) (π t', i) = 0 := (pow_eq_zero_iff q0).1 (by rw [k, u _ (Ne.symm h), mul_zero])
      rw [← r y, e]
      simp [this, ← Pi.zero_def]
    exact ⟨⟨t, f⟩, _, ⟨v, c, fun i => by rw [← k, f]⟩, (r y).symm.trans (congrArg _ e)⟩
  · rintro ⟨⟨t, f⟩, x, ⟨a, c, b⟩, rfl⟩
    refine ⟨(pt _ n).2 ⟨t, fun t' h i => by simp only [l, h, ite_false], by simpa only [l, ite_true]⟩, c, congrFun (show G _ = c • _ from ?_)⟩
    rw [← r (G _), ← mulVec_smul]
    congr 1 with ⟨t', i⟩
    rw [g, l]
    by_cases h : t' = t
    · simp [h, f, b]
    · simp [h, show π t' ≠ t from fun k => h (inj (k.trans f.symm)), q0]
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero q0
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, b, Nat.add_sub_cancel]
    ring

variable {O : Subring Qbar} {r : Qbar → E}

theorem Red.map_mul (h : Red O r) {α β γ : Type} [Fintype β] {M : Matrix α β Qbar} {N : Matrix β γ Qbar} (m : ∀ a b, M a b ∈ O) (n : ∀ a b, N a b ∈ O) :
    (M * N).map r = M.map r * N.map r := by
  obtain ⟨h, e⟩ := h
  ext a c
  have := e (∑ b, ⟨_, m a b⟩ * ⟨_, n b c⟩)
  simp only [map_sum, _root_.map_mul h] at this
  simp only [e] at this
  simpa [mul_apply] using this.symm

theorem Red.map_one (h : Red O r) {α : Type} [DecidableEq α] : (1 : Matrix α α Qbar).map r = 1 :=
  have ⟨h, e⟩ := h; Matrix.map_one _ ((e 0).symm.trans h.map_zero) ((e 1).symm.trans h.map_one)

open Setting Ground in
theorem s_fix [Ground] : St_fix := fun K ι _ _ _ S P W C hom M => by
  obtain ⟨s, pt⟩ := M.points
  refine ⟨s ∪ (Finset.univ.image (Function.uncurry W) ∪ Finset.univ.image (Function.uncurry C)), fun x O r φ h hφ U B hB n pos => ?_⟩
  have mem {a} m : a ∈ O := (congrArg (· ∈ O) (by simp)).mp (h.raise a m 0).1
  have w (a b) := Finset.mem_union_right s (Finset.mem_union_left (Finset.univ.image (Function.uncurry C)) (Finset.mem_image_of_mem (Function.uncurry W) (Finset.mem_univ (a, b))))
  have w' (a b) : W a b ∈ O := mem (w a b)
  have c (a b) : C a b ∈ O := mem (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (Function.uncurry C) (Finset.mem_univ (a, b)))))
  have l (y) : W.map r *ᵥ C.map r *ᵥ y = y := by rw [mulVec_mulVec, ← h.red.map_mul w' c, M.left, h.red.map_one, one_mulVec]
  have l' (y) : C.map r *ᵥ W.map r *ᵥ y = y := by rw [mulVec_mulVec, ← h.red.map_mul c w', M.right, h.red.map_one, one_mulVec]
  have := card_fixed l l' (Sol := fun t x => ∀ f ∈ S, eval₂ (φ t.1) x f = 0) (pt _ O r φ h.red (fun a m => mem (Finset.mem_union_left _ m)) hφ)
    (fun t c x k f m => by
      obtain ⟨d, e⟩ := hom f m
      have : eval₂ (φ t.1) (c • x) f = c ^ d * eval₂ (φ t.1) x f := by
        simp only [eval₂_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u m => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← e (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum]
          simp [mul_left_comm]
      rw [this, k f m, mul_zero])
    (Nat.one_lt_pow pos.ne' x.1.1.2.one_lt) (π := fun t => (mv (x.2 ^ n) t.1, xor t.2 (decide (t.1 ∈ U))))
    (fun ⟨τ, ε⟩ ⟨τ', ε'⟩ e => by
      obtain rfl : τ = τ' := RingHom.ext fun a => (gal (x.2 ^ n)).injective congr(($e).1 a)
      simpa using e)
    (G := fun y => B.map Int.cast *ᵥ fun b => y b ^ x.1.1.1 ^ n) fun y ⟨τ, ε⟩ i => by
      rw [hB, swapAt, h.red.map_mul (N := W.submatrix _ id) c fun _ _ => w' .., ← mulVec_mulVec, l]
      simp only [mulVec, dotProduct, sum_pow_char_pow, mul_pow, map_apply, submatrix_apply, id, ← M.conj]
      exact Finset.sum_congr rfl fun a _ => congrArg (· * _) (h.raise _ (w _ a) n).2.symm
  refine .trans ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans (congrArg _ (Set.ext fun y =>
    ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, m⟩, fun m => ⟨⟨y, m.1⟩, m.2, rfl⟩⟩))) (this.trans ?_)
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases a : τ ∈ U <;> by_cases b : mv (x.2 ^ n) τ = τ <;> simp [a, b, fixedSolutionCount, solutions]

end GeneralLinearForms.Link.VarietiesAutomorphy
