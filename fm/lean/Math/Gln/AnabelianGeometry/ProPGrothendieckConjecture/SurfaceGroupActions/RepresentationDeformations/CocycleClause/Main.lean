import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.DualNumberTraceIdentity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {C n : Type} [Field C] [CharZero C] [Fintype n] [DecidableEq n] {g m l₀ : ℕ}
abbrev matrixLinearCombination (Y : Fin g ⊕ Fin g → Matrix n n C) : (Fin g ⊕ Fin g → C) →ₗ[C] Matrix n n C := Fintype.linearCombination C Y
def c2H (m l₀ : ℕ) (Y ξ : Fin g ⊕ Fin g → Matrix n n C) : Prop :=
  ∀ x u, mu x u = 0 → ∀ l > l₀, (fq (m * l) (c2d (matrixLinearCombination Y x) (matrixLinearCombination ξ x)) (c2d (matrixLinearCombination Y u) (matrixLinearCombination ξ u))).snd = 0
def isCommutatorAddScalar (Y ξ : Fin g ⊕ Fin g → Matrix n n C) : Prop := ∃ (Z : Matrix n n C) (s : _ → C), ∀ k, ξ k = Z * Y k - Y k * Z + scalar n (s k)
variable {Y ξ : Fin g ⊕ Fin g → Matrix n n C} {o o' : Fin g} {a : n → C}
omit [CharZero C] in
theorem c2_red (m1 : 1 ≤ m) (h : c2H m l₀ Y ξ) (Z : Matrix n n C) (s : _ → C)
    (k : ∀ ζ, (∀ k, ζ k = ξ k - (Z * Y k - Y k * Z) - scalar n (s k)) → c2H m l₀ Y ζ → isCommutatorAddScalar Y ζ) : isCommutatorAddScalar Y ξ := by
  obtain ⟨Z', s', e⟩ := k (fun k => ξ k - (Z * Y k - Y k * Z) - scalar n (s k)) (fun _ => rfl) fun x u xu l hl => by
    have e : ∀ x, c2d (matrixLinearCombination Y x) (matrixLinearCombination (fun k => ξ k - (Z * Y k - Y k * Z) - scalar n (s k)) x) =
        c2d (matrixLinearCombination Y x) (matrixLinearCombination ξ x - (Z * matrixLinearCombination Y x - matrixLinearCombination Y x * Z)) - scalar n (.inr (∑ k, x k * s k)) := fun x => by
      have : matrixLinearCombination (fun k => ξ k - (Z * Y k - Y k * Z) - scalar n (s k)) x = matrixLinearCombination ξ x - (Z * matrixLinearCombination Y x - matrixLinearCombination Y x * Z) - scalar n (∑ k, x k * s k) := by
        simp only [Fintype.linearCombination_apply, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum]
        congr 2
        ext k i j
        by_cases h : i = j <;> simp [h]
      rw [this]
      generalize ∑ k, x k * s k = c
      ext i j <;> by_cases h : i = j <;> simp [h]
    rw [e, e, c2_tr _ (Nat.mul_pos m1 (by omega)), c2_gauge]
    exact h x u xu l hl
  refine ⟨Z + Z', s + s', fun k => ?_⟩
  have := e k
  simp only [sub_eq_iff_eq_add] at this
  rw [this, Pi.add_apply, map_add]
  noncomm_ring
omit [CharZero C] in
theorem c2_mu (s : C) (w u : Fin g ⊕ Fin g → C) : mu (Pi.single (.inl o) 1 + s • w) u = u (.inr o) + s * mu w u := by
  simp [mu, Pi.single_apply, add_mul, Finset.mul_sum, mul_sub, mul_assoc, add_sub_assoc, Finset.sum_add_distrib]
omit [CharZero C] in
theorem c2_mul (u : Fin g ⊕ Fin g → C) : mu (Pi.single (.inl o) 1) u = u (.inr o) := by simpa using c2_mu (o := o) 0 u u
omit [CharZero C] in
theorem mu_single_inr (u : Fin g ⊕ Fin g → C) : mu (Pi.single (.inr o) 1) u = -u (.inl o) := by simp [mu, Pi.single_apply]
theorem c2_one (m1 : 1 ≤ m) (m2 : Even m) (ha : c2g m a) (ya : Y (.inl o) = diagonal a) (h : c2H m l₀ Y ξ) (u) (hu : u (.inr o) = 0) (i j : n) (ij : i ≠ j) :
    (ξ (.inl o) i i - ξ (.inl o) j j) * (matrixLinearCombination Y u i j * matrixLinearCombination Y u j i) = 0 ∧ (ξ (.inl o) = 0 → matrixLinearCombination Y u i j * matrixLinearCombination ξ u j i + matrixLinearCombination ξ u i j * matrixLinearCombination Y u j i = 0) := by
  have := c2_key (A := C) .id m1 m2 ha (ξ (.inl o)) (matrixLinearCombination Y u) (matrixLinearCombination ξ u) l₀ (fun l hl => by
    simpa [ya] using h (Pi.single (.inl o) 1) u (by rw [c2_mul, hu]) l hl) i j ij
  refine ⟨this.1, fun e => ?_⟩
  have z : c2z a (0 : Matrix n n C) = 0 := by ext; simp [c2z]
  simpa [e, z] using this.2
theorem c2_two (m1 : 1 ≤ m) (m2 : Even m) (ha : c2g m a) (ya : Y (.inl o) = diagonal a) (h : c2H m l₀ Y ξ) (xa : ξ (.inl o) = 0) (w u v)
    (hu : ∀ s : C, (u + s • v) (.inr o) + s * mu w (u + s • v) = 0) (W U V) (hW : W = c2d (matrixLinearCombination Y w) (matrixLinearCombination ξ w)) (hU : U = c2d (matrixLinearCombination Y u) (matrixLinearCombination ξ u))
    (hV : V = c2d (matrixLinearCombination Y v) (matrixLinearCombination ξ v)) (i j : n) (ij : i ≠ j) : ((W i i - W j j) * (U i j * U j i)).snd = 0 ∧
      (U i j * (V - (c2z a W * U - U * c2z a W)) j i + (V - (c2z a W * U - U * c2z a W)) i j * U j i).snd = 0 := by
  refine c2_key (TrivSqZeroExt.sndHom C C) m1 m2 ha W U V l₀ (fun l hl => c2_der _ _ _ _ _ _ fun s => ?_) i j ij
  have := h (Pi.single (.inl o) 1 + s • w) (u + s • v) (by rw [c2_mu, hu]) l hl
  rw [← this, TrivSqZeroExt.sndHom_apply]
  subst hW hU hV
  congr 2 <;> ext i j <;> by_cases h : i = j <;> simp [h, ya, xa, TrivSqZeroExt.algebraMap_eq_inl]
def offDiagonalFormsIndependent (o' : Fin g) (Y : Fin g ⊕ Fin g → Matrix n n C) : Prop := ∀ i j, i ≠ j → Y (.inl o') i j * Y (.inr o') j i ≠ Y (.inl o') j i * Y (.inr o') i j
omit [CharZero C] [Fintype n] [DecidableEq n] in
theorem c2_gen (oo : o ≠ o') (hv : offDiagonalFormsIndependent o' Y) (i j : n) (ij : i ≠ j) (c d : C) : ∃ u, u (.inl o) = 0 ∧ u (.inr o) = 0 ∧ matrixLinearCombination Y u i j = c ∧ matrixLinearCombination Y u j i = d := by
  have e := sub_ne_zero.2 (hv i j ij)
  set D := Y (.inl o') i j * Y (.inr o') j i - Y (.inl o') j i * Y (.inr o') i j with hD
  refine ⟨Pi.single (.inl o') ((c * Y (.inr o') j i - d * Y (.inr o') i j) / D) + Pi.single (.inr o') ((d * Y (.inl o') i j - c * Y (.inl o') j i) / D),
    by simp [oo], by simp [oo], ?_, ?_⟩ <;> simp <;> field_simp <;> rw [hD] <;> ring
omit [Field C] [CharZero C] [Fintype n] [DecidableEq n] in
theorem c2_const [Zero C] (f : n → C) (h : ∀ i j, i ≠ j → f i = f j) : ∃ s, ∀ i, f i = s := by
  cases isEmpty_or_nonempty n with
  | inl _ => exact ⟨0, fun i => isEmptyElim i⟩
  | inr e => exact e.elim fun j => ⟨f j, fun i => (eq_or_ne i j).elim (fun e => e ▸ rfl) (h i j)⟩
theorem c2_s3 (m1 : 1 ≤ m) (m2 : Even m) (ha : c2g m a) (ya : Y (.inl o) = diagonal a) (oo : o ≠ o') (hv : offDiagonalFormsIndependent o' Y) (h : c2H m l₀ Y ξ)
    (x0 : ∀ k ≠ .inr o, ξ k = 0) : isCommutatorAddScalar Y ξ := by
  have xa := x0 (.inl o) (by simp)
  have xl : ∀ u, matrixLinearCombination ξ u = u (.inr o) • ξ (.inr o) := fun u => by
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single (.inr o) (fun k _ hk => by simp [x0 k hk]) (by simp)]
  obtain ⟨s, hs⟩ := c2_const (fun i => ξ (.inr o) i i) fun i j ij => by
    obtain ⟨u, u1, u2, u3, u4⟩ := c2_gen oo hv i j ij 1 1
    have := (c2_two m1 m2 ha ya h xa (Pi.single (.inr o) 1) u 0 (fun s => by simp [mu_single_inr, u1, u2]) _ _ _ rfl rfl rfl i j ij).1
    simpa [xl u, u2, u3, u4, sub_eq_zero] using this
  have off : ∀ i j, i ≠ j → ξ (.inr o) i j = 0 := fun i j ij => by
    have p1 := (c2_two m1 m2 ha ya h xa (Pi.single (.inl o') 1) (Pi.single (.inr o') 1) (Pi.single (.inr o) (-1))
      (fun s => by simp [c2_mul, oo, oo.symm]) _ _ _ rfl rfl rfl i j ij).2
    have p2 := (c2_two m1 m2 ha ya h xa (Pi.single (.inr o') 1) (Pi.single (.inl o') 1) (Pi.single (.inr o) 1)
      (fun s => by simp [mu_single_inr]) _ _ _ rfl rfl rfl i j ij).2
    have e1 := x0 (.inl o') (by simp)
    have e2 := x0 (.inr o') (by simp [oo.symm])
    simp [e1, e2, mul_apply, TrivSqZeroExt.snd_sum, c2z] at p1 p2
    refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 (hv i j ij))
    linear_combination -Y (.inl o') i j * p1 - Y (.inr o') i j * p2
  refine ⟨0, Pi.single (.inr o) s, fun k => ?_⟩
  by_cases hk : k = .inr o
  · subst hk
    ext i j
    by_cases ij : i = j
    · simp [ij, hs]
    · simp [ij, off i j ij]
  · simp [hk, x0 k hk]
def cocycleClause (a : n → C) (V : Matrix n n C) : Prop := ∀ t : n → n → C, (∀ i j, t i j = -t j i) →
  (∀ i j, i ≠ j → ∑ k, (t i j + t j k + t k i) * (V i j * V j k * V k i - V j i * V i k * V k j) * ((a i - a k)⁻¹ + (a j - a k)⁻¹) = 0) → ∃ τ : n → C, ∀ i j, t i j = τ i - τ j
omit [CharZero C] in
theorem mu_self₂ (u : Fin g ⊕ Fin g → C) : mu u u = 0 := by simp [mu, mul_comm]
theorem c2_s2 (m1 : 1 ≤ m) (m2 : Even m) (ha : c2g m a) (ya : Y (.inl o) = diagonal a) (oo : o ≠ o') (hv : offDiagonalFormsIndependent o' Y) (ht : cocycleClause a (Y (.inl o'))) (h : c2H m l₀ Y ξ)
    (xa : ξ (.inl o) = 0) (t : n → n → C) (t1 : ∀ i j, t i j = -t j i) (t2 : ∀ k ≠ .inr o, ∀ i j, ξ k i j = t i j * Y k i j) : isCommutatorAddScalar Y ξ := by
  obtain ⟨τ, hτ⟩ := ht t t1 fun i j ij => by
    have p := (c2_two m1 m2 ha ya h xa (Pi.single (.inl o') 1) (Pi.single (.inl o') 1) 0 (fun s => by simp [mu_self₂]) _ _ _ rfl rfl rfl i j ij).2
    have z : c2d (0 : Matrix n n C) 0 = 0 := rfl
    rw [map_zero, map_zero, z, zero_sub, neg_sub] at p
    simp only [Matrix.sub_apply, mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      TrivSqZeroExt.snd_sum] at p
    rw [← p]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c2z, t2 (.inl o') (by simp)]
    rw [t1 j i, t1 k j, t1 i k, ← neg_sub (a i) (a k), ← neg_sub (a j) (a k), inv_neg, inv_neg]
    ring
  refine c2_red m1 h (diagonal τ) 0 fun ζ e k => c2_s3 m1 m2 ha ya oo hv k fun k hk => ?_
  ext i j
  simp [e, t2 k hk, hτ]
  ring
theorem c2_s1 (m1 : 1 ≤ m) (m2 : Even m) (ha : c2g m a) (ya : Y (.inl o) = diagonal a) (oo : o ≠ o') (hv : offDiagonalFormsIndependent o' Y) (ht : cocycleClause a (Y (.inl o'))) (h : c2H m l₀ Y ξ)
    (xa : ξ (.inl o) = 0) : isCommutatorAddScalar Y ξ := by
  have q := fun u hu i j ij => (c2_one m1 m2 ha ya h u hu i j ij).2 xa
  have : ∀ i j, ∃ t : C, (i = j → t = 0) ∧ (i ≠ j → ∀ u, u (.inr o) = 0 → matrixLinearCombination ξ u i j = t * matrixLinearCombination Y u i j) := fun i j => by
    by_cases ij : i = j
    · exact ⟨0, by simp, by simp [ij]⟩
    obtain ⟨v, -, v2, v3, v4⟩ := c2_gen oo hv i j ij 0 1
    refine ⟨-matrixLinearCombination ξ v j i, by simp [ij], fun _ u hu => ?_⟩
    have q1 := q u hu i j ij
    have q2 := q v v2 i j ij
    have q3 := q (u + v) (by simp [hu, v2]) i j ij
    simp only [map_add, Matrix.add_apply, v3, v4] at q2 q3
    linear_combination q3 - q1 - (1 + matrixLinearCombination Y u j i) * q2
  choose t t0 t2 using this
  have t1 : ∀ i j, t i j = -t j i := fun i j => by
    by_cases ij : i = j
    · simp [ij, t0]
    obtain ⟨v, -, v2, v3, v4⟩ := c2_gen oo hv i j ij 1 1
    have q2 := q v v2 i j ij
    rw [t2 i j ij v v2, t2 j i (Ne.symm ij) v v2, v3, v4] at q2
    linear_combination q2
  have r : ∀ u, u (.inr o) = 0 → ∀ i j, i ≠ j → (matrixLinearCombination ξ u i i - matrixLinearCombination ξ u j j) * (matrixLinearCombination Y u i j * matrixLinearCombination Y u j i) = 0 := fun u hu i j ij => by
    have p := (c2_two m1 m2 ha ya h xa u u 0 (fun s => by simp [mu_self₂, hu]) _ _ _ rfl rfl rfl i j ij).1
    simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, dualPairMatrix_fst, dualPairMatrix_snd] at p
    linear_combination p - (matrixLinearCombination Y u i i - matrixLinearCombination Y u j j) * q u hu i j ij
  have : ∀ k, ∃ s : C, (ξ k = 0 → s = 0) ∧ (k ≠ .inr o → ∀ i, ξ k i i = s) := fun k => by
    by_cases hk : k = .inr o
    · exact ⟨0, by simp, by simp [hk]⟩
    by_cases hz : ξ k = 0
    · exact ⟨0, by simp, by simp [hz]⟩
    obtain ⟨s, hs⟩ := c2_const (fun i => ξ k i i) fun i j ij => by
      obtain ⟨v, -, v2, v3, v4⟩ := c2_gen oo hv i j ij 1 1
      have r0 := r v v2 i j ij
      have r1 := r (Pi.single k 1) (by simp [hk]) i j ij
      have r2 := r (Pi.single k 1 + v) (by simp [hk, v2]) i j ij
      have r3 := r (Pi.single k 1 - v) (by simp [hk, v2]) i j ij
      simp only [v3, v4, mul_one, sub_eq_zero] at r0
      simp only [map_add, map_sub, Matrix.add_apply, Matrix.sub_apply, v3, v4, r0, Fintype.linearCombination_apply_single, one_smul] at r1 r2 r3
      linear_combination (r2 + r3) / 2 - r1
    exact ⟨s, by simp [hz], fun _ => hs⟩
  choose s s0 s1 using this
  refine c2_red m1 h 0 s fun ζ e k => c2_s2 m1 m2 ha ya oo hv ht k (by simp [e, xa, s0 _ xa]) t t1 fun k hk i j => ?_
  by_cases ij : i = j
  · simp [e, ij, t0, s1 k hk]
  · simpa [e, ij] using t2 i j ij (Pi.single k 1) (by simp [hk])
theorem c2_s0 (m1 : 1 ≤ m) (m2 : Even m) (ha : c2g m a) (ya : Y (.inl o) = diagonal a) (oo : o ≠ o') (hv : offDiagonalFormsIndependent o' Y) (ht : cocycleClause a (Y (.inl o'))) (h : c2H m l₀ Y ξ) :
    isCommutatorAddScalar Y ξ := by
  obtain ⟨s, hs⟩ := c2_const (fun i => ξ (.inl o) i i) fun i j ij => by
    obtain ⟨v, -, v2, v3, v4⟩ := c2_gen oo hv i j ij 1 1
    simpa [v3, v4, sub_eq_zero] using (c2_one m1 m2 ha ya h v v2 i j ij).1
  refine c2_red m1 h (c2z a (ξ (.inl o))) (fun _ => s) fun ζ e k => c2_s1 m1 m2 ha ya oo hv ht k ?_
  rw [e, ya, sub_eq_zero]
  refine (sub_commutator_diagonal_eq_diagonal ha (ξ (.inl o))).trans ?_
  simp [hs]
end
theorem c2_main : C2 := by
  intro C n _ _ _ _ g m Y m1 m2 ⟨o, o', P, a, V, W, oo, e1, e2, e3, h1, h2⟩ l₀ ξ _ h
  let c (x : Matrix n n C) : Matrix n n C := (P⁻¹).1 * x * P.1
  have c1 : ∀ x y, x * P.1 = P.1 * y → c x = y := fun x y e => by simp only [c]; rw [mul_assoc, e, Units.inv_mul_cancel_left]
  have c2 : ∀ (Y : Fin g ⊕ Fin g → Matrix n n C) x, matrixLinearCombination (c ∘ Y) x = c (matrixLinearCombination Y x) := fun Y x => by
    simp only [c, Fintype.linearCombination_apply, Function.comp, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have c3 : ∀ x : Fin g ⊕ Fin g → C, c2d (matrixLinearCombination (c ∘ Y) x) (matrixLinearCombination (c ∘ ξ) x) = c2d (P⁻¹).1 0 * (∑ k, x k • du Y ξ k) * c2d P.1 0 := fun x => by
    have : ∑ k, x k • du Y ξ k = c2d (matrixLinearCombination Y x) (matrixLinearCombination ξ x) := by
      change ∑ k, x k • c2d (Y k) (ξ k) = _
      ext i j <;> simp [Fintype.linearCombination_apply, Matrix.sum_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
    rw [this, c2, c2, dualPairMatrix_mul, dualPairMatrix_mul]
    simp only [c, mul_zero, zero_mul, add_zero, zero_add]
  obtain ⟨Z, s, e⟩ := c2_s0 (Y := c ∘ Y) (ξ := c ∘ ξ) (l₀ := l₀) m1 m2 (fun i j ij => ⟨(h1 i j ij).1, (h1 i j ij).2.2⟩) (c1 _ _ e1) oo
    (fun i j ij => by simpa only [Function.comp, c1 _ _ e2, c1 _ _ e3] using (h1 i j ij).2.1) (by simpa only [cocycleClause, Function.comp, c1 _ _ e2] using h2) fun x u xu l hl => by
      rw [c3, c3, c2_conj _ _ _ _ _ (by rw [dualPairMatrix_mul, Units.mul_inv, mul_zero, zero_mul, add_zero, dualPairMatrix_one_zero])]
      exact h x u xu l hl.le
  refine ⟨P.1 * Z * (P⁻¹).1, s, fun k => ?_⟩
  have := congrArg (fun x => P.1 * x * (P⁻¹).1) (e k)
  have k2 := (scalar_commute (s k) (fun _ => mul_comm _ _) (P⁻¹).1).eq
  simpa only [c, Function.comp, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k2, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using this
theorem co_of' (a : C1) (c : C3) : GoodPointsDenseInCone := co_of a c2_main c
end ProPGrothendieck.SurfaceGroupOuterActions.A
