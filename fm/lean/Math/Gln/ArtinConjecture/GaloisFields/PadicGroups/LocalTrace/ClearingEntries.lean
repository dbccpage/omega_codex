import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.CongruenceSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ}

structure IsTransitiveUpperPositions (Q : Fin n → Fin n → Prop) : Prop where
  lt : ∀ a b, Q a b → a < b
  tr : ∀ a c b, Q a c → Q c b → Q a b

def HasShiftedLevelShape (Q : Fin n → Fin n → Prop) (M : ℕ) (e : Fin n → ℤ) (X : Matrix (Fin n) (Fin n) x.K) : Prop :=
  (∀ a, X a a = 1) ∧ (∀ a b, a ≠ b → ¬ Q a b → X a b = 0) ∧
    ∀ a b, Q a b → Valued.v (X a b) ≤ ee (M + e a - e b)

theorem hasShiftedLevelShape_mul {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} {e : Fin n → ℤ}
    {X Y : Matrix (Fin n) (Fin n) x.K} (hX : HasShiftedLevelShape Q M e X) (hY : HasShiftedLevelShape Q M e Y) : HasShiftedLevelShape Q M e (X * Y) := by
  refine ⟨fun a => ?_, fun a b hab hn => ?_, fun a b h => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single a, hX.1, hY.1, one_mul]
    · intro c _ hc
      by_cases h : Q a c
      · rw [hY.2.1 c a hc fun h' => lt_asymm (hQ.lt _ _ h) (hQ.lt _ _ h'), mul_zero]
      · rw [hX.2.1 a c hc.symm h, zero_mul]
    · simp
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : a = c
    · subst h1; rw [hY.2.1 a b hab hn, mul_zero]
    by_cases h : Q a c
    · by_cases h2 : c = b
      · subst h2; exact absurd h hn
      · rw [hY.2.1 c b h2 fun h' => hn (hQ.tr _ _ _ h h'), mul_zero]
    · rw [hX.2.1 a c h1 h, zero_mul]
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun c _ => ?_
    by_cases h1 : a = c
    · subst h1; rw [hX.1, one_mul]; exact hY.2.2 a b h
    by_cases h2 : c = b
    · subst h2; rw [hY.1, mul_one]; exact hX.2.2 a c h
    by_cases h3 : Q a c
    · by_cases h4 : Q c b
      · rw [map_mul]
        refine (mul_le_mul' (hX.2.2 a c h3) (hY.2.2 c b h4)).trans ?_
        rw [valuationPower_mul, valuationPower_le_iff]; omega
      · rw [hY.2.1 c b h2 h4]; simp
    · rw [hX.2.1 a c h1 h3]; simp

theorem hasShiftedLevelShape_one {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} {e : Fin n → ℤ} :
    HasShiftedLevelShape Q M e (1 : Matrix (Fin n) (Fin n) x.K) :=
  ⟨fun a => Matrix.one_apply_eq a, fun _ _ h _ => Matrix.one_apply_ne h,
    fun a b h => by rw [Matrix.one_apply_ne (ne_of_lt (hQ.lt a b h))]; simp⟩

theorem hasShiftedLevelShape_inv {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} {e : Fin n → ℤ}
    {g : GL (Fin n) x.K} (hg : HasShiftedLevelShape Q M e g.val) : HasShiftedLevelShape Q M e (g⁻¹).val := by
  set h := (g⁻¹).val with hh
  have key : ∀ b a, h a b = (1 : Matrix (Fin n) (Fin n) x.K) a b -
      ∑ c ∈ Finset.univ.filter (fun c => Q c b), h a c * g.val c b := by
    intro b a
    have h1 : (h * g.val) a b = (1 : Matrix (Fin n) (Fin n) x.K) a b := by rw [hh, Units.inv_mul]
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not _ (fun c => Q c b),
      Finset.sum_eq_single (s := Finset.univ.filter (fun c => ¬ Q c b)) b (fun c hc hcb => by
        rw [hg.2.1 c b hcb (Finset.mem_filter.1 hc).2, mul_zero])
        (fun hb => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hq => lt_irrefl _ (hQ.lt b b hq)⟩) hb),
      hg.1, mul_one] at h1
    rw [← h1]; abel
  have main : ∀ k : ℕ, ∀ b : Fin n, b.val = k → ∀ a, (a = b → h a b = 1) ∧
      (a ≠ b → ¬ Q a b → h a b = 0) ∧ (Q a b → Valued.v (h a b) ≤ ee (M + e a - e b)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro b hb a
      have IH : ∀ c, Q c b → (a = c → h a c = 1) ∧
          (a ≠ c → ¬ Q a c → h a c = 0) ∧ (Q a c → Valued.v (h a c) ≤ ee (M + e a - e c)) :=
        fun c hc => ih c.val (hb ▸ hQ.lt c b hc) c rfl a
      refine ⟨fun hab => ?_, fun hab hn => ?_, fun hq => ?_⟩
      · subst hab
        rw [key, Matrix.one_apply_eq, Finset.sum_eq_zero, sub_zero]
        intro c hc
        have hc' := (Finset.mem_filter.1 hc).2
        rw [(IH c hc').2.1 (ne_of_gt (hQ.lt _ _ hc')) fun h' => lt_asymm (hQ.lt _ _ hc') (hQ.lt _ _ h'),
          zero_mul]
      · rw [key, Matrix.one_apply_ne hab, Finset.sum_eq_zero, sub_zero]
        intro c hc
        have hc' := (Finset.mem_filter.1 hc).2
        rw [(IH c hc').2.1 (fun h' => hn (h' ▸ hc')) fun h' => hn (hQ.tr _ _ _ h' hc'), zero_mul]
      · rw [key, Matrix.one_apply_ne (ne_of_lt (hQ.lt _ _ hq)), zero_sub, Valuation.map_neg]
        refine Valuation.map_sum_le _ fun c hc => ?_
        have hc' := (Finset.mem_filter.1 hc).2
        rw [map_mul]
        by_cases h1 : a = c
        · subst h1; rw [(IH a hc').1 rfl, map_one, one_mul]; exact hg.2.2 a b hc'
        by_cases h3 : Q a c
        · refine (mul_le_mul' ((IH c hc').2.2 h3) (hg.2.2 c b hc')).trans ?_
          rw [valuationPower_mul, valuationPower_le_iff]; omega
        · rw [(IH c hc').2.1 h1 h3]; simp
  exact ⟨fun a => (main _ a rfl a).1 rfl, fun a b => (main _ b rfl a).2.1, fun a b => (main _ b rfl a).2.2⟩

def ShiftedLevelSubgroup (Q : Fin n → Fin n → Prop) (hQ : IsTransitiveUpperPositions Q) (M : ℕ) (e : Fin n → ℤ) : Subgroup (GL (Fin n) x.K) where
  carrier := {g | HasShiftedLevelShape Q M e g.val}
  one_mem' := hasShiftedLevelShape_one hQ
  mul_mem' := fun hg hh => hasShiftedLevelShape_mul hQ hg hh
  inv_mem' := fun hg => hasShiftedLevelShape_inv hQ hg

theorem le_sub_one_of_hasShiftedLevelShape {Q : Fin n → Fin n → Prop} {M : ℕ} {X : Matrix (Fin n) (Fin n) x.K} (h : HasShiftedLevelShape Q M 0 X) :
    EntriesValuationLe₄ (M : ℤ) (X - 1) := fun a b => by
  rw [Matrix.sub_apply]
  by_cases hab : a = b
  · subst hab; rw [h.1, Matrix.one_apply_eq, sub_self]; simp
  rw [Matrix.one_apply_ne hab, sub_zero]
  by_cases hq : Q a b
  · simpa using h.2.2 a b hq
  · rw [h.2.1 a b hab hq]; simp

theorem shapeSubgroup_le_principalCongruenceSubgroup {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) (M : ℕ) :
    ShiftedLevelSubgroup (x := x) Q hQ M 0 ≤ PrincipalCongruenceSubgroup₈ M := fun g hg => by
  have h1 := le_sub_one_of_hasShiftedLevelShape hg
  have h2 := le_sub_one_of_hasShiftedLevelShape (hasShiftedLevelShape_inv hQ hg)
  refine ⟨?_, ?_, h1⟩
  · simpa using (h1.mono (Int.natCast_nonneg M)).add EntriesValuationLe₄.one
  · simpa using (h2.mono (Int.natCast_nonneg M)).add EntriesValuationLe₄.one

theorem HasShiftedLevelShape.mono {Q R : Fin n → Fin n → Prop} {M : ℕ} {e : Fin n → ℤ} {X : Matrix (Fin n) (Fin n) x.K}
    (h : HasShiftedLevelShape Q M e X) (hR' : IsTransitiveUpperPositions R) (hR : ∀ a b, Q a b → R a b) : HasShiftedLevelShape R M e X := by
  refine ⟨h.1, fun a b hab hn => h.2.1 a b hab fun hq => hn (hR a b hq), fun a b hr => ?_⟩
  have hab : a ≠ b := ne_of_lt (hR'.lt a b hr)
  by_cases hq : Q a b
  · exact h.2.2 a b hq
  · rw [h.2.1 a b hab hq]; simp

theorem exists_Q {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) (X : Matrix (Fin n) (Fin n) x.K) :
    ∃ a : GL (Fin n) x.K, (∀ p, a.val p p = 1) ∧ (∀ p q, p ≠ q → ¬ Q p q → a.val p q = 0) ∧
      ∀ p q, Q p q → a.val p q = X p q := by
  let A : Matrix (Fin n) (Fin n) x.K := fun p q => if p = q then 1 else if Q p q then X p q else 0
  have hd : A.det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun p q (h : q < p) => by
      simp only [A]; rw [if_neg (ne_of_gt h), if_neg fun hq => lt_asymm h (hQ.lt _ _ hq)])]
    simp [A]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hd]; exact one_ne_zero), fun p => ?_,
    fun p q h hn => ?_, fun p q h => ?_⟩
  · show A p p = 1; simp [A]
  · show A p q = 0; simp only [A]; rw [if_neg h, if_neg hn]
  · show A p q = X p q; simp only [A]; rw [if_neg (ne_of_lt (hQ.lt _ _ h)), if_pos h]

theorem clear {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} (hM : 1 ≤ M) {g : GL (Fin n) x.K}
    (hg : g ∈ PrincipalCongruenceSubgroup₈ M) (j : ℕ) : ∃ a ∈ ShiftedLevelSubgroup Q hQ M 0, a⁻¹ * g ∈ PrincipalCongruenceSubgroup₈ M ∧
      ∀ p q, Q p q → Valued.v ((a⁻¹ * g).val p q) ≤ ee (M + j) := by
  induction j with
  | zero =>
    refine ⟨1, one_mem _, by simpa using hg, fun p q h => ?_⟩
    have := hg.2.2 p q
    rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt (hQ.lt _ _ h)), sub_zero] at this
    simpa using this
  | succ j ih =>
    obtain ⟨a, ha, hc, hb⟩ := ih
    set c := a⁻¹ * g with hc0
    obtain ⟨b, b1, b2, b3⟩ := exists_Q hQ c.val
    have hbj : b ∈ ShiftedLevelSubgroup Q hQ (M + j) 0 := ⟨b1, b2, fun p q h => by rw [b3 p q h]; simpa using hb p q h⟩
    have hbM : b ∈ ShiftedLevelSubgroup Q hQ M 0 := ⟨b1, b2, fun p q h => by
      rw [b3 p q h]; exact (hb p q h).trans (valuationPower_le_iff.2 (by simp))⟩
    refine ⟨a * b, mul_mem ha hbM, ?_, fun p q h => ?_⟩
    · rw [_root_.mul_inv_rev, mul_assoc, ← hc0]; exact mul_mem (inv_mem (shapeSubgroup_le_principalCongruenceSubgroup hQ M hbM)) hc
    rw [_root_.mul_inv_rev, mul_assoc, ← hc0]
    have hR : EntriesValuationLe₄ (M : ℤ) (c.val - b.val) := by
      have := hc.2.2.sub (le_sub_one_of_hasShiftedLevelShape (show HasShiftedLevelShape Q M 0 b.val from hbM))
      simpa using this
    have hB : EntriesValuationLe₄ ((M + j : ℕ) : ℤ) ((b⁻¹).val - 1) :=
      le_sub_one_of_hasShiftedLevelShape (show HasShiftedLevelShape Q (M + j) 0 (b⁻¹).val from inv_mem hbj)
    have e : (b⁻¹ * c).val = 1 + (c.val - b.val) + ((b⁻¹).val - 1) * (c.val - b.val) := by
      rw [Units.val_mul, sub_mul, one_mul, mul_sub, Units.inv_mul]; abel
    rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, b3 p q h, sub_self,
      Matrix.one_apply_ne (ne_of_lt (hQ.lt _ _ h)), add_zero, zero_add]
    refine (hB.mul hR p q).trans ?_
    rw [valuationPower_le_iff]; push_cast; omega

end ArtinGaloisProofs.loctrin
