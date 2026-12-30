import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.LinearCharacters.RootsOfUnity

namespace AbsoluteGrothendieck.LocalPointsOfSections.InducedRepresentations
open AbsoluteGrothendieck.VirtualCharacterLemmas
noncomputable section

variable {l : ℕ} [Fact l.Prime]

def heisenbergRepMatrix (u : ZMod l × ZMod l × ZMod l) : Matrix (ZMod l) (ZMod l) ℂ :=
  fun x y => if y = x + u.1 then ex l (u.2.2 + x * u.2.1) else 0

theorem sum_zmodExp_mul_eq_zero [NeZero l] {b : ZMod l} (hb : b ≠ 0) : ∑ x : ZMod l, ex l (x * b) = 0 := by
  have h : (ZMod.stdAddChar (N := l)).mulShift b ≠ 1 := by
    intro e
    have h1 := congrArg (fun ψ : AddChar (ZMod l) ℂ => ψ 1) e
    simp only [AddChar.mulShift_apply, mul_one, AddChar.one_apply] at h1
    exact hb (LinearCharacters.ex_inj (show ex l b = ex l 0 by rw [LinearCharacters.ex_zero]; exact h1))
  have h2 := AddChar.sum_eq_zero_of_ne_one h
  rw [← h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.mulShift_apply, mul_comm]
  rfl

theorem heisenbergRepMatrix_zero : heisenbergRepMatrix ((0 : ZMod l), (0 : ZMod l), (0 : ZMod l)) = 1 := by
  ext x y
  simp only [heisenbergRepMatrix, add_zero, mul_zero, Matrix.one_apply, LinearCharacters.ex_zero]
  rcases eq_or_ne x y with h | h
  · subst h; simp
  · simp [h, Ne.symm h]

theorem trace_heisenbergRepMatrix [NeZero l] (u : ZMod l × ZMod l × ZMod l) :
    (heisenbergRepMatrix u).trace = if u.1 = 0 ∧ u.2.1 = 0 then (l : ℂ) * ex l u.2.2 else 0 := by
  obtain ⟨a, b, t⟩ := u
  simp only [Matrix.trace, Matrix.diag, heisenbergRepMatrix]
  by_cases ha : a = 0
  · subst ha
    simp only [add_zero, if_true, LinearCharacters.ex_add, true_and]
    by_cases hb : b = 0
    · subst hb
      simp [LinearCharacters.ex_zero, Finset.sum_const, Finset.card_univ, ZMod.card]
    · rw [if_neg hb, ← Finset.mul_sum, sum_zmodExp_mul_eq_zero hb, mul_zero]
  · rw [if_neg (fun h => ha h.1)]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    intro h
    exact ha (by simpa using h)

variable {G : Type} [Group G] {a b T : G → ZMod l}

theorem additiveChar_map_one_eq_zero (ha : ∀ g h, a (g * h) = a g + a h) : a 1 = 0 := by
  have := ha 1 1
  rw [mul_one] at this
  simpa using this

theorem cupProductPrimitive_map_one (ha : ∀ g h, a (g * h) = a g + a h)
    (hT : ∀ g h, T (g * h) = T g + T h + a g * b h) : T 1 = 0 := by
  have := hT 1 1
  rw [mul_one, additiveChar_map_one_eq_zero ha, zero_mul, add_zero] at this
  simpa using this

theorem additiveChar_map_pow (ha : ∀ g h, a (g * h) = a g + a h) (g : G) (n : ℕ) : a (g ^ n) = n * a g := by
  induction n with
  | zero => simp [additiveChar_map_one_eq_zero ha]
  | succ n ih => rw [pow_succ, ha, ih]; push_cast; ring

theorem cupProductPrimitive_map_pow (ha : ∀ g h, a (g * h) = a g + a h)
    (hT : ∀ g h, T (g * h) = T g + T h + a g * b h) (g : G) (n : ℕ) :
    T (g ^ n) = n * T g + (∑ i ∈ Finset.range n, (i : ZMod l)) * (a g * b g) := by
  induction n with
  | zero => simp [cupProductPrimitive_map_one ha hT]
  | succ n ih =>
    rw [pow_succ, hT, ih, additiveChar_map_pow ha, Finset.sum_range_succ]; push_cast; ring

theorem zmod_two_ne_zero_of_ne_two (hl : l ≠ 2) : (2 : ZMod l) ≠ 0 := by
  intro h
  have h2 : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)
  exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) Nat.prime_two).1 h2)

theorem zmod_sum_range_eq_zero (hl : l ≠ 2) : ∑ i ∈ Finset.range l, (i : ZMod l) = 0 := by
  have h := congrArg (Nat.cast : ℕ → ZMod l) (Finset.sum_range_id_mul_two l)
  rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, Nat.cast_sum] at h
  exact (mul_eq_zero.1 h).resolve_right (by exact_mod_cast zmod_two_ne_zero_of_ne_two hl)

theorem T_pow_l (hl : l ≠ 2) (ha : ∀ g h, a (g * h) = a g + a h)
    (hT : ∀ g h, T (g * h) = T g + T h + a g * b h) (g : G) : T (g ^ l) = 0 := by
  rw [cupProductPrimitive_map_pow ha hT, zmod_sum_range_eq_zero hl, ZMod.natCast_self]; ring

theorem heisenbergRepMatrix_mul (ha : ∀ g h, a (g * h) = a g + a h) (hb : ∀ g h, b (g * h) = b g + b h)
    (hT : ∀ g h, T (g * h) = T g + T h + a g * b h) (g h : G) :
    heisenbergRepMatrix (a (g * h), b (g * h), T (g * h)) = heisenbergRepMatrix (a g, b g, T g) * heisenbergRepMatrix (a h, b h, T h) := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + a g)]
  · simp only [heisenbergRepMatrix, ha, hb, hT, ← add_assoc, eq_self_iff_true, if_true]
    split_ifs
    · rw [← LinearCharacters.ex_add]; congr 1; ring
    · simp
  · intro y _ hy
    simp only [heisenbergRepMatrix, if_neg hy, zero_mul]
  · simp

def cupProductHeisenbergRep (ha : ∀ g h, a (g * h) = a g + a h) (hb : ∀ g h, b (g * h) = b g + b h)
    (hT : ∀ g h, T (g * h) = T g + T h + a g * b h) [NeZero l] :
    G →* Matrix (ZMod l) (ZMod l) ℂ where
  toFun g := heisenbergRepMatrix (a g, b g, T g)
  map_one' := by rw [additiveChar_map_one_eq_zero ha, additiveChar_map_one_eq_zero hb, cupProductPrimitive_map_one ha hT]; exact heisenbergRepMatrix_zero
  map_mul' := heisenbergRepMatrix_mul ha hb hT

theorem isCh_trace_of_isLocallyConstant {H : Type} [Group H] [TopologicalSpace H] {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : H →* Matrix ι ι ℂ) (hσ : IsLocallyConstant σ) : IsOpenKernelCharacter fun g => (σ g).trace := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMonoidHom.comp σ,
    IsLocallyConstant.comp hσ (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.toMonoidHom, fun g => ?_⟩
  change (σ g).trace = (Matrix.reindex e e (σ g)).trace
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e.symm fun i => σ g i i).symm

end
end AbsoluteGrothendieck.LocalPointsOfSections.InducedRepresentations
