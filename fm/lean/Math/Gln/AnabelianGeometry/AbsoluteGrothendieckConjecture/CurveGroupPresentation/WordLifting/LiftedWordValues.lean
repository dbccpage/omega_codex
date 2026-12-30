import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.WordLifting.CosetGraphLifts

namespace AbsoluteGrothendieck.CurveGroupType.WordLifting
noncomputable section
variable {G : Type} [Group G] {ι : Type} {N : ℕ}
variable {e : ι → G} {pt : G → Fin N} {U : Subgroup G} {σ : Fin N → G} {s : Fin N × ι → U}

theorem pt_transversal_mul (hT : IsCosetTransversal U σ pt) (f g : G) : pt (σ (pt f) * g) = pt (f * g) := (cosetIndex_mul_right_eq_iff hT _ _ _).2 (hT.2 _)

theorem g_h (hT : IsCosetTransversal U σ pt) (hS : IsSchreierSystem σ pt e s) (f : G) (p : ι × Bool) :
    ((signedLetterValue s (liftSignedLetter e pt f p) : U) : G) = σ (pt f) * signedLetterValue e p * (σ (pt (f * signedLetterValue e p)))⁻¹ := by
  obtain ⟨i, _ | _⟩ := p
  · simp only [signedLetterValue, liftSignedLetter, cond_false, Subgroup.coe_inv]
    rw [hS, pt_transversal_mul hT, inv_mul_cancel_right]
    group
  · simp only [signedLetterValue, liftSignedLetter, cond_true]
    rw [hS, pt_transversal_mul hT]

theorem wordValue_liftWord (hT : IsCosetTransversal U σ pt) (hS : IsSchreierSystem σ pt e s) (f : G) (l : List (ι × Bool)) :
    ((ev s (liftWord e pt f l) : U) : G) = σ (pt f) * ev e l * (σ (pt (f * ev e l)))⁻¹ := by
  induction l generalizing f with
  | nil => simp [liftWord, wordValue_nil₂]
  | cons p l ih =>
    rw [liftWord, wordValue_cons₂, wordValue_cons₂, Subgroup.coe_mul, g_h hT hS, ih, mul_assoc f]
    group

def liftWordPow (e : ι → G) (pt : G → Fin N) (f x : G) (l : List (ι × Bool)) (k : ℕ) : List ((Fin N × ι) × Bool) :=
  (List.range k).flatMap fun j : ℕ => liftWord e pt (f * x ^ j) l

theorem mem_liftWordPow_iff {f x : G} {l : List (ι × Bool)} {k : ℕ} {a : (Fin N × ι) × Bool} :
    a ∈ liftWordPow e pt f x l k ↔ ∃ j < k, a ∈ liftWord e pt (f * x ^ j) l := by
  simp [liftWordPow]

theorem wordValue_liftWordPow (hT : IsCosetTransversal U σ pt) (hS : IsSchreierSystem σ pt e s) (f : G) {x : G} {l : List (ι × Bool)} (hx : ev e l = x) (k : ℕ) :
    ((ev s (liftWordPow e pt f x l k) : U) : G) = σ (pt f) * x ^ k * (σ (pt (f * x ^ k)))⁻¹ := by
  induction k with
  | zero => simp [liftWordPow, wordValue_nil₂]
  | succ k ih =>
    rw [liftWordPow] at ih ⊢
    rw [List.range_succ, List.flatMap_append, wordValue_append₂, Subgroup.coe_mul, ih, List.flatMap_singleton,
      wordValue_liftWord hT hS, hx, pow_succ, mul_assoc f]
    group

theorem p_nodup (hT : IsCosetTransversal U σ pt) (f x : G) {l : List (ι × Bool)} (hl : l.Nodup) (k : ℕ)
    (hk : ∀ j : ℕ, 0 < j → j < k → (f * x * f⁻¹) ^ j ∉ U) : (liftWordPow e pt f x l k).Nodup := by
  rw [liftWordPow, List.nodup_flatMap]
  refine ⟨fun j _ => nodup_liftWord _ hl, ?_⟩
  refine (List.pairwise_lt_range (n := k)).imp_of_mem fun {i j : ℕ} _ hj hij a hi' hj' => ?_
  have h := (hT.1 _ _).1 (cosetIndex_eq_of_mem_liftWord hT hl hj' hi')
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  refine hk d (by omega) (by have := List.mem_range.1 hj; omega) ?_
  rw [conj_pow]
  convert h using 1
  group

end
end AbsoluteGrothendieck.CurveGroupType.WordLifting
