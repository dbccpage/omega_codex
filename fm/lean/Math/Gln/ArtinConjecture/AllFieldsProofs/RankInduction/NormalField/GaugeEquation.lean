import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields.Gal Matrix
open scoped Classical

section
variable {K : Type} [Field K] {n : ℕ} (up : Bool)

def outSub : Submodule K (Mat n K) where
  carrier := {X | ∀ i k, ¬ Out up i k → X i k = 0}
  add_mem' := fun {a b} ha hb i k h => by simp [ha i k h, hb i k h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c X hX i k h => by simp [hX i k h]

def outProj : Mat n K →ₗ[K] Mat n K where
  toFun Y := Matrix.of fun i k => if Out up i k then Y i k else 0
  map_add' Y Z := by ext i k; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c Y := by ext i k; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem outProj_mem (Y : Mat n K) : outProj up Y ∈ outSub (K := K) up := fun i k h => by simp [outProj, h]

theorem outProj_apply {Y : Mat n K} {i k : Fin (n + 1)} (h : Out up i k) : outProj up Y i k = Y i k := by simp [outProj, h]

def gaugeMap (M : Mat n K) : outSub (K := K) (n := n) up →ₗ[K] outSub (K := K) (n := n) up where
  toFun X := ⟨outProj up (M * X.1 - X.1 * M), outProj_mem up _⟩
  map_add' X Y := Subtype.ext (by
    show outProj up _ = outProj up _ + outProj up _
    rw [← map_add]; congr 1; simp only [Submodule.coe_add, mul_add, add_mul]; abel)
  map_smul' c X := Subtype.ext (by
    show outProj up _ = c • outProj up _
    rw [← map_smul]; congr 1; simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub])

def gap (i k : Fin (n + 1)) : ℤ := if up then ((i : ℕ) : ℤ) - ((k : ℕ) : ℤ) else ((k : ℕ) : ℤ) - ((i : ℕ) : ℤ)

theorem gaugeMap_injective (M : Mat n K) (hM : ∀ i k, Out up i k → M i k = 0) (hd : ∀ i k, i ≠ k → M i i ≠ M k k) :
    Function.Injective (gaugeMap up M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  by_contra hne
  have ex : ∃ q : Fin (n + 1) × Fin (n + 1), X.1 q.1 q.2 ≠ 0 := by
    by_contra h; push Not at h; exact hne (Subtype.ext (Matrix.ext fun i k => h (i, k)))
  obtain ⟨⟨i, k⟩, hik, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) => X.1 q.1 q.2 ≠ 0)
    (fun q => gap up q.1 q.2) (by obtain ⟨q, hq⟩ := ex; exact ⟨q, by simp [hq]⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hik
  have hmax' : ∀ a b, X.1 a b ≠ 0 → gap up a b ≤ gap up i k := fun a b h => hmax (a, b) (by simp [h])
  have hout : Out up i k := by by_contra h; exact hik (X.2 i k h)
  have hne' : i ≠ k := by
    rintro rfl; cases up <;> simp [Out] at hout
  have e := congrArg (fun Y : outSub (K := K) (n := n) up => Y.1 i k) hX
  simp only [gaugeMap, LinearMap.coe_mk, AddHom.coe_mk, outProj_apply up hout, ZeroMemClass.coe_zero, Matrix.zero_apply] at e
  have s1 : (M * X.1) i k = M i i * X.1 i k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    by_cases h1 : M i j = 0
    · simp [h1]
    by_cases h2 : X.1 j k = 0
    · simp [h2]
    exfalso
    have o1 : ¬ Out up i j := fun h => h1 (hM i j h)
    have o2 : Out up j k := by by_contra h; exact h2 (X.2 j k h)
    have g := hmax' j k h2
    have hj' : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
    cases up <;> simp only [Out, gap, Bool.false_eq_true, if_false, if_true, Fin.lt_def] at o1 o2 g <;> omega
  have s2 : (X.1 * M) i k = X.1 i k * M k k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)
    by_cases h1 : X.1 i j = 0
    · simp [h1]
    by_cases h2 : M j k = 0
    · simp [h2]
    exfalso
    have o1 : Out up i j := by by_contra h; exact h1 (X.2 i j h)
    have o2 : ¬ Out up j k := fun h => h2 (hM j k h)
    have g := hmax' i j h1
    have hj' : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
    cases up <;> simp only [Out, gap, Bool.false_eq_true, if_false, if_true, Fin.lt_def] at o1 o2 g <;> omega
  rw [Matrix.sub_apply, s1, s2] at e
  have : (M i i - M k k) * X.1 i k = 0 := by linear_combination e
  exact hik ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hd i k hne')))

theorem exists_gauge_solve (M C : Mat n K) (hM : ∀ i k, Out up i k → M i k = 0) (hd : ∀ i k, i ≠ k → M i i ≠ M k k) :
    ∃ X : Mat n K, ∀ i k, Out up i k → C i k + (M * X - X * M) i k = 0 := by
  have surj := LinearMap.injective_iff_surjective.1 (gaugeMap_injective up M hM hd)
  obtain ⟨X, hX⟩ := surj ⟨outProj up (-C), outProj_mem up _⟩
  refine ⟨X.1, fun i k h => ?_⟩
  have e := congrArg (fun Y : outSub (K := K) (n := n) up => Y.1 i k) hX
  simp only [gaugeMap, LinearMap.coe_mk, AddHom.coe_mk, outProj_apply up h, Matrix.neg_apply] at e
  rw [e]; ring
end

theorem exists_gauge_int {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (up : Bool) (M C : Mat n R)
    (hM : ∀ i k, Out up i k → M i k = 0) (hd : ∀ i k, i ≠ k → M i i ≠ M k k) :
    ∃ s : R, s ≠ 0 ∧ ∃ X : Mat n R, ∀ i k, Out up i k → s * C i k + (M * X - X * M) i k = 0 := by
  let f := algebraMap R (FractionRing R)
  have inj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  obtain ⟨X', hX'⟩ := exists_gauge_solve up (M.map f) (C.map f) (fun i k h => by simp [hM i k h])
    (fun i k h e => hd i k h (inj (by simpa using e)))
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (Finset.univ.image fun q : Fin (n + 1) × Fin (n + 1) => X' q.1 q.2)
  have hb' : ∀ i k, ∃ x : R, f x = (b : R) • X' i k := fun i k =>
    hb _ (Finset.mem_image.2 ⟨(i, k), Finset.mem_univ _, rfl⟩)
  choose X hX using hb'
  refine ⟨b, nonZeroDivisors.ne_zero b.2, Matrix.of X, fun i k h => inj ?_⟩
  have e := hX' i k h
  have mX : (Matrix.of X).map f = (b : R) • X' := by ext i k; simp [hX]
  have m1 : f ((M * Matrix.of X) i k) = (M.map f * ((b : R) • X')) i k := by
    rw [← mX, ← Matrix.map_mul]; rfl
  have m2 : f ((Matrix.of X * M) i k) = (((b : R) • X') * M.map f) i k := by
    rw [← mX, ← Matrix.map_mul]; rfl
  rw [map_add, map_mul, Matrix.sub_apply, map_sub, m1, m2, map_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.smul_apply, Algebra.smul_def, Algebra.smul_def, ← mul_sub]
  have e' : C.map f i k + (M.map f * X' - X' * M.map f) i k = 0 := e
  rw [Matrix.sub_apply] at e'
  show f (b : R) * f (C i k) + f (b : R) * ((M.map f * X') i k - (X' * M.map f) i k) = 0
  rw [← mul_add]
  simp only [Matrix.map_apply] at e'
  rw [e', mul_zero]

end ArtinAllFieldsProofs.DualNumberNormalField
