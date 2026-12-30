import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.UnfoldingTiling
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RationalBoxUnfolding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs

section mat
variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

def IsMiddleStrictUpper (N r : ℕ) (s : Matrix (Fin N) (Fin N) k) : Prop :=
  (∀ i j : Fin N, s i j ≠ 0 → r ≤ i.val ∧ i < j ∧ j.val < N - r) ∧ ∀ i j, (cmComplexConjugation k).σ (s i j) = s i j

def Tm (N r : ℕ) (s : Matrix (Fin N) (Fin N) k) : Prop :=
  ∀ i j : Fin N, s i j ≠ 0 → i < j ∧ r ≤ j.val ∧ i.val < N - r

theorem isMiddleStrictUpper_add {a b : Matrix (Fin N) (Fin N) k} (ha : IsMiddleStrictUpper N r a) (hb : IsMiddleStrictUpper N r b) : IsMiddleStrictUpper N r (a + b) := by
  refine ⟨fun i j h => ?_, fun i j => by simp [Matrix.add_apply, ha.2, hb.2]⟩
  by_cases h1 : a i j = 0
  · rw [Matrix.add_apply, h1, zero_add] at h; exact hb.1 i j h
  · exact ha.1 i j h1

theorem isMiddleStrictUpper_neg {a : Matrix (Fin N) (Fin N) k} (ha : IsMiddleStrictUpper N r a) : IsMiddleStrictUpper N r (-a) :=
  ⟨fun i j h => ha.1 i j (by simpa using h), fun i j => by simp [ha.2]⟩

theorem isMiddleStrictUpper_mul {a b : Matrix (Fin N) (Fin N) k} (ha : IsMiddleStrictUpper N r a) (hb : IsMiddleStrictUpper N r b) : IsMiddleStrictUpper N r (a * b) := by
  refine ⟨fun i j h => ?_, fun i j => by simp [mul_apply, map_sum, ha.2, hb.2]⟩
  rw [mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := ha.1 i l (left_ne_zero_of_mul hl)
  have h2 := hb.1 l j (right_ne_zero_of_mul hl)
  exact ⟨h1.1, lt_trans h1.2.1 h2.2.1, h2.2.2⟩

theorem middleNilpotent_pow_succ {a : Matrix (Fin N) (Fin N) k} (ha : IsMiddleStrictUpper N r a) (t : ℕ) : IsMiddleStrictUpper N r (a ^ (t + 1)) := by
  induction t with
  | zero => simpa using ha
  | succ t ih => rw [pow_succ]; exact isMiddleStrictUpper_mul ih ha

theorem isMiddleStrictUpper_sum {a : ℕ → Matrix (Fin N) (Fin N) k} (s : Finset ℕ) (h : ∀ t ∈ s, IsMiddleStrictUpper N r (a t)) :
    IsMiddleStrictUpper N r (∑ t ∈ s, a t) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i j h => by simp at h, fun i j => by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isMiddleStrictUpper_add (h x (Finset.mem_insert_self _ _)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem middleNilpotent_nilp {a : Matrix (Fin N) (Fin N) k} (ha : IsMiddleStrictUpper N r a) : a ^ N = 0 := by
  have aux : ∀ t : ℕ, ∀ i j : Fin N, (a ^ t) i j ≠ 0 → i.val + t ≤ j.val := by
    intro t
    induction t with
    | zero =>
      intro i j h
      rw [pow_zero] at h
      by_cases hij : i = j
      · subst hij; simp
      · exact absurd (one_apply_ne hij) h
    | succ t ih =>
      intro i j h
      rw [pow_succ, mul_apply] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := ih i l (left_ne_zero_of_mul hl)
      have h2 := (ha.1 l j (right_ne_zero_of_mul hl)).2.1
      rw [Fin.lt_def] at h2; omega
  refine Matrix.ext fun i j => ?_
  by_contra h
  have := aux N i j (by simpa using h)
  have := j.isLt
  omega

theorem st_one_add {s : Matrix (Fin N) (Fin N) k} (hs : IsMiddleStrictUpper N r s) : IsInUnipotentStabiliser (cmComplexConjugation k) N r (1 + s) := by
  have hz : ∀ i j : Fin N, ¬ (r ≤ i.val ∧ i < j ∧ j.val < N - r) → s i j = 0 := fun i j h => by
    by_contra h'; exact h (hs.1 i j h')
  have hlt : ∀ i j : Fin N, i ≠ j → (1 + s) i j = s i j := fun i j h => by
    rw [Matrix.add_apply, one_apply_ne h, zero_add]
  refine ⟨⟨⟨fun i => ?_, fun i j hji => ?_⟩, fun i j hij hj => ?_, fun i j hij hi => ?_⟩, fun i j hij hi => ?_,
    fun i j => ?_⟩
  · rw [Matrix.add_apply, one_apply_eq, hz i i (fun h => lt_irrefl _ h.2.1), add_zero]
  · rw [hlt i j (ne_of_gt hji), hz i j (fun h => lt_asymm hji h.2.1)]
  · rw [hlt i j hij, hz i j (fun h => by rw [Fin.lt_def] at h; omega)]
  · rw [hlt i j hij, hz i j (fun h => by rw [Fin.lt_def] at h; omega)]
  · rw [hlt i j hij, hz i j (fun h => by rw [Fin.lt_def] at h; omega)]
  · rw [Matrix.add_apply, map_add, hs.2]
    by_cases h : i = j
    · subst h; rw [one_apply_eq, map_one]
    · rw [one_apply_ne h, map_zero]

theorem of_st {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) : IsMiddleStrictUpper N r (w - 1) := by
  obtain ⟨⟨⟨hd, hl⟩, hc, hr⟩, hp, hσ⟩ := hw
  refine ⟨fun i j h => ?_, fun i j => ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [hd] at h
    · rw [Matrix.sub_apply, one_apply_ne hij, sub_zero] at h
      have h1 : ¬ j < i := fun h' => h (hl i j h')
      have h2 : ¬ j.val < r := fun h' => h (hc i j hij h')
      have h3 : ¬ N - r ≤ i.val := fun h' => h (hr i j hij h')
      have h4 : ¬ (i.val < r ∨ N - r ≤ j.val) := fun h' => h (hp i j hij h')
      have h5 : i < j := lt_of_le_of_ne (not_lt.mp h1) hij
      refine ⟨by omega, h5, by omega⟩
  · rw [Matrix.sub_apply, map_sub, hσ]
    by_cases h : i = j
    · subst h; rw [one_apply_eq, map_one]
    · rw [one_apply_ne h, map_zero]

theorem stabiliser_of_isMiddleStrictUpper {w : Matrix (Fin N) (Fin N) k} (hs : IsMiddleStrictUpper N r (w - 1)) : IsInUnipotentStabiliser (cmComplexConjugation k) N r w := by
  have := st_one_add hs; rwa [add_sub_cancel] at this

theorem st_mul {a b : Matrix (Fin N) (Fin N) k} (ha : IsInUnipotentStabiliser (cmComplexConjugation k) N r a) (hb : IsInUnipotentStabiliser (cmComplexConjugation k) N r b) :
    IsInUnipotentStabiliser (cmComplexConjugation k) N r (a * b) := by
  have hs := of_st ha
  have ht := of_st hb
  have : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by noncomm_ring
  exact stabiliser_of_isMiddleStrictUpper (by rw [this]; exact isMiddleStrictUpper_add (isMiddleStrictUpper_add hs ht) (isMiddleStrictUpper_mul hs ht))

theorem st_one : IsInUnipotentStabiliser (cmComplexConjugation k) N r (1 : Matrix (Fin N) (Fin N) k) :=
  stabiliser_of_isMiddleStrictUpper ⟨fun i j h => by simp at h, fun i j => by simp⟩

theorem st_inv {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) :
    ∃ v, IsInUnipotentStabiliser (cmComplexConjugation k) N r v ∧ v * w = 1 := by
  set m := -(w - 1) with hm
  have hsm : IsMiddleStrictUpper N r m := isMiddleStrictUpper_neg (of_st hw)
  refine ⟨1 + ∑ t ∈ Finset.range N, m ^ (t + 1), st_one_add (isMiddleStrictUpper_sum _ fun t _ => middleNilpotent_pow_succ hsm t), ?_⟩
  have hw' : w = 1 - m := by rw [hm]; abel
  have hv : 1 + ∑ t ∈ Finset.range N, m ^ (t + 1) = ∑ t ∈ Finset.range (N + 1), m ^ t := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  rw [hv, hw', geom_sum_mul_neg, pow_succ, middleNilpotent_nilp hsm, zero_mul, sub_zero]

theorem blockCondition_mul₂ {a b : Matrix (Fin N) (Fin N) k} (ha : Tm N r a) (hb : Tm N r b) : Tm N r (a * b) := by
  intro i j h
  rw [mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := ha i l (left_ne_zero_of_mul hl)
  have h2 := hb l j (right_ne_zero_of_mul hl)
  exact ⟨lt_trans h1.1 h2.1, h2.2.1, h1.2.2⟩

theorem blockCondition_add {a b : Matrix (Fin N) (Fin N) k} (ha : Tm N r a) (hb : Tm N r b) : Tm N r (a + b) := by
  intro i j h
  by_cases h1 : a i j = 0
  · rw [Matrix.add_apply, h1, zero_add] at h; exact hb i j h
  · exact ha i j h1

theorem Tm_of_Sm {a : Matrix (Fin N) (Fin N) k} (ha : IsMiddleStrictUpper N r a) : Tm N r a := fun i j h => by
  obtain ⟨h1, h2, h3⟩ := ha.1 i j h
  rw [Fin.lt_def] at h2
  exact ⟨Fin.lt_def.mpr h2, by omega, by omega⟩

theorem Tm_sub_one_of_Yb {y : Matrix (Fin N) (Fin N) k} (hy : IsUnipotentSliceElement N r y) : Tm N r (y - 1) := by
  obtain ⟨⟨hd, hl⟩, hc, hr⟩ := hy
  intro i j h
  by_cases hij : i = j
  · subst hij; simp [hd] at h
  · rw [Matrix.sub_apply, one_apply_ne hij, sub_zero] at h
    have h1 : ¬ j < i := fun h' => h (hl i j h')
    have h2 : ¬ j.val < r := fun h' => h (hc i j hij h')
    have h3 : ¬ N - r ≤ i.val := fun h' => h (hr i j hij h')
    exact ⟨lt_of_le_of_ne (not_lt.mp h1) hij, by omega, by omega⟩

theorem blockUnipotent_one_add {t : Matrix (Fin N) (Fin N) k} (ht : Tm N r t) : IsUnipotentSliceElement N r (1 + t) := by
  have hz : ∀ i j : Fin N, ¬ (i < j ∧ r ≤ j.val ∧ i.val < N - r) → t i j = 0 := fun i j h => by
    by_contra h'; exact h (ht i j h')
  have hlt : ∀ i j : Fin N, i ≠ j → (1 + t) i j = t i j := fun i j h => by
    rw [Matrix.add_apply, one_apply_ne h, zero_add]
  refine ⟨⟨fun i => ?_, fun i j hji => ?_⟩, fun i j hij hj => ?_, fun i j hij hi => ?_⟩
  · rw [Matrix.add_apply, one_apply_eq, hz i i (fun h => lt_irrefl _ h.1), add_zero]
  · rw [hlt i j (ne_of_gt hji), hz i j (fun h => lt_asymm hji h.1)]
  · rw [hlt i j hij, hz i j (fun h => by omega)]
  · rw [hlt i j hij, hz i j (fun h => by omega)]

theorem blockShape_stabiliser_mul {w y : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) (hy : IsUnipotentSliceElement N r y) : IsUnipotentSliceElement N r (w * y) := by
  have hs := Tm_of_Sm (of_st hw)
  have ht := Tm_sub_one_of_Yb hy
  have e : w * y = 1 + ((w - 1) + (y - 1) + (w - 1) * (y - 1)) := by noncomm_ring
  rw [e]; exact blockUnipotent_one_add (blockCondition_add (blockCondition_add hs ht) (blockCondition_mul₂ hs ht))

theorem orbit {y y' : {y : Matrix (Fin N) (Fin N) k // IsUnipotentSliceElement N r y}}
    (h : Relation.EqvGen (fun y y' : {y : Matrix (Fin N) (Fin N) k // IsUnipotentSliceElement N r y} => ∃ w, IsInUnipotentStabiliser (cmComplexConjugation k) N r w ∧ y'.1 = w * y.1) y y') :
    ∃ w, IsInUnipotentStabiliser (cmComplexConjugation k) N r w ∧ y'.1 = w * y.1 := by
  induction h with
  | rel a b hab => exact hab
  | refl a => exact ⟨1, st_one, (one_mul _).symm⟩
  | symm a b _ ih =>
    obtain ⟨w, hw, e⟩ := ih
    obtain ⟨v, hv, hvw⟩ := st_inv hw
    exact ⟨v, hv, by rw [e, ← mul_assoc, hvw, one_mul]⟩
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨w1, h1, e1⟩ := ih1
    obtain ⟨w2, h2, e2⟩ := ih2
    exact ⟨w2 * w1, st_mul h2 h1, by rw [e2, e1, mul_assoc]⟩

theorem unitri_isUnit {M : Matrix (Fin N) (Fin N) k} (h : IsUpperUnitriangular₆ M) : IsUnit (M.map (algebraMap k (RamanujanSelberg.Ad k))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]
  · simp [h.1]
  · intro i j hij; simp [h.2 i j hij]

theorem coe_rationalUnitriangular {M : Matrix (Fin N) (Fin N) k} (h : IsUpperUnitriangular₆ M) :
    ((gQ M : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = M.map (algebraMap k (RamanujanSelberg.Ad k)) := by
  unfold gQ GlobalChoices.un; rw [dif_pos (unitri_isUnit h)]; exact IsUnit.unit_spec _

theorem rationalUnitriangular_mul {a b : Matrix (Fin N) (Fin N) k} (ha : IsUpperUnitriangular₆ a) (hb : IsUpperUnitriangular₆ b) :
    (gQ (a * b) : RamanujanSelberg.G k N) = gQ a * gQ b := by
  have hab : IsUnit ((a * b).map (algebraMap k (RamanujanSelberg.Ad k))) := by
    rw [Matrix.map_mul]; exact (unitri_isUnit ha).mul (unitri_isUnit hb)
  apply Units.ext
  rw [Units.val_mul, coe_rationalUnitriangular ha, coe_rationalUnitriangular hb, ← Matrix.map_mul]
  unfold gQ GlobalChoices.un; rw [dif_pos hab]; exact IsUnit.unit_spec _

theorem adelicStabiliser_rationalUnitriangular (g : GlobalChoices k) {w : Matrix (Fin N) (Fin N) k} (hw : IsInUnipotentStabiliser (cmComplexConjugation k) N r w) : StA g N r (gQ w) := by
  unfold StA; rw [coe_rationalUnitriangular hw.1.1]
  have hs := of_st hw
  refine ⟨fun i j hij hnot => ?_, fun i => ?_, fun i j hji => ?_, fun i j => ?_⟩
  · have : w i j = 0 := by
      by_contra h
      have h' : (w - 1) i j ≠ 0 := by rwa [Matrix.sub_apply, one_apply_ne hij, sub_zero]
      obtain ⟨a, b, c⟩ := hs.1 i j h'
      rw [Fin.lt_def] at b
      exact hnot ⟨a, by omega, by omega, c⟩
    simp [this]
  · simp [hw.1.1.1 i]
  · simp [hw.1.1.2 i j hji]
  · rw [Matrix.map_apply, g.hc.2]; congr 1; exact hw.2.2 i j

end mat
end ArtinGaloisProofs.RationalBoxUnfolding
