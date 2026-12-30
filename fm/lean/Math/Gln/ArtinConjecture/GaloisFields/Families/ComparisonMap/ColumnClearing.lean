import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ExplicitComparisonMap
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.ColumnClearing
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

lemma mem_levelSubgroup₄ {n cc : ℕ} {g : FiniteAdelicGL₁₁ D} : g ∈ LevelSubgroup D n cc ↔ g ∈ LevelSubgroupConditions D n cc :=
  Set.ext_iff.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1 g

variable {c : Coef B} {n cc : ℕ} {w : RamanujanSelberg.Pl D.K}

lemma not_S0 (hP : D.LiesAbovePlaceSet₂ D.P w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
  rintro ⟨v, ⟨-, hv⟩, h⟩
  obtain ⟨v', hv', h'⟩ := hP
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D h' h] at hv'
  exact hv hv'

lemma not_Rn (hP : D.LiesAbovePlaceSet₂ D.P w) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := by
  rintro ⟨v, hv, h⟩
  obtain ⟨v', hv', h'⟩ := hP
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D h' h] at hv'
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split at hv
  · exact hv.elim
  · obtain ⟨i, rfl⟩ := hv
    exact D.qS i n (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv')

lemma inLocalLevelSubgroup_iff (hP : D.LiesAbovePlaceSet₂ D.P w) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    InLocalLevelSubgroup D n cc w g ↔ g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc :=
  ⟨fun h => h.2.1 hP, fun h => ⟨fun h' => (not_S0 hP h').elim, fun _ => h, fun h' => (not_Rn hP h').elim,
    fun h' => (h' (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun _ hv => Or.inl (Or.inr hv)) hP)).elim⟩⟩

lemma mem_levelSubgroup_loc (hP : D.LiesAbovePlaceSet₂ D.P w) {s s' : FiniteAdelicGL₁₁ D} (hs : s ∈ LevelSubgroup D n cc)
    (hoff : ∀ w', w' ≠ w → atW D w' s' = atW D w' s) (hw : atW D w s' ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    s' ∈ LevelSubgroup D n cc := by
  rw [mem_levelSubgroup₄] at hs ⊢
  intro w'
  by_cases h : w' = w
  · subst h; exact (inLocalLevelSubgroup_iff hP _).2 hw
  · rw [hoff w' h]; exact hs w'

lemma loc_mem {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hU : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw) {x : FiniteAdelicGL₁₁ D} (hoff : ∀ w', w' ≠ w → atW D w' x = 1)
    (hw : atW D w x ∈ Uw w) : x ∈ U' := by
  refine (hU.1 x).2 fun w' => ⟨atW D w' x, ?_, rfl⟩
  by_cases h : w' = w
  · subst h; exact hw
  · rw [hoff w' h]; exact (Uw w').one_mem

lemma localComponent_mem_localFactor {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hU : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw) {x : FiniteAdelicGL₁₁ D} (hx : x ∈ U') (w' : RamanujanSelberg.Pl D.K) : atW D w' x ∈ Uw w' := by
  obtain ⟨h, hh, e⟩ := (hU.1 x).1 hx w'
  have : h = atW D w' x := Units.ext e
  rwa [← this]

lemma lowerBlockDet_unitriangular {K : Type} [Field K] (k : ℕ) (g : GL (Fin D.N) K) (hd : ∀ i, g.val i i = 1)
    (ht : (∀ i j, j < i → g.val i j = 0) ∨ (∀ i j, i < j → g.val i j = 0)) : lowerBlockDet D k g = 1 := by
  unfold lowerBlockDet
  rcases ht with ht | ht
  · rw [Matrix.det_of_isUpperTriangular (fun i j h => ht i.1 j.1 h)]
    simp [hd]
  · rw [Matrix.det_of_isLowerTriangular _ (fun i j h => ht i.1 j.1 h)]
    simp [hd]

variable {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}

lemma invNebentypusAtPoint_congr (x y : FiniteAdelicGL₁₁ D)
    (h : ∀ (w' : RamanujanSelberg.Pl D.K) (k : ℕ), lowerBlockDet D k (atW D w' x) = lowerBlockDet D k (atW D w' y)) :
    invNebentypusAtPoint f x = invNebentypusAtPoint f y := by
  unfold invNebentypusAtPoint normDetCharacter logLowerBlockDet
  simp only [h]

lemma invNebentypusAtPoint_one_of_localLevel (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w) (w : RamanujanSelberg.Pl D.K) :
    invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 := by
  have h : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ UpLoc f cc w := by
    rw [← hUw]; exact (Uw w).one_mem
  exact h.2 1 ⟨by simp, fun w' _ => map_one _⟩

lemma invNebentypusAtPoint_eq_one_of_single_place (hU : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw)
    (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    {x : FiniteAdelicGL₁₁ D} (hx : x ∈ U') (hoff : ∀ w', w' ≠ w → atW D w' x = 1) : invNebentypusAtPoint f x = 1 := by
  have h : atW D w x ∈ UpLoc f cc w := by
    rw [← hUw]; exact localComponent_mem_localFactor hU hx w
  exact h.2 x ⟨rfl, hoff⟩

lemma elem (hP : D.LiesAbovePlaceSet₂ D.P w) (hU : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw)
    (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (hsq : M * M = 0)
    (tri : (∀ i j, j ≤ i → M i j = 0) ∨ (∀ i j, i ≤ j → M i j = 0)) (hv : ∀ i j, Valued.v (M i j) ≤ 1)
    (hb : ∀ i j, ArtinGaloisProofs.LevelSubgroupCompactOpen.blk D w (D.N - 1) i j → Valued.v (M i j) ≤ WithZero.exp (-(cc : ℤ))) :
    ∃ x ∈ U', (∀ w', w' ≠ w → atW D w' x = 1) ∧ (atW D w x).val = 1 + M := by
  let e : GL (Fin D.N) (w.adicCompletion D.K) := ⟨1 + M, 1 - M, by
    rw [add_mul, mul_sub, mul_sub, hsq]; simp, by
    rw [sub_mul, mul_add, mul_add, hsq]; simp⟩
  obtain ⟨x, hx⟩ := ArtinGalois.Fam.locEx_holds B D w e
  have hd : ∀ i, M i i = 0 := fun i => by
    rcases tri with h | h <;> exact h i i le_rfl
  have he : atW D w x = e := Units.ext hx.1
  refine ⟨x, loc_mem hU hx.2 ?_, hx.2, hx.1⟩
  rw [← SetLike.mem_coe, hUw, he]
  have hint : ∀ i j, Valued.v ((1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j) ≤ 1 := by
    intro i j; rw [Matrix.one_apply]; split <;> simp
  refine ⟨(inLocalLevelSubgroup_iff hP e).2 ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j h => ?_⟩, fun y hy => ?_⟩
  · exact (Valued.v.map_add _ _).trans (max_le (hint i j) (hv i j))
  · exact (Valued.v.map_sub _ _).trans (max_le (hint i j) (hv i j))
  · have hne : i ≠ j := by rintro rfl; split_ifs at h <;> omega
    show Valued.v ((1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j + M i j) ≤ _
    rw [Matrix.one_apply_ne hne, zero_add]
    exact hb i j h
  · refine (invNebentypusAtPoint_congr y 1 fun w' k => ?_).trans (invNebentypusAtPoint_one_of_localLevel hUw w)
    rw [map_one, lowerBlockDet_unitriangular k (1 : GL (Fin D.N) (w'.adicCompletion D.K)) (fun i => by simp)
      (Or.inl fun i j h => by simp [Matrix.one_apply_ne h.ne'])]
    by_cases h : w' = w
    · subst h
      apply lowerBlockDet_unitriangular
      · intro i; rw [hy.1]; show ((1 : Matrix (Fin D.N) (Fin D.N) (w'.adicCompletion D.K)) + M) i i = 1; simp [hd i]
      · rw [hy.1]
        rcases tri with t | t
        · exact Or.inl fun i j h => by show ((1 : Matrix (Fin D.N) (Fin D.N) (w'.adicCompletion D.K)) + M) i j = 0; simp [Matrix.one_apply_ne h.ne', t i j h.le]
        · exact Or.inr fun i j h => by show ((1 : Matrix (Fin D.N) (Fin D.N) (w'.adicCompletion D.K)) + M) i j = 0; simp [Matrix.one_apply_ne h.ne, t i j h.le]
    · rw [hy.2 w' h]
      exact lowerBlockDet_unitriangular k _ (fun i => by simp) (Or.inl fun i j h => by simp [Matrix.one_apply_ne h.ne'])

lemma exists_unit {m : ℕ} {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (a b : Fin m → K) (hb : ∀ i, v (b i) ≤ 1) (ha : ∀ i, v (a i) ≤ 1) (h : ∑ i, a i * b i = 1) :
    ∃ i, v (a i) = 1 := by
  by_contra hc
  push Not at hc
  have : v (∑ i, a i * b i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (hb i)).trans_lt (lt_of_le_of_ne (ha i) (hc i))
  rw [h, map_one] at this
  exact lt_irrefl _ this

lemma row_unit {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ IntegralGeneralLinear₃ D w) (i : Fin D.N) :
    ∃ j, Valued.v (g.val i j) = 1 := by
  refine exists_unit Valued.v (fun j => g.val i j) (fun j => g⁻¹.val j i) (fun j => hg.2 j i) (fun j => hg.1 i j) ?_
  simpa [Matrix.mul_apply] using congrFun (congrFun g.mul_inv i) i

lemma col_unit {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ IntegralGeneralLinear₃ D w) (j : Fin D.N) :
    ∃ i, Valued.v (g.val i j) = 1 := by
  refine exists_unit Valued.v (fun i => g.val i j) (fun i => g⁻¹.val j i) (fun i => hg.2 j i) (fun i => hg.1 i j) ?_
  simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun g.inv_mul j) j

lemma v_eq_one_of {x y : w.adicCompletion D.K} (hx : Valued.v x ≤ 1) (hne : Valued.v x ≠ 1) (hy : Valued.v y = 1) :
    Valued.v (x + y) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ (by rw [hy]; exact lt_of_le_of_ne hx hne), hy]

lemma le_last (i : Fin D.N) (h : i ≠ lastIndex₂ D) : i < lastIndex₂ D := by
  have : i.val ≠ D.N - 1 := fun e => h (Fin.ext e)
  show i.val < D.N - 1
  omega

lemma clear (hP : D.LiesAbovePlaceSet₂ D.P w) (hU : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw)
    (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w) {u : FiniteAdelicGL₁₁ D}
    (hu : u ∈ LevelSubgroup D n cc) :
    ∃ x ∈ U', (∀ w', w' ≠ w → atW D w' x = 1) ∧
      if Str D w then ∀ i, i ≠ lastIndex₂ D → (atW D w (x * u)).val i (lastIndex₂ D) = 0
      else ∀ j, j ≠ lastIndex₂ D → (atW D w (u * x)).val (lastIndex₂ D) j = 0 := by
  have hJ : atW D w u ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := ((mem_levelSubgroup₄.1 hu) w).2.1 hP
  have hl : (lastIndex₂ D).val = D.N - 1 := rfl
  set N' := lastIndex₂ D with hN'
  set g := atW D w u with hgdef
  by_cases hs : Str D w
  · simp only [hs, if_true]
    obtain ⟨x1, hx1, o1, hun⟩ : ∃ x1 ∈ U', (∀ w', w' ≠ w → atW D w' x1 = 1) ∧
        (∀ i, Valued.v ((atW D w (x1 * u)).val i N') ≤ 1) ∧ Valued.v ((atW D w (x1 * u)).val N' N') = 1 := by
      by_cases hd : Valued.v (g.val N' N') = 1
      · exact ⟨1, U'.one_mem, fun _ _ => map_one _, by rw [one_mul]; exact ⟨fun i => hJ.1.1 i N', hd⟩⟩
      obtain ⟨j, hj⟩ := row_unit hJ.1 N'
      have hjN : j ≠ N' := fun e => hd (e ▸ hj)
      have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(cc : ℤ)) :=
        hj ▸ hJ.2 N' j (by rw [if_pos hs]; exact ⟨hl.ge, le_last j hjN⟩)
      obtain ⟨i, hi⟩ := col_unit hJ.1 N'
      have hiN : i ≠ N' := fun e => hd (e ▸ hi)
      obtain ⟨x, hx, ho, he⟩ := elem hP hU hUw (Matrix.single N' i (1 : w.adicCompletion D.K))
        (Matrix.single_mul_single_of_ne _ _ _ _ hiN _)
        (Or.inr fun a b hab => Matrix.single_apply_of_ne _ _ _ _ _ fun h => by
          have := le_last i hiN
          rw [← h.1, ← h.2] at hab; omega)
        (fun a b => by rw [Matrix.single_apply]; split <;> simp)
        (fun a b _ => by rw [Matrix.single_apply]; split <;> first | exact (map_one _).le.trans h1 | simp)
      refine ⟨x, hx, ho, ?_⟩
      rw [map_mul, Units.val_mul, he, add_mul, one_mul]
      refine ⟨fun a => ?_, ?_⟩
      · rw [Matrix.add_apply]
        refine (Valued.v.map_add _ _).trans (max_le (hJ.1.1 a N') ?_)
        by_cases ha : a = N'
        · subst ha; rw [Matrix.single_mul_apply_same, one_mul]; exact hJ.1.1 i _
        · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]; simp
      · rw [Matrix.add_apply, Matrix.single_mul_apply_same, one_mul]
        exact v_eq_one_of (hJ.1.1 _ _) hd hi
    set g1 := (atW D w (x1 * u)).val with hg1
    have hne : g1 N' N' ≠ 0 := fun h => by simpa [h] using hun.2
    refine Exists.elim (elem hP hU hUw
      (Matrix.of fun a b => if b = N' ∧ a ≠ N' then -(g1 a N') / g1 N' N' else 0) ?_ ?_ ?_ ?_) fun x ⟨hx, ho, he⟩ => ?_
    rotate_left 4
    · refine ⟨x * x1, U'.mul_mem hx hx1, fun w' h => by rw [map_mul, ho w' h, o1 w' h, one_mul], fun i hi => ?_⟩
      rw [mul_assoc, map_mul, Units.val_mul, he, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single N']
      · show g1 i N' + _ * g1 N' N' = 0
        simp only [Matrix.of_apply, hi, ne_eq, not_false_iff, and_self, if_true]
        rw [div_mul_cancel₀ _ hne, add_neg_cancel]
      · intro b _ hb; simp [hb]
      · simp
    · ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      congr 1
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [Matrix.of_apply]
      split_ifs <;> simp_all
    · refine Or.inl fun a b hab => ?_
      simp only [Matrix.of_apply]
      rw [if_neg]
      rintro ⟨rfl, ha⟩
      exact not_le.2 (le_last a ha) hab
    · intro a b
      simp only [Matrix.of_apply]
      split_ifs
      · rw [map_div₀, Valuation.map_neg, hun.2, div_one]; exact hun.1 a
      · simp
    · intro a b hab
      simp only [Matrix.of_apply]
      rw [if_neg]
      · simp
      rintro ⟨rfl, -⟩
      rw [ArtinGaloisProofs.LevelSubgroupCompactOpen.blk, if_pos hs] at hab
      omega
  · simp only [hs, if_false]
    obtain ⟨x1, hx1, o1, hun⟩ : ∃ x1 ∈ U', (∀ w', w' ≠ w → atW D w' x1 = 1) ∧
        (∀ i, Valued.v ((atW D w (u * x1)).val N' i) ≤ 1) ∧ Valued.v ((atW D w (u * x1)).val N' N') = 1 := by
      by_cases hd : Valued.v (g.val N' N') = 1
      · exact ⟨1, U'.one_mem, fun _ _ => map_one _, by rw [mul_one]; exact ⟨fun i => hJ.1.1 N' i, hd⟩⟩
      obtain ⟨j, hj⟩ := col_unit hJ.1 N'
      have hjN : j ≠ N' := fun e => hd (e ▸ hj)
      have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(cc : ℤ)) :=
        hj ▸ hJ.2 j N' (by rw [if_neg hs]; exact ⟨le_last j hjN, hl.ge⟩)
      obtain ⟨i, hi⟩ := row_unit hJ.1 N'
      have hiN : i ≠ N' := fun e => hd (e ▸ hi)
      obtain ⟨x, hx, ho, he⟩ := elem hP hU hUw (Matrix.single i N' (1 : w.adicCompletion D.K))
        (Matrix.single_mul_single_of_ne _ _ _ _ hiN.symm _)
        (Or.inl fun a b hab => Matrix.single_apply_of_ne _ _ _ _ _ fun h => by
          have := le_last i hiN
          rw [← h.1, ← h.2] at hab; omega)
        (fun a b => by rw [Matrix.single_apply]; split <;> simp)
        (fun a b _ => by rw [Matrix.single_apply]; split <;> first | exact (map_one _).le.trans h1 | simp)
      refine ⟨x, hx, ho, ?_⟩
      rw [map_mul, Units.val_mul, he, mul_add, mul_one]
      refine ⟨fun a => ?_, ?_⟩
      · rw [Matrix.add_apply]
        refine (Valued.v.map_add _ _).trans (max_le (hJ.1.1 N' a) ?_)
        by_cases ha : a = N'
        · subst ha; rw [Matrix.mul_single_apply_same, mul_one]; exact hJ.1.1 _ i
        · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ha]; simp
      · rw [Matrix.add_apply, Matrix.mul_single_apply_same, mul_one]
        exact v_eq_one_of (hJ.1.1 _ _) hd hi
    set g1 := (atW D w (u * x1)).val with hg1
    have hne : g1 N' N' ≠ 0 := fun h => by simpa [h] using hun.2
    refine Exists.elim (elem hP hU hUw
      (Matrix.of fun a b => if a = N' ∧ b ≠ N' then -(g1 N' b) / g1 N' N' else 0) ?_ ?_ ?_ ?_) fun x ⟨hx, ho, he⟩ => ?_
    rotate_left 4
    · refine ⟨x1 * x, U'.mul_mem hx1 hx, fun w' h => by rw [map_mul, ho w' h, o1 w' h, one_mul], fun i hi => ?_⟩
      rw [← mul_assoc, map_mul, Units.val_mul, he, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single N']
      · show g1 N' i + g1 N' N' * _ = 0
        simp only [Matrix.of_apply, hi, ne_eq, not_false_iff, and_self, if_true]
        rw [mul_div_cancel₀ _ hne, add_neg_cancel]
      · intro b _ hb; simp [hb]
      · simp
    · ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      congr 1
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [Matrix.of_apply]
      split_ifs <;> simp_all
    · refine Or.inr fun a b hab => ?_
      simp only [Matrix.of_apply]
      rw [if_neg]
      rintro ⟨rfl, hb⟩
      exact not_le.2 (le_last b hb) hab
    · intro a b
      simp only [Matrix.of_apply]
      split_ifs
      · rw [map_div₀, Valuation.map_neg, hun.2, div_one]; exact hun.1 b
      · simp
    · intro a b hab
      simp only [Matrix.of_apply]
      rw [if_neg]
      · simp
      rintro ⟨rfl, -⟩
      rw [ArtinGaloisProofs.LevelSubgroupCompactOpen.blk, if_neg hs] at hab
      omega

end ArtinGaloisProofs.ColumnClearing
