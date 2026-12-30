import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.NormalizedDiagonalPreservesLattice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UOperatorLatticeComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems (comp IsProd)

variable {B : Base} {D : Datum B}

theorem lt1 {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le'
  · obtain ⟨a, rfl⟩ : ∃ a, WithZero.exp a = x := ⟨_, WithZero.exp_log h0⟩
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

theorem exp_cc_le (cc : ℕ) : WithZero.exp (-(cc : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem cc_zero {cc : ℕ} (h : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(cc : ℤ))) : cc = 0 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h; omega

def Blk (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) : Prop :=
  if Str D w then i = lastIndex₂ D ∧ j ≠ lastIndex₂ D else i ≠ lastIndex₂ D ∧ j = lastIndex₂ D

theorem mem_parahoric_iff_block_valuation_le {w : RamanujanSelberg.Pl D.K} {cc : ℕ} {g : GL (Fin D.N) (w.adicCompletion D.K)} :
    g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc ↔
      g ∈ IntegralGeneralLinear₃ D w ∧ ∀ i j, Blk w i j → Valued.v (g.val i j) ≤ WithZero.exp (-(cc : ℤ)) := by
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j => imp_congr_left ?_
  have := i.isLt; have := j.isLt
  unfold Blk
  split_ifs <;> simp only [ne_eq, Fin.ext_iff, lastIndex₂] <;> omega

theorem row_unit {w : RamanujanSelberg.Pl D.K} {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ IntegralGeneralLinear₃ D w) (a : Fin D.N) :
    ∃ k, Valued.v (g.val a k) = 1 := by
  by_contra hc
  push Not at hc
  have h : Valued.v ((g.val * g⁻¹.val) a a) < 1 := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hg.2 k a)) (lt_of_le_of_ne (hg.1 a k) (hc k))
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, map_one] at h
  exact lt_irrefl _ h

theorem col_unit {w : RamanujanSelberg.Pl D.K} {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ IntegralGeneralLinear₃ D w) (a : Fin D.N) :
    ∃ k, Valued.v (g.val k a) = 1 := by
  by_contra hc
  push Not at hc
  have h : Valued.v ((g⁻¹.val * g.val) a a) < 1 := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg.2 a k)) (lt_of_le_of_ne (hg.1 k a) (hc k))
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq, map_one] at h
  exact lt_irrefl _ h

def lastColumnMatrix (w : RamanujanSelberg.Pl D.K) (r : Fin D.N → w.adicCompletion D.K) :
    Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) :=
  fun i j => if j = lastIndex₂ D ∧ i ≠ lastIndex₂ D then r i else 0

def lastRowMatrix₂ (w : RamanujanSelberg.Pl D.K) (r : Fin D.N → w.adicCompletion D.K) :
    Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) :=
  fun i j => if i = lastIndex₂ D ∧ j ≠ lastIndex₂ D then r j else 0

theorem lowerBlockDet_eq_last_entry {R : Type} [CommRing R] (g : GL (Fin D.N) R) :
    lowerBlockDet D (D.N - 1) g = g.val (lastIndex₂ D) (lastIndex₂ D) := by
  let _ : Unique {i : Fin D.N // D.N - 1 ≤ i.val} :=
    { default := ⟨lastIndex₂ D, le_refl (D.N - 1)⟩
      uniq := fun i => Subtype.ext (Fin.ext (by
        have := i.1.isLt; have := i.2
        show i.1.val = D.N - 1; omega)) }
  unfold lowerBlockDet
  rw [Matrix.det_unique]; rfl

theorem not_mem_sdiff_of_mem_places_above_p {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w :=
  fun h => ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_P_of_isPlaceOutsideP D h hw

theorem not_rn {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := fun h => by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above h
  exact ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hi hw

theorem lev_P {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) {g : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) : InLocalLevelSubgroup D n cc w g :=
  ⟨fun h => absurd h (not_mem_sdiff_of_mem_places_above_p hw), fun _ => hg, fun h => absurd h (not_rn hw), fun _ => hg.1⟩

section lev
variable {c : Coef B} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  (hP : IsProd D U' Uw) (hU : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
  {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w)
include hP hU hw

theorem mem_GO_and_valuation_le_of_mem_Uw {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ Uw w) :
    g ∈ IntegralGeneralLinear₃ D w ∧ ∀ i j, Blk w i j → Valued.v (g.val i j) ≤ WithZero.exp (-(cc : ℤ)) :=
  mem_parahoric_iff_block_valuation_le.1 (((ArtinGaloisProofs.OperatorTransferNebentypus.mem_localFactor_iff_mem_localLevel hP hU w g).1 hg).1.2.1 hw)

theorem unip (A : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (h2 : ∀ i k j, A i k = 0 ∨ A k j = 0)
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hL : A (lastIndex₂ D) (lastIndex₂ D) = 0)
    (hB : ∀ i j, Blk w i j → Valued.v (A i j) ≤ WithZero.exp (-(cc : ℤ))) :
    ∃ g ∈ Uw w, g.val = 1 + A := by
  have hAA : A * A = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases h2 i k j with h | h <;> simp [h]
  let g : GL (Fin D.N) (w.adicCompletion D.K) := ⟨1 + A, 1 - A,
    by rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hAA]; abel,
    by rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hAA]; abel⟩
  have h1 : ∀ i j : Fin D.N, Valued.v ((1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j) ≤ 1 :=
    fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
  have hJ : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
    refine mem_parahoric_iff_block_valuation_le.2 ⟨⟨fun i j => (Valuation.map_add _ _ _).trans (max_le (h1 i j) (hA i j)),
      fun i j => (Valuation.map_sub _ _ _).trans (max_le (h1 i j) (hA i j))⟩, fun i j h => ?_⟩
    show Valued.v ((1 + A) i j) ≤ _
    have hne : i ≠ j := by
      unfold Blk at h
      rintro rfl; split_ifs at h <;> tauto
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    exact hB i j h
  refine ⟨g, (ArtinGaloisProofs.OperatorTransferNebentypus.mem_localFactor_iff_mem_localLevel hP hU w g).2 ⟨lev_P hw hJ, fun x hx => ?_⟩, rfl⟩
  rw [← ArtinGaloisProofs.OperatorTransferNebentypus.invNebentypusAtPoint_one hP hU w]
  refine ArtinGaloisProofs.OperatorTransferNebentypus.invNebentypusAtPoint_congr₃ f (fun v _ => ?_) fun v hv => ?_
  · by_cases hvw : v = w
    · subst hvw
      rw [map_one, lowerBlockDet_eq_last_entry, lowerBlockDet_eq_last_entry, hx.1]
      show (1 + A) _ _ = _
      simp [hL]
    · rw [hx.2 v hvw, map_one]
  · rw [hx.2 v (fun h => not_rn hw (h ▸ hv)), map_one]

theorem unip_col (r : Fin D.N → w.adicCompletion D.K) (hr : ∀ i, i ≠ lastIndex₂ D → Valued.v (r i) ≤ 1)
    (hs : ¬ Str D w → ∀ i, i ≠ lastIndex₂ D → Valued.v (r i) ≤ WithZero.exp (-(cc : ℤ))) :
    ∃ g ∈ Uw w, g.val = 1 + lastColumnMatrix w r := by
  refine unip hP hU hw _ (fun i k j => ?_) (fun i j => ?_) (by simp [lastColumnMatrix]) fun i j h => ?_
  · unfold lastColumnMatrix; by_cases hk : k = lastIndex₂ D <;> simp [hk]
  · unfold lastColumnMatrix; split_ifs with h
    · exact hr i h.2
    · simp
  · unfold lastColumnMatrix; split_ifs with h'
    · refine hs (fun hS => ?_) i h'.2
      rw [Blk, if_pos hS] at h
      exact h'.2 h.1
    · simp

theorem unip_row (r : Fin D.N → w.adicCompletion D.K) (hr : ∀ j, j ≠ lastIndex₂ D → Valued.v (r j) ≤ 1)
    (hs : Str D w → ∀ j, j ≠ lastIndex₂ D → Valued.v (r j) ≤ WithZero.exp (-(cc : ℤ))) :
    ∃ g ∈ Uw w, g.val = 1 + lastRowMatrix₂ w r := by
  refine unip hP hU hw _ (fun i k j => ?_) (fun i j => ?_) (by simp [lastRowMatrix₂]) fun i j h => ?_
  · unfold lastRowMatrix₂; by_cases hk : k = lastIndex₂ D <;> simp [hk]
  · unfold lastRowMatrix₂; split_ifs with h
    · exact hr j h.2
    · simp
  · unfold lastRowMatrix₂; split_ifs with h'
    · by_cases hS : Str D w
      · exact hs hS j h'.2
      · rw [Blk, if_neg hS] at h
        exact absurd h'.1 h.1
    · simp

theorem mix_str (hS : Str D w) {u : GL (Fin D.N) (w.adicCompletion D.K)} (hu : u ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    ∃ m ∈ Uw w, ∀ i, i ≠ lastIndex₂ D → (m * u).val i (lastIndex₂ D) = 0 := by
  obtain ⟨hG, hB⟩ := mem_parahoric_iff_block_valuation_le.1 hu
  obtain ⟨m1, hm1, hd⟩ : ∃ m1 ∈ Uw w, Valued.v ((m1 * u).val (lastIndex₂ D) (lastIndex₂ D)) = 1 := by
    by_cases h : Valued.v (u.val (lastIndex₂ D) (lastIndex₂ D)) = 1
    · exact ⟨1, (Uw w).one_mem, by rwa [one_mul]⟩
    obtain ⟨i, hi⟩ := col_unit hG (lastIndex₂ D)
    obtain ⟨k, hk⟩ := row_unit hG (lastIndex₂ D)
    have hiL : i ≠ lastIndex₂ D := fun e => h (e ▸ hi)
    have hkL : k ≠ lastIndex₂ D := fun e => h (e ▸ hk)
    have hc : cc = 0 := cc_zero (hk ▸ hB _ k (by rw [Blk, if_pos hS]; exact ⟨rfl, hkL⟩))
    subst hc
    obtain ⟨g, hg, he⟩ := unip_row hP hU hw (fun j => if j = i then 1 else 0)
      (fun j _ => by split_ifs <;> simp) (fun _ j _ => by split_ifs <;> simp)
    refine ⟨g, hg, ?_⟩
    rw [Units.val_mul, he, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_eq_single i (fun j _ hj => by simp [lastRowMatrix₂, hj]) (by simp)]
    simp only [lastRowMatrix₂, ne_eq, hiL, not_false_eq_true, and_self, if_true, one_mul]
    rw [Valuation.map_add_eq_of_lt_right _ (by rw [hi]; exact lt_of_le_of_ne (hG.1 _ _) h), hi]
  set b := m1 * u
  have hb := ArtinGaloisProofs.LevelSubgroupCompactOpen.integralPoints_mul_mem (mem_GO_and_valuation_le_of_mem_Uw hP hU hw hm1).1 hG
  have hd0 : b.val (lastIndex₂ D) (lastIndex₂ D) ≠ 0 := fun e => by simp [e] at hd
  obtain ⟨g, hg, he⟩ := unip_col hP hU hw (fun i => -(b.val i (lastIndex₂ D) / b.val (lastIndex₂ D) (lastIndex₂ D)))
    (fun i _ => by rw [Valuation.map_neg, map_div₀, hd, div_one]; exact hb.1 _ _) (fun h => absurd hS h)
  refine ⟨g * m1, (Uw w).mul_mem hg hm1, fun i hi => ?_⟩
  rw [mul_assoc, Units.val_mul, he, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single (lastIndex₂ D) (fun j _ hj => by simp [lastColumnMatrix, hj]) (by simp)]
  simp only [lastColumnMatrix, ne_eq, hi, not_false_eq_true, and_self, if_true]
  field_simp
  ring

theorem mix_tr (hS : ¬ Str D w) {u : GL (Fin D.N) (w.adicCompletion D.K)} (hu : u ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    ∃ m ∈ Uw w, ∀ j, j ≠ lastIndex₂ D → (u * m).val (lastIndex₂ D) j = 0 := by
  obtain ⟨hG, hB⟩ := mem_parahoric_iff_block_valuation_le.1 hu
  obtain ⟨m1, hm1, hd⟩ : ∃ m1 ∈ Uw w, Valued.v ((u * m1).val (lastIndex₂ D) (lastIndex₂ D)) = 1 := by
    by_cases h : Valued.v (u.val (lastIndex₂ D) (lastIndex₂ D)) = 1
    · exact ⟨1, (Uw w).one_mem, by rwa [mul_one]⟩
    obtain ⟨i, hi⟩ := row_unit hG (lastIndex₂ D)
    obtain ⟨k, hk⟩ := col_unit hG (lastIndex₂ D)
    have hiL : i ≠ lastIndex₂ D := fun e => h (e ▸ hi)
    have hkL : k ≠ lastIndex₂ D := fun e => h (e ▸ hk)
    have hc : cc = 0 := cc_zero (hk ▸ hB k _ (by rw [Blk, if_neg hS]; exact ⟨hkL, rfl⟩))
    subst hc
    obtain ⟨g, hg, he⟩ := unip_col hP hU hw (fun j => if j = i then 1 else 0)
      (fun j _ => by split_ifs <;> simp) (fun _ j _ => by split_ifs <;> simp)
    refine ⟨g, hg, ?_⟩
    rw [Units.val_mul, he, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_eq_single i (fun j _ hj => by simp [lastColumnMatrix, hj]) (by simp)]
    simp only [lastColumnMatrix, ne_eq, hiL, not_false_eq_true, and_self, if_true, mul_one]
    rw [Valuation.map_add_eq_of_lt_right _ (by rw [hi]; exact lt_of_le_of_ne (hG.1 _ _) h), hi]
  set b := u * m1
  have hb := ArtinGaloisProofs.LevelSubgroupCompactOpen.integralPoints_mul_mem hG (mem_GO_and_valuation_le_of_mem_Uw hP hU hw hm1).1
  have hd0 : b.val (lastIndex₂ D) (lastIndex₂ D) ≠ 0 := fun e => by simp [e] at hd
  obtain ⟨g, hg, he⟩ := unip_row hP hU hw (fun i => -(b.val (lastIndex₂ D) i / b.val (lastIndex₂ D) (lastIndex₂ D)))
    (fun i _ => by rw [Valuation.map_neg, map_div₀, hd, div_one]; exact hb.1 _ _) (fun h => absurd h hS)
  refine ⟨m1 * g, (Uw w).mul_mem hm1 hg, fun i hi => ?_⟩
  rw [← mul_assoc, Units.val_mul, he, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single (lastIndex₂ D) (fun j _ hj => by simp [lastRowMatrix₂, hj]) (by simp)]
  simp only [lastRowMatrix₂, ne_eq, hi, not_false_eq_true, and_self, if_true]
  field_simp
  ring

end lev
end ArtinGaloisProofs.UOperatorLatticeComparison
