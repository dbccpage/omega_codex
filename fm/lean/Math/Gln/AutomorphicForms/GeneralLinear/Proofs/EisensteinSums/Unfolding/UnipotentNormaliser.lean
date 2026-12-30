import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.Unfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.IntegrationOrder

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockShearMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_uni uni_val uni_add blk_add cm col_val)
open GeneralLinearForms.Proofs₂.UnfoldingIntegrationOrder (cornerBlockEmbed_mul cornerBlockEmbed_one)

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem skew {J : Type} [Fintype J] (hmu : St_mu) (B : J → Prop) (E : (J → Ad k) → J → Ad k) (mE : Measurable E) (h0 : ∀ X q, B q → E X q = 0)
    (h1 : ∀ X X', (∀ q, B q → X q = X' q) → E X = E X') : MeasurePreserving (fun X => E X + X) (muP k J) (muP k J) := by
  haveI := (hmu k).1
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => Ad k) B
  have he : MeasurePreserving e (muP k J) ((Measure.pi fun _ : {q // B q} => muA k).prod (Measure.pi fun _ : {q // ¬ B q} => muA k)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : J => muA k) B
  let ε : ({q // B q} → Ad k) → ({q // ¬ B q} → Ad k) := fun Y q => E (e.symm (Y, 0)) q.1
  have mε : Measurable ε := by
    refine measurable_pi_iff.2 fun q => ?_
    exact (measurable_pi_apply q.1).comp (mE.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  have hS : MeasurePreserving (fun p : ({q // B q} → Ad k) × ({q // ¬ B q} → Ad k) => (id p.1, ε p.1 + p.2))
      ((Measure.pi fun _ : {q // B q} => muA k).prod (Measure.pi fun _ : {q // ¬ B q} => muA k)) ((Measure.pi fun _ : {q // B q} => muA k).prod (Measure.pi fun _ : {q // ¬ B q} => muA k)) :=
    (MeasurePreserving.id _).skew_product (g := fun Y Z => ε Y + Z) ((mε.comp measurable_fst).add measurable_snd) (Eventually.of_forall fun Y => map_add_left_eq_self _ _)
  have := (he.symm e).comp (hS.comp he)
  convert this using 1
  funext X
  funext q
  have e2 : E (e.symm ((e X).1, 0)) = E X := h1 _ _ fun q hq => by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq]
  by_cases hq : B q
  · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq, h0 X q hq]
  · have : ε (e X).1 ⟨q, hq⟩ = E X q := by simp only [ε]; rw [e2]
    simp only [Function.comp, id]
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hq] at this ⊢
    rw [this]

variable {i l : ℕ}

theorem meas_blk (a b : Fin (i + l)) : Measurable fun X : Blk (i + l) l → Ad k => blk X a b := by
  simp only [blk, of_apply]
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

def NormalisesUnipotentBlock (y : G k (i + l)) : Prop := ∃ T : (Blk (i + l) l → Ad k) → (Blk (i + l) l → Ad k), MeasurePreserving T (muP k _) (muP k _) ∧
  ∀ X, (uni X * y : G k (i + l)) = y * uni (T X) ∧ sup 0 (uni (T X) : G k (i + l)) = sup 0 (uni X : G k (i + l))

theorem sh_one : NormalisesUnipotentBlock (1 : G k (i + l)) := ⟨id, MeasurePreserving.id _, fun X => ⟨by simp, rfl⟩⟩
theorem sh_mul {y y' : G k (i + l)} (h : NormalisesUnipotentBlock y) (h' : NormalisesUnipotentBlock y') : NormalisesUnipotentBlock (y * y') := by
  obtain ⟨T, m, e⟩ := h
  obtain ⟨T', m', e'⟩ := h'
  refine ⟨T' ∘ T, m'.comp m, fun X => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, (e X).1, mul_assoc, (e' (T X)).1, mul_assoc]; rfl
  · exact ((e' (T X)).2).trans (e X).2

theorem normalisesUnipotentBlock_col_of_le (hmu : St_mu) (hu : UnipotentColumnIdentities) {p : ℕ} (hl : l ≤ p) (hp : p ≤ i + l) (x : Fin p → Ad k) : NormalisesUnipotentBlock (RankinSelbergDefinitions.col p x : G k (i + l)) := by
  refine ⟨fun X => eU p (sh hp X x) + X, skew hmu (fun q : Blk (i + l) l => q.1.2.val ≠ p) _ ?_ ?_ ?_, fun X => ?_⟩
  · refine measurable_pi_iff.2 fun q => ?_
    unfold eU
    split_ifs with hq
    · unfold sh
      exact Finset.measurable_sum _ fun s _ => (meas_blk _ _).mul_const _
    · exact measurable_const
  · intro X q hq
    simp [eU, hq]
  · intro X X' hX
    funext q
    unfold eU
    split_ifs with hq
    · unfold sh
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      simp only [blk, of_apply]
      split_ifs with h2
      · exact hX _ (by have := s.2; simp; omega)
      · rfl
    · rfl
  · have U := hu (Ad k) i l p hp X x hl
    have e : eU p (sh hp X x) + X = X + eU p (sh hp X x) := add_comm _ _
    simp only [e]; exact ⟨U.1, U.2.2.1⟩

def AdelicRowShift (j : ℕ) (hj : j < i + l) (y : Fin j → Ad k) (X : Blk (i + l) l → Ad k) : Blk (i + l) l → Ad k :=
  fun q => if h : q.1.1.val < j then - (y ⟨q.1.1.val, h⟩ * blk X ⟨j, hj⟩ q.1.2) else 0

theorem row_id {j : ℕ} (hjl : j < l) (hj : j < i + l) (y : Fin j → Ad k) (X : Blk (i + l) l → Ad k) :
    (uni X * RankinSelbergDefinitions.col j y : G k (i + l)) = RankinSelbergDefinitions.col j y * uni (AdelicRowShift j hj y X + X) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, uni_val, uni_val, col_val, blk_add]
  have e1 : blk X * cm (i + l) j y = 0 := by
    ext r s
    rw [mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [cm, blk, of_apply]
    by_cases h1 : t.val < j ∧ s.val = j
    · have : ¬ (r.val < l ∧ l ≤ t.val) := fun e => by omega
      simp [this]
    · simp [h1]
  have e2 : cm (i + l) j y * blk X = - blk (AdelicRowShift j hj y X) := by
    ext r s
    rw [mul_apply, Matrix.neg_apply, Finset.sum_eq_single (⟨j, hj⟩ : Fin (i + l))]
    · simp only [cm, blk, of_apply, AdelicRowShift]
      by_cases h1 : r.val < j
      · by_cases h2 : l ≤ s.val
        · have h3 : r.val < l ∧ l ≤ s.val := ⟨by omega, h2⟩
          simp [h1, h2, h3, hjl]
        · have h3 : ¬ (r.val < l ∧ l ≤ s.val) := fun e => h2 e.2
          have h4 : ¬ (j < l ∧ l ≤ s.val) := fun e => h2 e.2
          simp [h3, h4]
      · by_cases h3 : r.val < l ∧ l ≤ s.val
        · simp [h1, h3]
        · simp [h1, h3]
    · intro t _ ht
      have : ¬ (r.val < j ∧ t.val = j) := fun e => ht (Fin.ext e.2)
      simp [cm, this]
    · simp
  have e3 : cm (i + l) j y * blk (AdelicRowShift j hj y X) = 0 := by
    ext r s
    rw [mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [cm, blk, of_apply, AdelicRowShift]
    by_cases h1 : r.val < j ∧ t.val = j
    · have : ¬ t.val < j := by omega
      by_cases h3 : t.val < l ∧ l ≤ s.val <;> simp [this, h3]
    · simp [h1]
  simp only [add_mul, mul_add, one_mul, mul_one, e1, e2, e3, add_zero]; abel

theorem superdiag_unipotent_adelicRowShift {j : ℕ} (hjl : j < l) (hj : j < i + l) (y : Fin j → Ad k) (X : Blk (i + l) l → Ad k) : sup 0 (uni (AdelicRowShift j hj y X) : G k (i + l)) = 0 := by
  unfold SymmetricFunctions.sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · have h4 : a ≠ b := fun e => by rw [e] at h; omega
    rw [uni_val, Matrix.add_apply, Matrix.one_apply, if_neg h4, zero_add]
    simp only [blk, of_apply, AdelicRowShift]
    by_cases h3 : a.val < l ∧ l ≤ b.val
    · have : ¬ a.val < j := by omega
      simp [h3, this]
    · simp [h3]
  · rfl

theorem normalisesUnipotentBlock_col_of_lt (hmu : St_mu) (hm : St_mat) {j : ℕ} (hjl : j < l) (y : Fin j → Ad k) : NormalisesUnipotentBlock (RankinSelbergDefinitions.col j y : G k (i + l)) := by
  have hj : j < i + l := by omega
  refine ⟨fun X => AdelicRowShift j hj y X + X, skew hmu (fun q : Blk (i + l) l => ¬ q.1.1.val < j) _ ?_ ?_ ?_, fun X => ⟨row_id hjl hj y X, ?_⟩⟩
  · refine measurable_pi_iff.2 fun q => ?_
    unfold AdelicRowShift
    split_ifs with hq
    · exact ((meas_blk _ _).const_mul _).neg
    · exact measurable_const
  · intro X q hq
    simp [AdelicRowShift, hq]
  · intro X X' hX
    funext q
    unfold AdelicRowShift
    split_ifs with hq
    · congr 2
      simp only [blk, of_apply]
      split_ifs with h2
      · exact hX _ (by simp)
      · rfl
    · rfl
  · rw [uni_add, (hm _ _).sup 0 _ _ (uni_uni _) (uni_uni _), superdiag_unipotent_adelicRowShift hjl, zero_add]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg → ReductionTheory.St_mat → WeylConjugateBlockSwap → UnipotentColumnIdentities → LeviUnipotentConjKeepsMeasure := by
  intro _ _ hmu _ hm hw hu k _ _ _ i l a d ha hd
  have A : ∀ t j (a : G k i), i ≤ j + t → IsUnipotentTrivialColumns₂ j a → NormalisesUnipotentBlock (nuA a : G k (i + l)) := by
    intro t
    induction t with
    | zero =>
      intro j a hj hz
      have : a = 1 := (((hm (Ad k) i).z0 a).2.2.2.1).1 ⟨hz.1, fun r s _ hne => hz.2 r s (by have := s.2; omega) hne⟩
      rw [this, cornerBlockEmbed_one]; exact sh_one
    | succ t ih =>
      intro j a hj hz
      by_cases hji : i ≤ j
      · exact ih j a (by omega) hz
      · obtain ⟨x, y', hy', rfl⟩ := (hm (Ad k) i).zc j a hz
        rw [cornerBlockEmbed_mul, (hw (Ad k) i l).2 j x (by omega)]
        exact sh_mul (ih (j + 1) y' (by omega) hy') (normalisesUnipotentBlock_col_of_le hmu hu (Nat.le_add_right l j) (by omega) _)
  have D : ∀ t j (d : G k l), l ≤ j + t → IsUnipotentTrivialColumns₂ j d → NormalisesUnipotentBlock (up (Nat.le_add_left l i) d : G k (i + l)) := by
    intro t
    induction t with
    | zero =>
      intro j d hj hz
      have : d = 1 := (((hm (Ad k) l).z0 d).2.2.2.1).1 ⟨hz.1, fun r s _ hne => hz.2 r s (by have := s.2; omega) hne⟩
      rw [this, map_one]; exact sh_one
    | succ t ih =>
      intro j d hj hz
      by_cases hji : l ≤ j
      · exact ih j d (by omega) hz
      · obtain ⟨x, y', hy', rfl⟩ := (hm (Ad k) l).zc j d hz
        rw [map_mul, ((hm (Ad k) (i + l)).reductionTheoryField1.2 j l (by omega) (Nat.le_add_left l i)).2 (by omega) x]
        exact sh_mul (ih (j + 1) y' (by omega) hy') (normalisesUnipotentBlock_col_of_lt hmu hm (by omega) _)
  exact sh_mul (A i 0 a (by omega) (((hm (Ad k) i).z0 a).2.1.1 ha)) (D l 0 d (by omega) (((hm (Ad k) l).z0 d).2.1.1 hd))

end GeneralLinearForms.Proofs₂.BlockShearMeasure
