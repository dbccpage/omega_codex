import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.DifferenceOfSums.ElementaryUnipotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem um (hb : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (((hb.nrm v x).2.2 y).2).trans (max_le hx hy)

theorem one_le (v : Pl k) (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b‖ ≤ 1 := by
  rw [one_apply]; split_ifs <;> simp

theorem conj_val {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) {R : Type} [CommRing R] (Y : GL (Fin n) R) (t : R) (a b) :
    (Y⁻¹ * x01 n t * Y).val a b = (1 : Matrix (Fin n) (Fin n) R) a b + Y⁻¹.val a i0 * t * Y.val i1 b := by
  have : (Y⁻¹ * x01 n t * Y).val = 1 + Y⁻¹.val * ElementaryNilpotent n t * Y.val := by
    rw [Units.val_mul, Units.val_mul, elementaryUnipotent_val, mul_add, mul_one, add_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [this, Matrix.add_apply, mul_elementaryNilpotent_mul_apply h0 h1]

theorem conj_elementaryUnipotent_mem_maximalCompact (hb : AdelicAnalysis.AdeleComponentProperties k) (hc : AdelicAnalysis.AdelicGLComponentProperties k n) {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (v : Pl k)
    (Y : GL (Fin n) (v.adicCompletion k)) (t : v.adicCompletion k) (h : ∀ a b, ‖Y⁻¹.val a i0 * t * Y.val i1 b‖ ≤ 1) :
    Y⁻¹ * x01 n t * Y ∈ KO v n := by
  rw [hc.ko]
  intro a b
  constructor
  · rw [conj_val h0 h1]; exact um hb v _ _ (one_le v a b) (h a b)
  · have e : (Y⁻¹ * x01 n t * Y).inv = (Y⁻¹ * x01 n (-t) * Y).val := by
      rw [← elementaryUnipotent_inv, Units.inv_eq_val_inv]
      congr 1
      group
    rw [e, conj_val h0 h1]
    refine um hb v _ _ (one_le v a b) ?_
    have := h a b
    rwa [mul_neg, neg_mul, norm_neg]

theorem elementaryUnipotent_mem_maximalCompact (hb : AdelicAnalysis.AdeleComponentProperties k) (hc : AdelicAnalysis.AdelicGLComponentProperties k n) {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (v : Pl k)
    (t : v.adicCompletion k) (h : ‖t‖ ≤ 1) : x01 n t ∈ KO v n := by
  have := conj_elementaryUnipotent_mem_maximalCompact hb hc h0 h1 v 1 t (fun a b => by
    rw [inv_one, Units.val_one, norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (one_le v _ _) (norm_nonneg _) h) (norm_nonneg _) (one_le v _ _))
  simpa using this

theorem norm_unipotent_mul_entry_le (hb : AdelicAnalysis.AdeleComponentProperties k) {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (v : Pl k) (t : v.adicCompletion k) (h : ‖t‖ ≤ 1)
    (D : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (r : ℝ) (hD : ∀ a b, ‖D a b‖ ≤ r) (a b) : ‖((1 + ElementaryNilpotent n t) * D) a b‖ ≤ r := by
  rw [add_mul, one_mul, Matrix.add_apply, Nn_mul h0 h1]
  refine um hb v _ _ (hD a b) ?_
  have hr : 0 ≤ r := (norm_nonneg _).trans (hD a b)
  split_ifs
  · rw [norm_mul]; exact (mul_le_mul h (hD _ _) (norm_nonneg _) zero_le_one).trans (one_mul r).le
  · simpa using hr

theorem norm_mul_unipotent_entry_le (hb : AdelicAnalysis.AdeleComponentProperties k) {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (v : Pl k) (t : v.adicCompletion k) (h : ‖t‖ ≤ 1)
    (D : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (r : ℝ) (hD : ∀ a b, ‖D a b‖ ≤ r) (a b) : ‖(D * (1 + ElementaryNilpotent n t)) a b‖ ≤ r := by
  rw [mul_add, mul_one, Matrix.add_apply, mul_Nn h0 h1]
  refine um hb v _ _ (hD a b) ?_
  have hr : 0 ≤ r := (norm_nonneg _).trans (hD a b)
  split_ifs
  · rw [norm_mul]; exact (mul_le_mul (hD _ _) h (norm_nonneg _) hr).trans (mul_one r).le
  · simpa using hr

theorem norm_conj_sub_one_entry_le (hb : AdelicAnalysis.AdeleComponentProperties k) {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (v : Pl k) (t : v.adicCompletion k) (h : ‖t‖ ≤ 1)
    (g : GL (Fin n) (v.adicCompletion k)) (r : ℝ) (hD : ∀ a b, ‖(g.val - 1) a b‖ ≤ r) (a b) :
    ‖((x01 n t * g * (x01 n t)⁻¹).val - 1) a b‖ ≤ r := by
  have e : (x01 n t * g * (x01 n t)⁻¹).val - 1 = (1 + ElementaryNilpotent n t) * (g.val - 1) * (1 + ElementaryNilpotent n (-t)) := by
    have e1 : (1 + ElementaryNilpotent n t) * (1 + ElementaryNilpotent n (-t)) = 1 := by
      rw [← elementaryUnipotent_val, ← elementaryUnipotent_val, ← elementaryUnipotent_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Units.val_mul, Units.val_mul, elementaryUnipotent_inv, elementaryUnipotent_val, elementaryUnipotent_val, mul_sub, sub_mul, mul_one, e1]
  rw [e]
  exact norm_mul_unipotent_entry_le hb h0 h1 v _ (by rwa [norm_neg]) _ r (norm_unipotent_mul_entry_le hb h0 h1 v t h _ r hD) a b

theorem gv_rat_x01_eq_x01_cv (v : Pl k) (t : k) : gv v (rat (x01 n t)) = x01 n (cv v t) := by
  show GeneralLinearGroup.map (pv v) (GeneralLinearGroup.map (algebraMap k (Ad k)) (x01 n t)) = _
  rw [map_elementaryUnipotent, map_elementaryUnipotent]; rfl

theorem ginf_rat_x01_eq_x01_pinf (t : k) : glInfiniteComponent (rat (x01 n t)) = x01 n (pinf (algebraMap k (Ad k) t)) := by
  show GeneralLinearGroup.map pinf (GeneralLinearGroup.map (algebraMap k (Ad k)) (x01 n t)) = _
  rw [map_elementaryUnipotent, map_elementaryUnipotent]

theorem cong_conj (hb : AdelicAnalysis.AdeleComponentProperties k) (hc : AdelicAnalysis.AdelicGLComponentProperties k n) {i0 i1 : Fin n} (h0 : i0.val = 0) (h1 : i1.val = 1) (T : Finset (Pl k)) (M : (Ad k)ˣ)
    (γ : GL (Fin n) k) (t : k) (ht : ∀ v ∈ T, ‖cv v t‖ ≤ 1) (hγ : Cong T M (rat γ)) : Cong T M (rat (x01 n t * γ * (x01 n t)⁻¹)) := by
  intro v hv
  have e : gv v (rat (x01 n t * γ * (x01 n t)⁻¹)) = x01 n (cv v t) * gv v (rat γ) * (x01 n (cv v t))⁻¹ := by
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, gv_rat_x01_eq_x01_cv]
  rw [e]
  have hk := elementaryUnipotent_mem_maximalCompact hb hc h0 h1 v _ (ht v hv)
  exact ⟨(KO v n).mul_mem ((KO v n).mul_mem hk (hγ v hv).1) ((KO v n).inv_mem hk), norm_conj_sub_one_entry_le hb h0 h1 v _ (ht v hv) _ _ (hγ v hv).2⟩

end GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart
