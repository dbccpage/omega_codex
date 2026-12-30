import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.HeckeOperator.NonnegativeExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem core (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hd : St_dif) (hi : SymmetricFunctions.LocalIwasawaDecomposition₃) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {c : k} (hU : IsUnramifiedCharacterOff c {v}ᶜ)
    {t : v.adicCompletion k} (ht : ‖t‖ < 1) {w w' : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType v c w) (hW' : IsLocalWhittakerType v c w')
    (hK : ∀ κ ∈ KO v (m + 1), Row v t κ.val → ∀ g, w (g * κ) = w g)
    (hN : ∀ l : Fin m → ℤ, l ≠ 0 → w (up m.le_succ (dg fun i => ϖ ^ l i)) = 0)
    (hK' : ∀ κ ∈ KO v (m + 1), (∀ b, κ.val (Fin.last m) b = if b = Fin.last m then 1 else 0) → ∀ g, w' (g * κ) = w' g)
    {e : ℤ} (he : 0 < e) (ν : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ) (hν : ∀ y ∈ ν.support, ‖y.val.det‖ = q v ^ (-e) ∧ Row v t y.val)
    (hs : ∀ g, w' g = ν.sum fun y a => a * w (g * y)) (x : GL (Fin m) (v.adicCompletion k)) : w' (up m.le_succ x) = 0 := by
  have hr : ∀ b, (up m.le_succ x : GL (Fin (m + 1)) (v.adicCompletion k)).val (Fin.last m) b = if b = Fin.last m then 1 else 0 := fun b => by
    rw [((hm _ (m + 1)).up m m.le_succ x).2.2.2.2, dif_neg (by simp)]
    simp only [eq_comm]
  obtain ⟨l, y, κ, hy, hκ, hr', e'⟩ := iw1 hb hc hm hi hϖ (up m.le_succ x) (fun b => by rw [hr]; split_ifs <;> simp) (by rw [hr, if_pos rfl, norm_one])
  rw [e', hK' κ hκ (fun b => by rw [hr', hr]), hW' _ _ hy]
  refine mul_eq_zero_of_right _ ?_
  by_contra h0
  rw [upperLeftEmbedding_diagonal_zpow hm] at h0
  have nn := nonneg hb hc hd hU hϖ hW' hK' l h0
  refine h0 ?_
  rw [hs]
  refine Finset.sum_eq_zero fun y hy => ?_
  refine mul_eq_zero_of_right _ (van hb hc hm hi hϖ ht hW hK hN _ (fun b => ?_) ?_)
  · have : ((dg fun j => ϖ ^ ex l j) * y : GL (Fin (m + 1)) (v.adicCompletion k)).val (Fin.last m) b = y.val (Fin.last m) b := by
      have e0 : ex l (Fin.last m) = 0 := dif_neg (by simp)
      refine (Matrix.diagonal_mul _ _ _ _).trans ?_
      show ((ϖ ^ ex l (Fin.last m) : (v.adicCompletion k)ˣ) : v.adicCompletion k) * _ = _
      rw [e0, zpow_zero, Units.val_one, one_mul]
    rw [this]
    exact (hν y hy).2 b
  · have q1 := q_gt v
    have e1 : ‖((dg fun j => ϖ ^ ex l j) * y : GL (Fin (m + 1)) (v.adicCompletion k)).val.det‖ ≤ q v ^ (-e) := by
      rw [Units.val_mul, Matrix.det_mul, norm_mul, (hν y hy).1]
      refine mul_le_of_le_one_left (zpow_nonneg (by linarith) _) ?_
      have : (dg fun j => ϖ ^ ex l j : GL (Fin (m + 1)) (v.adicCompletion k)).val.det = ∏ j, ((ϖ ^ ex l j : (v.adicCompletion k)ˣ) : v.adicCompletion k) := Matrix.det_diagonal
      rw [this, norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [nz hb hϖ]
      exact zpow_le_one_of_nonpos₀ q1.le (by have := nn j; omega)
    have e2 : q v ^ (-e) < 1 := zpow_lt_one_of_neg₀ q1 (by omega)
    exact (e1.trans_lt e2).ne
