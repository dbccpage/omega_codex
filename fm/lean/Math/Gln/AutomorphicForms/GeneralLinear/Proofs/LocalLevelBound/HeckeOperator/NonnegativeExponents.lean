import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.HeckeOperator.Dominance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem row_bd (hb : St_bas) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {z : Mx (m + 1) (v.adicCompletion k)} (hz : Row v t z) :
    (∀ b, ‖z (Fin.last m) b‖ ≤ 1) ∧ ‖z (Fin.last m) (Fin.last m)‖ = 1 := by
  have h1 : ∀ b, ‖z (Fin.last m) b‖ ≤ 1 := fun b => by
    have e : z (Fin.last m) b = (z (Fin.last m) b - if b = Fin.last m then 1 else 0) + if b = Fin.last m then 1 else 0 := by ring
    rw [e]
    refine (((hb k).nrm v _).2.2 _).2.trans (max_le ((hz b).trans ht.le) ?_)
    split_ifs <;> simp
  refine ⟨h1, le_antisymm (h1 _) ?_⟩
  have h := hz (Fin.last m)
  rw [if_pos rfl] at h
  have e : (1 : v.adicCompletion k) = z (Fin.last m) (Fin.last m) + -(z (Fin.last m) (Fin.last m) - 1) := by ring
  have := (((hb k).nrm v (z (Fin.last m) (Fin.last m))).2.2 (-(z (Fin.last m) (Fin.last m) - 1))).2
  rw [← e, norm_one, norm_neg] at this
  rcases le_max_iff.1 this with h' | h'
  · exact h'
  · linarith

theorem norm_det_unipotent_mul_integralGL (hb : St_bas) (hm : St_mat) {n : ℕ} {y κ : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) (hκ : κ ∈ KO v n) : ‖(y * κ).val.det‖ = 1 := by
  have e : y.val.det = 1 := congrArg Units.val (((hm _ n).z0 y).2.2.2.2.2.2 hy)
  rw [Units.val_mul, Matrix.det_mul, e, one_mul]
  have := (((hb k).nrm v κ.val.det).2.1 0).1 (by rw [GeneralLinearForms.Proofs₂.IntegralOperatorLevel₂.valued_det_maximalCompact_eq_one v κ hκ]; simp)
  simpa using this

theorem van (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hi : SymmetricFunctions.LocalIwasawaDecomposition₃) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {c : k} {t : v.adicCompletion k} (ht : ‖t‖ < 1)
    {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType v c w) (hK : ∀ κ ∈ KO v (m + 1), Row v t κ.val → ∀ g, w (g * κ) = w g)
    (hN : ∀ l : Fin m → ℤ, l ≠ 0 → w (up m.le_succ (dg fun i => ϖ ^ l i)) = 0)
    (z : GL (Fin (m + 1)) (v.adicCompletion k)) (hz : Row v t z.val) (hd : ‖z.val.det‖ ≠ 1) : w z = 0 := by
  obtain ⟨l, y, κ, hy, hκ, hr, e⟩ := iw1 hb hc hm hi hϖ z (row_bd hb ht hz).1 (row_bd hb ht hz).2
  by_cases hl : l = 0
  · refine absurd ?_ hd
    have : (dg fun j => ϖ ^ l j : GL (Fin m) (v.adicCompletion k)) = 1 := by
      rw [hl]; exact Units.ext (by simp [dg])
    rw [e, this, map_one, mul_one]
    exact norm_det_unipotent_mul_integralGL hb hm hy hκ
  · rw [e, hK κ hκ (fun b => by rw [hr]; exact hz b), hW _ _ hy, hN l hl, mul_zero]

theorem elementary_mem_maximalCompact (hb : St_bas) (hc : St_cmp) {n : ℕ} (i j : Fin n) (h : i ≠ j) {s : v.adicCompletion k} (hs : ‖s‖ ≤ 1) : el i j h s ∈ KO v n := by
  have key : ∀ s : v.adicCompletion k, ‖s‖ ≤ 1 → ∀ a b, ‖(el i j h s).val a b‖ ≤ 1 := fun s hs a b => by
    rw [elementary_apply]
    refine (((hb k).nrm v _).2.2 _).2.trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · split_ifs
      · exact hs
      · simp
  exact ((hc k n).ko v _).2 fun a b => ⟨key s hs a b, key (-s) (by rwa [norm_neg]) a b⟩

theorem nonneg (hb : St_bas) (hc : St_cmp) (hd : St_dif) {c : k} (hU : IsUnramifiedCharacterOff c {v}ᶜ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType v c w)
    (hK : ∀ κ ∈ KO v (m + 1), (∀ b, κ.val (Fin.last m) b = if b = Fin.last m then 1 else 0) → ∀ g, w (g * κ) = w g)
    (l : Fin m → ℤ) (h0 : w (dg fun j => ϖ ^ ex l j) ≠ 0) (j : Fin (m + 1)) : 0 ≤ ex l j := by
  let f : ℕ → ℤ := fun a => if h : a < m then l ⟨a, h⟩ else 0
  have hf : Antitone f := antitone_nat_of_succ_le fun a => by
    by_cases ha : a + 1 < m + 1
    · have hne : (⟨a, by omega⟩ : Fin (m + 1)) ≠ ⟨a + 1, ha⟩ := fun e => by simpa using congrArg Fin.val e
      refine dom hb hd hU hϖ hW (ex l) ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl hne (fun s hs g => hK _ (elementary_mem_maximalCompact hb hc _ _ hne hs) (fun b => ?_) g) h0
      rw [elementary_apply, if_neg (by rintro ⟨e, -⟩; have := congrArg Fin.val e; simp at this; omega), add_zero, Matrix.one_apply]
      simp only [eq_comm]
    · show (if h : a + 1 < m then l ⟨a + 1, h⟩ else 0) ≤ (if h : a < m then l ⟨a, h⟩ else 0)
      rw [dif_neg (by omega), dif_neg (by omega)]
  have := hf (Nat.lt_succ_iff.1 j.2)
  have e : f m = 0 := dif_neg (lt_irrefl m)
  rw [e] at this
  exact this
