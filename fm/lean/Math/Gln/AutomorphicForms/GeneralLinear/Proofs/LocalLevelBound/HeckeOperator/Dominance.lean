import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.WhittakerSupport.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalZetaOperator.Level

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundWhittakerSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.WhittakerSupportBound (el elementary_apply unipotent_elementary superdiagonal_diagonal_conj_elementary)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ norm_mul_entry_le₃ nrm_unif upperLeftEmbedding_diagonal_zpow ex diagonal_conj_apply₄ unipotent_diagonal_conj₂ q_gt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem nz (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (a : ℤ) : ‖((ϖ ^ a : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = q v ^ (-a) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb v hϖ, _root_.inv_zpow, _root_.zpow_neg]

theorem iw1 (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hi : SymmetricFunctions.LocalIwasawaDecomposition₃) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    (z : GL (Fin (m + 1)) (v.adicCompletion k)) (h1 : ∀ b, ‖z.val (Fin.last m) b‖ ≤ 1) (h2 : ‖z.val (Fin.last m) (Fin.last m)‖ = 1) :
    ∃ (l : Fin m → ℤ) (y κ : GL (Fin (m + 1)) (v.adicCompletion k)), Uni y ∧ κ ∈ KO v (m + 1) ∧ (∀ b, κ.val (Fin.last m) b = z.val (Fin.last m) b) ∧
      z = y * up m.le_succ (dg fun j => ϖ ^ l j) * κ := by
  obtain ⟨L, ⟨y, κ, hy, hκ, e⟩, -⟩ := hi k v (m + 1) ϖ hϖ z
  have hk := ((hc k (m + 1)).ko v κ).1 hκ
  have row : ∀ b, z.val (Fin.last m) b = ((ϖ ^ L (Fin.last m) : (v.adicCompletion k)ˣ) : v.adicCompletion k) * κ.val (Fin.last m) b := by
    intro b
    rw [e, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
    · rw [hy _ _ le_rfl, if_pos rfl, one_mul]
      exact Matrix.diagonal_mul _ _ _ _
    · intro a _ ha
      rw [hy _ _ (Fin.le_last a), if_neg (Ne.symm ha), zero_mul]
    · simp
  have n1 : 1 ≤ ‖((ϖ ^ L (Fin.last m) : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ := by
    rw [← h2, row, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hk _ _).1
  have n2 : ‖((ϖ ^ L (Fin.last m) : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ 1 := by
    have e1 : (κ.val * κ.inv) (Fin.last m) (Fin.last m) = 1 := by rw [κ.val_inv]; simp
    have e2 : ((ϖ ^ L (Fin.last m) : (v.adicCompletion k)ˣ) : v.adicCompletion k) = ∑ b, z.val (Fin.last m) b * κ.inv b (Fin.last m) := by
      rw [← mul_one ((ϖ ^ L (Fin.last m) : (v.adicCompletion k)ˣ) : v.adicCompletion k), ← e1, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [row, mul_assoc]
    rw [e2]
    refine norm_sum_le_adicCompletion₂ (hb k) v _ _ zero_le_one fun b _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (h1 b) (norm_nonneg _) (hk _ _).2
  have a0 : L (Fin.last m) = 0 := by
    have := le_antisymm n2 n1
    rw [nz hb hϖ] at this
    have := (zpow_eq_one_iff_right₀ (by linarith [q_gt v]) (q_gt v).ne').1 this
    omega
  refine ⟨fun j => L j.castSucc, y, κ, hy, hκ, fun b => ?_, ?_⟩
  · rw [row, a0]; simp
  · rw [e, upperLeftEmbedding_diagonal_zpow hm]
    congr 3
    funext j
    congr 1
    unfold ex
    split_ifs with h
    · rfl
    · rw [← a0]; congr 1; exact Fin.ext (by have := j.2; simp; omega)

theorem dom (hb : St_bas) (hd : St_dif) {c : k} (hU : IsUnramifiedCharacterOff c {v}ᶜ) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {n : ℕ}
    {w : GL (Fin n) (v.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType v c w) (L : Fin n → ℤ) (i j : Fin n) (hij : i.val + 1 = j.val) (hne : i ≠ j)
    (inv : ∀ s : v.adicCompletion k, ‖s‖ ≤ 1 → ∀ g, w (g * el i j hne s) = w g) (h0 : w (dg fun j => ϖ ^ L j) ≠ 0) : L j ≤ L i := by
  have hlt : i < j := Fin.lt_def.mpr (by omega)
  have key := (GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.dif_iff hb hd hU ((ϖ ^ (L i - L j) : (v.adicCompletion k)ˣ) : v.adicCompletion k)).1 fun x hx => by
    have e1 := inv x hx (dg fun j => ϖ ^ L j)
    have e2 : (dg fun j => ϖ ^ L j) * el i j hne x = ((dg fun j => ϖ ^ L j) * el i j hne x * (dg fun j => ϖ ^ L j)⁻¹) * dg fun j => ϖ ^ L j := by group
    rw [e2, hW _ _ (unipotent_diagonal_conj₂ _ (unipotent_elementary i j hlt x)), superdiagonal_diagonal_conj_elementary _ i j hij] at e1
    have e3 : ((ϖ ^ (L i - L j) : (v.adicCompletion k)ˣ) : v.adicCompletion k) * x = ((ϖ ^ L i : (v.adicCompletion k)ˣ) : v.adicCompletion k) * x * (((ϖ ^ L j)⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) := by
      rw [_root_.zpow_sub, Units.val_mul]; ring
    rw [e3]
    exact mul_right_cancel₀ h0 (by rw [e1, one_mul])
  rw [nz hb hϖ] at key
  by_contra h
  have : 1 < q v ^ (-(L i - L j)) := one_lt_zpow₀ (q_gt v) (by omega)
  linarith
