import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ChangeOfRing

open NumberField IsDedekindDomain Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalTestFunctionComplements
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

theorem perm_inv {R : Type} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : GL (Fin n) R)
    (h : g.val = σ.permMatrix R) : g.inv = (σ⁻¹).permMatrix R := by
  have e : σ.permMatrix R * (σ⁻¹).permMatrix R = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  calc g.inv = g.inv * (g.val * (σ⁻¹).permMatrix R) := by rw [h, e, Matrix.mul_one]
    _ = (σ⁻¹).permMatrix R := by rw [← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]

theorem perm_entry {R : Type} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    σ.permMatrix R a b = 0 ∨ σ.permMatrix R a b = 1 := by
  unfold Equiv.Perm.permMatrix; rw [PEquiv.toMatrix_apply]; split_ifs <;> simp

theorem real_part (hw : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (hR : St_lcR) : Lc2 OO := by
  have mem : ∀ n (o : GL (Fin n) ℝ), o ∈ OO n ↔ transposeInverse₃ o = o := hR.1
  refine ⟨fun n t ht => (mem n _).2 ?_, fun n σ g hg => (mem n _).2 ?_, fun n κ hκ => (mem _ _).2 ?_, ⟨2, by norm_num⟩⟩
  · apply Units.ext
    have e : ∀ i, ((t i)⁻¹ : ℝˣ).val = (t i).val := fun i => by
      have h1 : |(t i).val| = 1 := by simpa [Real.norm_eq_abs] using ht i
      have h2 : (t i).val * (t i).val = 1 := by
        rcases (abs_eq zero_le_one).1 h1 with h | h <;> rw [h] <;> norm_num
      rw [Units.val_inv_eq_inv_val]; exact inv_eq_of_mul_eq_one_right h2
    show (diagonal fun i => ((t i)⁻¹ : ℝˣ).val)ᵀ = diagonal fun i => (t i).val
    rw [diagonal_transpose]; simp only [e]
  · apply Units.ext
    show g.invᵀ = g.val
    rw [perm_inv σ g hg, Matrix.transpose_permMatrix, inv_inv, hg]
  · rw [(hw ℝ (n + 1)).2.2.2.2.1 n n.le_succ κ, (mem n κ).1 hκ]

variable {k : Type} [Field k] [NumberField k]

theorem mem_KO_iff_valued_le_one {v : Pl k} {n : ℕ} {g : GL (Fin n) (v.adicCompletion k)} :
    g ∈ KO v n ↔ ∀ a b, Valued.v (g.val a b) ≤ 1 ∧ Valued.v (g.inv a b) ≤ 1 :=
  ⟨by rintro ⟨h, rfl⟩ a b; exact ⟨(h.val a b).2, (h.inv a b).2⟩, fun h =>
    have i := Matrix.map_injective (m := Fin n) (n := Fin n) (v.adicCompletionIntegers k).subtype_injective
    ⟨⟨of fun a b => ⟨_, (h a b).1⟩, of fun a b => ⟨_, (h a b).2⟩, i (Matrix.map_mul.trans (g.val_inv.trans (by simp))),
      i (Matrix.map_mul.trans (g.inv_val.trans (by simp)))⟩, rfl⟩⟩

theorem v_le {v : Pl k} {x : v.adicCompletion k} (h : ‖x‖ ≤ 1) : Valued.v x ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff.1 h

theorem v01 {v : Pl k} (x : v.adicCompletion k) (h : x = 0 ∨ x = 1) : Valued.v x ≤ 1 := by
  rcases h with h | h <;> simp [h]

theorem big (v : Pl k) : ∃ a : v.adicCompletion k, 1 < ‖a‖ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hl := (FinitePlace.norm_lt_one_iff_mem (K := k) (v := v) x).2 hx
  have hk : algebraMap (𝓞 k) k x ≠ 0 := by simpa using hx0
  have hy : FinitePlace.embedding v (algebraMap (𝓞 k) k x) ≠ 0 := fun e =>
    hk ((FinitePlace.embedding v).injective (e.trans (map_zero _).symm))
  refine ⟨(FinitePlace.embedding v (algebraMap (𝓞 k) k x))⁻¹, ?_⟩
  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hy)).2 hl

theorem finite_part (v : Pl k) : Lc2 (KO v) := by
  refine ⟨fun n t ht => mem_KO_iff_valued_le_one.2 fun a b => ?_, fun n σ g hg => mem_KO_iff_valued_le_one.2 fun a b => ?_, fun n κ hκ => ?_, big v⟩
  · have h1 : ∀ i, Valued.v (t i).val ≤ 1 := fun i => v_le (ht i).le
    have h2 : ∀ i, Valued.v ((t i)⁻¹ : (v.adicCompletion k)ˣ).val ≤ 1 := fun i =>
      v_le (by rw [Units.val_inv_eq_inv_val, norm_inv, ht i, inv_one])
    show Valued.v (diagonal (fun i => (t i).val) a b) ≤ 1 ∧
      Valued.v (diagonal (fun i => ((t i)⁻¹ : (v.adicCompletion k)ˣ).val) a b) ≤ 1
    by_cases e : a = b
    · subst e; simp only [diagonal_apply_eq]; exact ⟨h1 a, h2 a⟩
    · simp only [diagonal_apply_ne _ e, map_zero]; exact ⟨by simp, by simp⟩
  · rw [perm_inv σ g hg, hg]; exact ⟨v01 _ (perm_entry σ a b), v01 _ (perm_entry _ a b)⟩
  · obtain ⟨h, rfl⟩ := hκ
    exact ⟨up n.le_succ h, GeneralLinearForms.Proofs₂.MatrixChangeOfRing.map_up _ _ _⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_lcR → St_lc2 := fun _ hw hR =>
  ⟨real_part hw hR, fun _ _ _ v => finite_part v⟩

end GeneralLinearForms.GodementJacquet.LocalTestFunctionComplements
