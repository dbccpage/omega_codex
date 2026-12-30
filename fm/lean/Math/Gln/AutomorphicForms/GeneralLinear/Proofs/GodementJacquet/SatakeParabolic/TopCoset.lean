import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SatakeParabolic.CosetCovering

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SatakeParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

def top (n a : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => n ≤ x.val + a
def I0 (i l a b : ℕ) : Finset (Fin (i + l)) := Finset.univ.filter fun x => (i ≤ x.val + a ∧ x.val < i) ∨ i + l ≤ x.val + b

theorem p1_I0 {i l a b : ℕ} (hb : b ≤ l) : p1 (I0 i l a b) = top i a := by
  ext s
  have := s.isLt
  simp only [p1, I0, top, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd]
  omega

theorem p2_I0 {i l a b : ℕ} : p2 (I0 i l a b) = top l b := by
  ext s
  simp only [p2, I0, top, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd]
  omega

theorem card_Ico {n lo hi : ℕ} (h : hi ≤ n) : (Finset.univ.filter fun x : Fin n => lo ≤ x.val ∧ x.val < hi).card = hi - lo := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩

theorem card_top {n a : ℕ} (ha : a ≤ n) : (top n a).card = a := by
  have : top n a = Finset.univ.filter fun x : Fin n => n - a ≤ x.val ∧ x.val < n := by
    ext x
    have := x.isLt
    simp only [top, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [this, card_Ico le_rfl]; omega

theorem card_I0 {i l a b : ℕ} (ha : a ≤ i) (hb : b ≤ l) : (I0 i l a b).card = a + b := by
  rw [← card_parts, p1_I0 hb, p2_I0, card_top ha, card_top hb]

theorem inv_I0 {i l a b : ℕ} (ha : a ≤ i) (hb : b ≤ l) :
    (Finset.univ.filter fun x : Fin (i + l) × Fin (i + l) => x.1 < x.2 ∧ x.1 ∈ I0 i l a b ∧ x.2 ∉ I0 i l a b).card = a * (l - b) := by
  have : (Finset.univ.filter fun x : Fin (i + l) × Fin (i + l) => x.1 < x.2 ∧ x.1 ∈ I0 i l a b ∧ x.2 ∉ I0 i l a b) =
      (Finset.univ.filter fun x : Fin (i + l) => i - a ≤ x.val ∧ x.val < i) ×ˢ
        (Finset.univ.filter fun x : Fin (i + l) => i ≤ x.val ∧ x.val < i + l - b) := by
    ext ⟨s, t⟩
    have := s.isLt
    have := t.isLt
    simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Fin.lt_def]
    omega
  rw [this, Finset.card_product, card_Ico (by omega), card_Ico (by omega)]
  congr 1 <;> omega

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n i l : ℕ}

theorem conj_top (hb : ConverseTheoremPreliminaries.St_base) (hq : 1 < q v) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (a : ℕ) {u : GL (Fin n) (v.adicCompletion k)}
    (hu : Uni u) (huK : u ∈ KO v n) :
    ((u * dI ϖ (top n a) : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n) = ((dI ϖ (top n a) : GL (Fin n) _) : _ ⧸ KO v n) := by
  have hp : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := (((hb.bas k).nrm v ϖ.val).2.1 1).1 hϖ
  have hq0 : 0 < q v := by linarith
  have h0 : 0 < ‖ϖ.val‖ := by rw [hp]; positivity
  have h1 : ‖ϖ.val‖ ≤ 1 := by
    rw [hp, _root_.zpow_neg, zpow_one]; exact inv_le_one_of_one_le₀ hq.le
  have hl : Antitone fun j : Fin n => (-(if j ∈ top n a then 1 else 0) : ℤ) := by
    intro x y hxy
    have hxy' : x.val ≤ y.val := hxy
    simp only [top, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | simp
  have := GeneralLinearForms.Proofs₂.LocalSphericalUniqueness.conj_unipotent_mem_integralGL_of_antitone h0 h1 (hb.cmp k n) (GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main _ n) _ hl u huK hu
  rw [← dI_inv_eq_dg, inv_inv] at this
  symm
  rw [QuotientGroup.eq, ← mul_assoc]
  exact this

end GeneralLinearForms.GodementJacquet.SatakeParabolic
