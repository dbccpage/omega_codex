import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part02

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.IteratedConstantTerm₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (blk_apply uni_apply blk_add blk_cross uni_add uni_qs map_uni cont_uni cont_blk)

variable {A : Type} [CommRing A] {i l i' : ℕ}

def f0 (h : i' ≤ i) (q : Blk (i + l) i') : Blk i i' ⊕ Blk (i + l) i :=
  if hc : q.1.2.val < i then Sum.inl ⟨(⟨q.1.1.val, lt_of_lt_of_le q.2.1 h⟩, ⟨q.1.2.val, hc⟩), q.2.1, q.2.2⟩
  else Sum.inr ⟨q.1, lt_of_lt_of_le q.2.1 h, not_lt.1 hc⟩

def g0 : Blk i i' ⊕ Blk (i + l) i → Fin (i + l) × Fin (i + l)
  | Sum.inl r => (⟨r.1.1.val, by have := r.1.1.isLt; omega⟩, ⟨r.1.2.val, by have := r.1.2.isLt; omega⟩)
  | Sum.inr p => p.1

theorem g0_f0 (h : i' ≤ i) (q : Blk (i + l) i') : g0 (f0 h q) = q.1 := by
  unfold f0
  split_ifs
  · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  · rfl

theorem f0_inj (h : i' ≤ i) : Function.Injective (f0 (l := l) h) := by
  intro q q' e
  apply Subtype.ext
  rw [← g0_f0 h q, ← g0_f0 h q', e]

def nestedBlockEntries (h : i' ≤ i) (y : Blk i i' → A) (x : Blk (i + l) i → A) : Blk (i + l) i' → A := Sum.elim y x ∘ f0 h

def qq (i' : ℕ) (x : Blk (i + l) i → A) : Blk (i + l) i → A := fun p => if p.1.1.val < i' then 0 else x p

def ss (h : i' ≤ i) (y : Blk i i' → A) (x : Blk (i + l) i → A) : Blk (i + l) i → A :=
  fun p => (blk (nestedBlockEntries h y 0) * blk (qq i' x) : Matrix (Fin (i + l)) (Fin (i + l)) A) p.1.1 p.1.2

theorem block_mul_block_eq_zero_extension_mul (h : i' ≤ i) (y : Blk i i' → A) (x x' : Blk (i + l) i → A) :
    blk (nestedBlockEntries h y x) * blk (qq i' x') = blk (nestedBlockEntries h y 0) * blk (qq i' x') := by
  ext a b
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.val < i
  · congr 1
    simp only [blk_apply, nestedBlockEntries, f0, Function.comp_apply]
    split_ifs <;> simp_all
  · have : blk (qq i' x') c b = 0 := by rw [blk_apply, dif_neg (by omega)]
    rw [this, mul_zero, mul_zero]

theorem blk_ss_eq_mul (h : i' ≤ i) (y : Blk i i' → A) (x : Blk (i + l) i → A) :
    blk (ss h y x) = blk (nestedBlockEntries h y 0) * blk (qq i' x) := by
  ext a b
  rw [blk_apply]
  split_ifs with hab
  · rfl
  · symm
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases ha : a.val < i'
    · have hb : b.val < i := by omega
      have : blk (qq i' x) c b = 0 := by rw [blk_apply, dif_neg (by omega)]
      rw [this, mul_zero]
    · have : blk (nestedBlockEntries h y 0) a c = 0 := by rw [blk_apply, dif_neg (by omega)]
      rw [this, zero_mul]

theorem sum_blk (h : i' ≤ i) (y : Blk i i' → A) (x : Blk (i + l) i → A) :
    blk (nestedBlockEntries h y x) + blk (qq i' x) = blk x + blk (nestedBlockEntries h y 0) := by
  ext a b
  simp only [Matrix.add_apply, blk_apply, nestedBlockEntries, qq, f0, Function.comp_apply]
  split_ifs <;> simp_all <;> omega

theorem blockDiag_unipotent_one_val (h : i' ≤ i) (y : Blk i i' → A) :
    (bl (uni y) (1 : GL (Fin l) A)).val = 1 + blk (nestedBlockEntries h y 0) := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [bl, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  · simp only [fromBlocks_apply₁₁, uni_apply, Matrix.add_apply, blk_apply, nestedBlockEntries, f0, Function.comp_apply,
      finSumFinEquiv_apply_left, Fin.val_castAdd, Matrix.one_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> (have := a.isLt; have := b.isLt; omega)
  · simp only [fromBlocks_apply₁₂, Matrix.add_apply, blk_apply, nestedBlockEntries, f0, Function.comp_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Matrix.one_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · simp only [fromBlocks_apply₂₁, Matrix.add_apply, blk_apply, nestedBlockEntries, f0, Function.comp_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Matrix.one_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · simp only [fromBlocks_apply₂₂, Matrix.add_apply, blk_apply, nestedBlockEntries, f0, Function.comp_apply,
      finSumFinEquiv_apply_right, Fin.val_natAdd, Matrix.one_apply, Units.val_one]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem key (h : i' ≤ i) (y : Blk i i' → A) (x : Blk (i + l) i → A) :
    uni (x + ss h y x) * bl (uni y) (1 : GL (Fin l) A) = uni (nestedBlockEntries h y x) * uni (qq i' x) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, blockDiag_unipotent_one_val h]
  show (1 + blk (x + ss h y x)) * (1 + blk (nestedBlockEntries h y 0)) = (1 + blk (nestedBlockEntries h y x)) * (1 + blk (qq i' x))
  have e1 : blk x * blk (nestedBlockEntries h y 0) = 0 := blk_cross h _ _
  have e2 : blk (ss h y x) * blk (nestedBlockEntries h y 0) = 0 := blk_cross h _ _
  have e3 : blk (nestedBlockEntries h y x) * blk (qq i' x) = blk (ss h y x) := (block_mul_block_eq_zero_extension_mul h y x x).trans (blk_ss_eq_mul h y x).symm
  have e4 := sum_blk h y x
  rw [blk_add]
  calc (1 + (blk x + blk (ss h y x))) * (1 + blk (nestedBlockEntries h y 0))
      = 1 + (blk x + blk (nestedBlockEntries h y 0)) + blk (ss h y x) + (blk x * blk (nestedBlockEntries h y 0) + blk (ss h y x) * blk (nestedBlockEntries h y 0)) := by
        noncomm_ring
    _ = 1 + (blk (nestedBlockEntries h y x) + blk (qq i' x)) + blk (nestedBlockEntries h y x) * blk (qq i' x) := by rw [e1, e2, e3, e4]; abel
    _ = (1 + blk (nestedBlockEntries h y x)) * (1 + blk (qq i' x)) := by noncomm_ring

end GeneralLinearForms.GodementJacquet.IteratedConstantTerm₂
