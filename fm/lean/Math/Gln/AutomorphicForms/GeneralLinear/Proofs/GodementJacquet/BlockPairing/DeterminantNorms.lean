import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.FirstBlockHecke
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.LocalIwasawaRule
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.KernelIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.InverseTranspose
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section mat
variable {R : Type} [CommRing R] {n : ℕ}
theorem transposeInv_one₃ : transposeInverse₃ (1 : GL (Fin n) R) = 1 := Units.ext (by simp [transposeInverse₃])
theorem tinv_inv_eq_inv_tinv (x : GL (Fin n) R) : transposeInverse₃ x⁻¹ = (transposeInverse₃ x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_mul₇, inv_mul_cancel, transposeInv_one₃]
theorem tinv_inv_dia_eq_dia (p : ℕ) (t : Rˣ) : transposeInverse₃ (blockScalarDiagonal p t : GL (Fin n) R)⁻¹ = blockScalarDiagonal p t := by
  apply Units.ext
  show (blockScalarDiagonal p t : GL (Fin n) R).valᵀ = (blockScalarDiagonal p t).val
  simp [blockScalarDiagonal, Matrix.diagonal_transpose]
end mat

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i l : ℕ}

theorem blockDiag_mem_maximalCompact_of_mem (hbl : AllBlockMatrixIdentities) {a : GL (Fin i) (v.adicCompletion k)} (ha : a ∈ KO v i) {d : GL (Fin l) (v.adicCompletion k)} (hd : d ∈ KO v l) :
    bl a d ∈ KO v (i + l) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨d', rfl⟩ := hd
  exact ⟨bl a' d', ((hbl _ i l).map _ a' d').1 _⟩

theorem finitePlaceEmbedding_blockDiag_one (hbl : AllBlockMatrixIdentities) (a : GL (Fin i) (v.adicCompletion k)) :
    (finitePlaceEmbedding v (bl a (1 : GL (Fin l) _)) : G k (i + l)) = bl (finitePlaceEmbedding v a : G k i) 1 := by
  have h := (((hbl (v.adicCompletion k) i l).map (Ad k) a 1).2
    { toFun := fun x => (0, RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) v x)
      map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
      map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
      map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
        refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }).1
  rw [show (1 : G k l) = finitePlaceEmbedding v 1 from (map_one _).symm]
  exact h

theorem out_dec {n : ℕ} (t : GL (Fin n) (v.adicCompletion k)) (h : GL (Fin n) (v.adicCompletion k) ⧸ KO v n)
    (hh : h ∈ MulAction.orbit (KO v n) (t : _ ⧸ KO v n)) : ∃ κ ∈ KO v n, ∃ κ' ∈ KO v n, h.out = κ * t * κ' := by
  obtain ⟨κ, rfl⟩ := hh
  have h1 : ((κ • (t : _ ⧸ KO v n)).out : _ ⧸ KO v n) = ((κ.1 * t : GL (Fin n) _) : _ ⧸ KO v n) := by
    rw [QuotientGroup.out_eq']; rfl
  rw [QuotientGroup.eq] at h1
  refine ⟨κ.1, κ.2, _, inv_mem h1, ?_⟩
  group

theorem norm_det_of_mem_maximalCompact₂ (hb : AdeleComponentProperties k) {n : ℕ} (κ : GL (Fin n) (v.adicCompletion k)) (h : κ ∈ KO v n) :
    ‖(GeneralLinearGroup.det κ).val‖ = 1 := by
  have := ((hb.nrm v _).2.1 0).1 (GeneralLinearForms.Proofs₂.L_c69.valuation_det_integralGL hb v κ h)
  rw [this]; simp

theorem norm_det_dia_eq_inv_pow (hb : AdeleComponentProperties k) {n p : ℕ} (hp : p ≤ n) (ϖ : (v.adicCompletion k)ˣ) (h : Unif v ϖ) :
    ‖(GeneralLinearGroup.det (blockScalarDiagonal p ϖ : GL (Fin n) _)).val‖ = (q v)⁻¹ ^ p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  show ‖(diagonal fun a : Fin n => if a.val < p then ϖ.val else 1).det‖ = _
  rw [Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, norm_pow,
    GeneralLinearForms.Proofs₂.JacquetShalikaLocalTerms.norm_unif hb v ϖ h, Fin.card_filter_val_lt, min_eq_right hp]

end GeneralLinearForms.GodementJacquet.PairingHeckeTranslates
