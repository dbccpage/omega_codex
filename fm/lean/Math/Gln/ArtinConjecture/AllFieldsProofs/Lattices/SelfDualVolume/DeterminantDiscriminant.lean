import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.VolumeConstantIntegral
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.HaarCosetSums
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X
open scoped Classical
namespace ArtinAllFieldsLemmas.SelfDualVolumeWittUnit
variable {E K n : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Fintype n] [DecidableEq n]
  (B : MatrixCoordinates₂.Bases E K n 1)

def bK : Module.Basis n E K := B.b.map Matrix.uniqueLinearEquiv
def dK : Module.Basis n E K := B.d.map Matrix.uniqueLinearEquiv

set_option linter.unusedSectionVars false
theorem fieldBasis_apply₂ (i : n) : bK B i = B.b i 0 0 := rfl
theorem dualFieldBasis_apply (i : n) : dK B i = B.d i 0 0 := rfl

theorem trace_one (x : SquareMatrix₂ 1 K) : x.trace = x 0 0 := by simp [Matrix.trace]

theorem traceDual_eq_dK : ⇑(bK B).traceDual = dK B := by
  rw [Module.Basis.traceDual_eq_iff]
  intro i j
  have h := B.dual i j
  rw [trace_one, Matrix.mul_apply, Fin.sum_univ_one] at h
  rw [Algebra.traceForm_apply, dualFieldBasis_apply, fieldBasis_apply₂, h]
  exact if_congr eq_comm rfl rfl

theorem disc_eq : B.disc = Algebra.discr E (bK B) := by
  rw [Algebra.discr_def]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  show Algebra.trace E K (B.b i * B.b j).trace = Algebra.trace E K (bK B i * bK B j)
  rw [trace_one, Matrix.mul_apply, Fin.sum_univ_one]
  rfl

theorem discr_dualBasis_mul_discr_basis : Algebra.discr E (dK B) * Algebra.discr E (bK B) = 1 := by
  have h1 := ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.discr_eq (dK B) (bK B)
  have hb : (bK B).traceDual = dK B := Module.Basis.eq_of_apply_eq (congrFun (traceDual_eq_dK B))
  have h2 := ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.det_dual (bK B)
  rw [hb] at h2
  rw [h2] at h1
  have ne : Algebra.discr E (bK B) ≠ 0 := Algebra.discr_not_zero_of_basis E (bK B)
  apply mul_left_cancel₀ ne
  linear_combination -h1

theorem disc_ne : B.disc ≠ 0 := by rw [disc_eq]; exact Algebra.discr_not_zero_of_basis E (bK B)

theorem cA_sq_mul_disc {p : ℕ} [Fact p.Prime] (ιE : E →+* ℂ) (X : ArtinSoluble.Z.K.CMTypeData E p) (hΦ : X.Φ = {ιE}) :
    cA ιE B X ^ 2 * ιE B.disc = 1 := by
  let _ : Algebra E ℂ := ιE.toAlgebra
  let f : (K →ₐ[E] ℂ) ≃ ↥(Φ E ιE K) :=
    { toFun := fun s => ⟨s.toRingHom, Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext s.commutes⟩⟩
      invFun := fun s => { s.1 with commutes' := fun x => RingHom.congr_fun (Finset.mem_filter.1 s.2).2 x }
      left_inv := fun s => AlgHom.ext fun _ => rfl
      right_inv := fun s => rfl }
  let t : X.Φ := ⟨ιE, by simp [hΦ]⟩
  have : Unique X.Φ := { default := t, uniq := fun a => Subtype.ext (Finset.mem_singleton.1 ((Finset.ext_iff.1 hΦ a.1).1 a.2)) }
  let q : n ≃ n × X.Φ := (Equiv.prodUnique n X.Φ).symm
  let _ : Unique (Fin 1 × Fin 1) := { default := (0, 0), uniq := fun _ => Subsingleton.elim _ _ }
  let r : TypeEmbeddingIndex E ιE K ≃ ↥(Φ E ιE K) := Equiv.prodUnique _ _
  have hc : Fintype.card n = Fintype.card (K →ₐ[E] ℂ) := by rw [AlgHom.card, ← Module.finrank_eq_card_basis (bK B)]
  have hN : Nonempty (n × X.Φ ≃ TypeEmbeddingIndex E ιE K) := ⟨q.symm.trans ((Fintype.equivOfCardEq hc).trans (f.trans r.symm))⟩
  let e : n ≃ (K →ₐ[E] ℂ) := q.trans (hN.some.trans (r.trans f.symm))
  have M : ((embeddingMatrix ιE B X).submatrix hN.some id).submatrix q q = (Algebra.embeddingsMatrixReindex E ℂ (bK B) e)ᵀ := by
    ext i j
    have hσ : ((f (e i) : ↥(Φ E ιE K)).1).comp (algebraMap E K) = (q j).2.1 := by
      rw [(Finset.mem_filter.1 (f (e i)).2).2]
      exact (Finset.mem_singleton.1 ((Finset.ext_iff.1 hΦ _).1 (q j).2.2)).symm
    have he : f (e i) = (hN.some (q i)).1 := by simp [e, r]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id, embeddingMatrix, Matrix.of_apply, ← he, if_pos hσ, Matrix.transpose_apply]
    simp only [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two E ℂ (bK B) e
  rw [← Matrix.det_transpose, ← M, Matrix.det_submatrix_equiv_self, ← disc_eq] at hd
  have hd' : ιE B.disc = ((embeddingMatrix ιE B X).submatrix hN.some id).det ^ 2 := hd
  rw [cA, dif_pos hN, inv_pow, ← hd']
  exact inv_mul_cancel₀ (fun h => disc_ne B (ιE.injective (h.trans ιE.map_zero.symm)))

end ArtinAllFieldsLemmas.SelfDualVolumeWittUnit
