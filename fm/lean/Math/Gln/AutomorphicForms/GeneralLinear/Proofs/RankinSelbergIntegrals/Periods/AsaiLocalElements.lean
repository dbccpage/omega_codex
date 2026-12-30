import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

theorem det_blockScalar_fin_one {A : Type} [CommRing A] (z : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) A) = z := by
  apply Units.ext; simp [blockScalarDiagonal]

section
variable {k' : Type} [Field k'] [NumberField k'] {n : ℕ}

theorem jFin_comm (hc : AdelicGLComponentProperties k' n) {w w' : Pl k'} (hne : w ≠ w')
    (g : GL (Fin n) (w.adicCompletion k')) (h : GL (Fin n) (w'.adicCompletion k')) :
    finitePlaceEmbedding w g * finitePlaceEmbedding w' h = finitePlaceEmbedding w' h * finitePlaceEmbedding w g := by
  apply hc.ext
  · simp only [map_mul, (hc.jF w g).1, (hc.jF w' h).1]
  · intro x
    simp only [map_mul]
    by_cases hx : x = w
    · subst hx
      rw [(hc.jF x g).2.1, (hc.jF w' h).2.2 x hne, mul_one, one_mul]
    · rw [(hc.jF w g).2.2 x hx]
      by_cases hx' : x = w'
      · subst hx'; rw [(hc.jF x h).2.1, mul_one, one_mul]
      · rw [(hc.jF w' h).2.2 x hx', one_mul]
end

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {n : ℕ}

theorem j_jFin (hM : St_mat) (hc : AdelicGLComponentProperties k' n) (hck : AdelicGLComponentProperties k n) (X : Ext k k') (hE : ExtensionEmbeddingProperties X (le_refl n))
    {v : Pl k} {w w' : Pl k'} (hne : w ≠ w') (hw : w.under (𝓞 k) = v) (hw' : w'.under (𝓞 k) = v)
    (hsp : ∀ x : Pl k', x.under (𝓞 k) = v → x = w ∨ x = w') (y : GL (Fin n) (v.adicCompletion k)) :
    X.j le_rfl (finitePlaceEmbedding v y) = finitePlaceEmbedding w (GeneralLinearGroup.map (X.loc w v hw) y) *
      finitePlaceEmbedding w' (GeneralLinearGroup.map (X.loc w' v hw') y) := by
  apply hc.ext
  · rw [hE.inf, (hck.jF v y).1, map_one, map_one, map_mul, (hc.jF w _).1, (hc.jF w' _).1, mul_one]
  · intro x
    rw [map_mul]
    by_cases hx : x = w
    · subst hx
      rw [hE.fin x v hw, (hck.jF v y).2.1, (hM _ n).reductionTheoryField1.1, (hc.jF x _).2.1, (hc.jF w' _).2.2 x hne, mul_one]
    · rw [(hc.jF w _).2.2 x hx, one_mul]
      by_cases hx' : x = w'
      · subst hx'
        rw [hE.fin x v hw', (hck.jF v y).2.1, (hM _ n).reductionTheoryField1.1, (hc.jF x _).2.1]
      · have hu : x.under (𝓞 k) ≠ v := fun e => (hsp x e).elim hx hx'
        rw [hE.fin x (x.under (𝓞 k)) rfl, (hck.jF v y).2.2 _ hu, map_one, map_one, (hc.jF w' _).2.2 x hx']
end

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem det_jFin (hp : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility) (v : Pl k) (y : GL (Fin n) (v.adicCompletion k)) :
    GeneralLinearGroup.det (finitePlaceEmbedding v y : G k n) =
      GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det y)) : G k 1) := by
  have := congrArg GeneralLinearGroup.det ((hp k n v).2.1 y)
  rwa [det_blockScalar_fin_one] at this

theorem localComponent_det₅ (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = (GeneralLinearGroup.det (gv v g)).val := by
  simp only [gv, GeneralLinearGroup.map_det]; rfl

theorem archComponent_det₂ (g : G k n) : pinf (GeneralLinearGroup.det g).val = (GeneralLinearGroup.det (glInfiniteComponent g)).val := by
  simp only [glInfiniteComponent, GeneralLinearGroup.map_det]; rfl

theorem ln_det_jFin_dia_eq_neg_mul_log (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) (v : Pl k) (t : (v.adicCompletion k)ˣ) (j : ℤ)
    (ht : Valued.v t.val = WithZero.exp (-j)) :
    ln (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1)) = -j * Real.log (q v) := by
  unfold ln
  rw [archComponent_det₂, (hc.jF v _).1, map_one, Units.val_one, map_one, one_mul]
  rw [finprod_eq_single _ v]
  · rw [localComponent_det₅, (hc.jF v _).2.1, det_blockScalar_fin_one, ((hb.nrm v t.val).2.1 j).1 ht, Real.log_zpow]; push_cast; ring
  · intro x hx
    rw [localComponent_det₅, (hc.jF v _).2.2 x hx, map_one, Units.val_one, norm_one]
end

end GeneralLinearForms.Proofs₂.AsaiPeriod
