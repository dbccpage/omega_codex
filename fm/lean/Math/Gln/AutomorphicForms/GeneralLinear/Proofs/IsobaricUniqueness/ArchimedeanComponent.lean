import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain RamanujanSelberg Complex
open NumberField.InfinitePlace.Completion
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricArchimedeanComponent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

section
variable {k : Type} [Field k] [NumberField k] (w : InfinitePlace k)

def cw (x : (Ad k)ˣ) : ℂ := extensionEmbedding w ((x : Ad k).1 w)

theorem archimedeanComponent_mul₂ (x y : (Ad k)ˣ) : cw w (x * y) = cw w x * cw w y := by
  unfold cw
  rw [← map_mul]; rfl

theorem archimedeanComponent_one : cw w 1 = 1 := by
  unfold cw
  rw [← map_one (extensionEmbedding w)]; rfl

theorem archimedeanComponent_ne_zero (x : (Ad k)ˣ) : cw w x ≠ 0 := by
  intro h
  have := archimedeanComponent_mul₂ w x x⁻¹
  rw [mul_inv_cancel, archimedeanComponent_one, h, zero_mul] at this
  exact one_ne_zero this

theorem continuous_archimedeanComponent : Continuous (cw w) := by
  unfold cw
  exact (isometry_extensionEmbedding w).continuous.comp
    ((continuous_apply w).comp (continuous_fst.comp Units.continuous_val))

theorem cw_principal_eq_embedding (γ : k) (x : (Ad k)ˣ) (hx : (x : Ad k) = algebraMap k (Ad k) γ) : cw w x = w.embedding γ := by
  unfold cw
  rw [hx]
  simp

theorem archimedeanComponent_det_finiteEmbedding (v : Pl k) (h : GL (Fin 1) (v.adicCompletion k)) :
    cw w (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1)) = 1 := by
  unfold cw
  simp [finitePlaceEmbedding, emb, Matrix.det_unique]
  rw [← map_one (extensionEmbedding w)]
  congr 1
  show (1 : InfiniteAdeleRing k) w + ((0 : InfiniteAdeleRing k) w - (0 : InfiniteAdeleRing k) w) = 1
  simp
  rfl
end

end GeneralLinearForms.Proofs₂.IsobaricArchimedeanComponent
