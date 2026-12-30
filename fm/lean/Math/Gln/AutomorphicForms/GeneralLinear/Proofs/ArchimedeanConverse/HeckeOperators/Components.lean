import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem localComponent_blockEmbed (u : Pl k) (h : G k m) : gv u (up m.le_succ h) = up m.le_succ (gv u h) := ((GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main (Ad k) (m + 1)).map _ (pv u)).2.1 m m.le_succ h
theorem archComponent_blockEmbed (h : G k m) : glInfiniteComponent (up m.le_succ h) = up m.le_succ (glInfiniteComponent h) := ((GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main (Ad k) (m + 1)).map _ pinf).2.1 m m.le_succ h

theorem main : AdelicAnalysis.St_cmp → GluingEqualityOnSubset := by
  intro hcmp k _ _ m T M A B hG y hy
  have C := hcmp k (m + 1)
  have C' := hcmp k m
  let f : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k) := fun u =>
    if h : u ∉ T ∧ gv u y ∉ KO u (m + 1) then (hy u h.1).choose else 1
  have hf : ∀ u ∉ T, (up m.le_succ (f u))⁻¹ * gv u y ∈ KO u (m + 1) := by
    intro u hu
    by_cases hK : gv u y ∈ KO u (m + 1)
    · have : f u = 1 := by simp only [f]; rw [dif_neg]; exact fun h => h.2 hK
      rw [this, map_one, inv_one, one_mul]; exact hK
    · have : f u = (hy u hu).choose := by simp only [f]; rw [dif_pos ⟨hu, hK⟩]
      rw [this]; exact (hy u hu).choose_spec
  obtain ⟨h, h1, h2⟩ := C'.ex 1 f ((C.ae y).mono fun u hu => by
    have : f u = 1 := by simp only [f]; rw [dif_neg]; exact fun h => h.2 hu
    rw [this]; exact one_mem _)
  set κ : G k (m + 1) := (up m.le_succ h * jE (glInfiniteComponent y))⁻¹ * y with hκ
  have hy' : y = up m.le_succ h * jE (glInfiniteComponent y) * κ := by rw [hκ]; group
  have k1 : glInfiniteComponent κ = 1 := by
    rw [hκ, map_mul, map_inv, map_mul, archComponent_blockEmbed, h1, map_one, one_mul, (C.jE _).1, inv_mul_cancel]
  have k2 : ∀ u ∉ T, gv u κ ∈ KO u (m + 1) := fun u hu => by
    rw [hκ, map_mul, map_inv, map_mul, localComponent_blockEmbed, h2, (C.jE _).2 u, mul_one]
    exact hf u hu
  rw [hy', hG.fxA κ _ k1 k2, hG.fxB κ _ k1 k2]
  exact hG.eq h (glInfiniteComponent y)

end GeneralLinearForms.Proofs₂.HeckeOperatorComponents
