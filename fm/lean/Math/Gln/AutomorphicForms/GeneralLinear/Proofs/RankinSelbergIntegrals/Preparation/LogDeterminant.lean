import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogNormDetContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k]

def F (m : ℕ) (A : Matrix (Fin m) (Fin m) (EE k)) : ℝ := Real.log (mixedEmbedding.norm A.det)

theorem F_cont (m : ℕ) : ContinuousAt (F (k := k) m) 1 := by
  have h1 : mixedEmbedding.norm ((1 : Matrix (Fin m) (Fin m) (EE k)).det) ≠ 0 := by
    rw [Matrix.det_one, map_one]; exact one_ne_zero
  have hc : Continuous (fun A : Matrix (Fin m) (Fin m) (EE k) => mixedEmbedding.norm A.det) :=
    (mixedEmbedding.continuous_norm k).comp (continuous_id.matrix_det)
  unfold F
  exact (Real.continuousAt_log h1).comp (f := fun A : Matrix (Fin m) (Fin m) (EE k) => mixedEmbedding.norm A.det) hc.continuousAt

theorem F_one (m : ℕ) : F (k := k) m 1 = 0 := by
  simp [F]

theorem norm_det_one (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (m : ℕ) (v : Pl k) (g : GL (Fin m) (v.adicCompletion k))
    (hg : g ∈ KO v m) : ‖(g.val).det‖ = 1 := by
  obtain ⟨h, rfl⟩ := hg
  have hu : IsUnit ((h.val).det) := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  have hv := (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).mp hu
  have hd : ((GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype h).val).det = ((h.val).det : v.adicCompletion k) := by
    exact (RingHom.map_det (v.adicCompletionIntegers k).subtype h.val).symm
  rw [hd]
  have := ((hb.nrm v ((h.val).det : v.adicCompletion k)).2.1 0).mp (by simpa using hv)
  simpa using this

theorem logNormDet_eq_of_integral (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (m : ℕ) (σ : G k m) (hσ : ∀ v, gv v σ ∈ KO v m) :
    lnd σ = F m (glInfiniteComponent σ).val := by
  have hfin : (∏ᶠ v, ‖pv v (GeneralLinearGroup.det σ).val‖) = 1 := by
    have : ∀ v : Pl k, ‖pv v (GeneralLinearGroup.det σ).val‖ = 1 := by
      intro v
      have h := norm_det_one hb m v (gv v σ) (hσ v)
      rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; exact h
    exact (finprod_congr this).trans finprod_one
  have hinf : pinf (GeneralLinearGroup.det σ).val = ((glInfiniteComponent σ).val).det := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact RingHom.map_det pinf σ.val
  rw [lnd, ln, hfin, mul_one, hinf]; rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.ReductionTheoryDef3 → RankinSelbergIntegrals.LogDetSmallNearIdentity := by
  intro hb _ _ _ k _ _ m δ hδ
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp (F_cont (k := k) m) δ hδ
  refine ⟨ε / 2, half_pos hε, fun S M σ hσ => ?_⟩
  rw [logNormDet_eq_of_integral (hb k) m σ (fun v => (hσ.2.2 v).1)]
  have h2 := h (x := (glInfiniteComponent σ).val) (by rw [dist_eq_norm]; linarith [hσ.1])
  rw [F_one, Real.dist_eq, sub_zero] at h2
  exact h2.le

end GeneralLinearForms.Proofs₂.LogNormDetContinuity
