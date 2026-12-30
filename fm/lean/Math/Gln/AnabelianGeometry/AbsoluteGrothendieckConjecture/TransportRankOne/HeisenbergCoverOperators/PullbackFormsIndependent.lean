import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.PullbackFormsWeight

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem latticeMap_surjective {X : Ctx p} (M : Mod X) (a : M.B) : ∃ w ∈ M.V, M.ab w = a :=
  M.ex.2.2.choose_spec.choose_spec.choose_spec.choose_spec.1.2.2.2.1 a

theorem form_lin_c {h n : ℕ} (g : Fin n → ℂ_[p]) (c : Fin n → Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (∑ j, g j • c j) a = ∑ j, g j * form (c j) a := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem pullbackFormCoords_ind {X : Ctx p} {M M' : Mod X} (z : Pt M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) :
    LinearIndependent ℂ_[p] (fun j => pullbackFormCoords π (z.c j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ a', ∑ j, g j * form (z.c j) (π a') = 0 := by
    intro a'
    have := congrArg (fun c => form c a') hg
    simp only [form_lin_c, form_pullbackFormCoords] at this
    rw [this]
    simp [form]
  have hq : GaussFieldAbelConverse.zc p ((p ^ k' : ℕ) : ℤ_[p]) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h2 : ∀ a : M.B, ∑ j, g j * form (z.c j) a = 0 := by
    intro a
    obtain ⟨w, hw, hwa⟩ := latticeMap_surjective M (((p ^ k' : ℕ) : ℤ_[p]) • a)
    have hw' : w ∈ M'.V := (hV w).2 ⟨hw, fun i => by
      rw [hwa, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
      exact dvd_mul_right _ _⟩
    have h3 := h1 (M'.ab w)
    rw [← hπ w hw', hwa] at h3
    simp only [form_smul_lattice] at h3
    have h4 : GaussFieldAbelConverse.zc p ((p ^ k' : ℕ) : ℤ_[p]) * ∑ j, g j * form (z.c j) a = 0 := by
      rw [Finset.mul_sum, ← h3]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.1 h4).resolve_left hq
  have h5 : ∑ j, g j • z.c j = 0 := by
    funext i
    have := h2 (Pi.single i 1)
    simp only [form_single_one₂] at this
    simpa [Finset.sum_apply] using this
  exact Fintype.linearIndependent_iff.1 z.c_ind g h5

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
