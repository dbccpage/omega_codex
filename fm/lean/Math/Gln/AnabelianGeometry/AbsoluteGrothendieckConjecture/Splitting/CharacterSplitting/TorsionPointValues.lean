import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.GroupElementValues

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (A : ChainFormData p)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas

theorem relation_at_point_mem_values (hA : A.Ok) (ζ : Fin A.h → ℂ_[p]) : A.ρz ζ ∈ A.SpanOfValuesAt ζ :=
  Submodule.subset_span ⟨A.ρ, hA.2.2.2.2.2.1, rfl⟩

theorem sh_r_unit (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : IsUnit (A.B.map (ev p ζ)).det := by
  have e : A.B.map (ev p ζ) = (torsionEvalHom hζ).mapMatrix A.B := by
    ext i j; simp [torsionEvalHom_apply]
  rw [e, ← RingHom.map_det]
  exact hA.2.1.map _

theorem sh_r_inj (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    Function.Injective (A.B.map (ev p ζ)).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (sh_r_unit A hA hζ))

theorem sh_r_perp {ζ : Fin A.h → ℂ_[p]} (v : Fin A.R → ℂ_[p]) :
    v ∈ A.orthogonalComplementAt ζ ↔ A.B.map (ev p ζ) *ᵥ v ∈ sh_ann (A.SpanOfValuesAt ζ⁻¹) := by
  rw [mem_orthogonalComplementAt, sh_mem_ann]
  exact forall₂_congr fun w _ => by rw [ChainFormData.bz, dotProduct_comm]

theorem sh_r_dim (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    finrank ℂ_[p] (A.orthogonalComplementAt ζ) + finrank ℂ_[p] (A.SpanOfValuesAt ζ⁻¹) = A.R := by
  let e := LinearEquiv.ofInjectiveEndo (A.B.map (ev p ζ)).mulVecLin (sh_r_inj A hA hζ)
  have hm : (A.orthogonalComplementAt ζ).map (e : _ →ₗ[ℂ_[p]] _) = sh_ann (A.SpanOfValuesAt ζ⁻¹) := by
    ext y
    obtain ⟨v, rfl⟩ := e.surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, sh_r_perp]
    rfl
  rw [← LinearEquiv.finrank_map_eq e, hm, sh_finrank_ann]

theorem sh_r_single {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (r : Fin A.R) :
    (fun t => ev p ζ ((Pi.single r 1 : A.P) t)) = Pi.single r 1 := by
  funext t
  rw [← torsionEvalHom_apply hζ]
  by_cases e : t = r
  · subst e; simp
  · simp [e]

theorem formMatrix_mulVec_relation_at_point (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    A.B.map (ev p ζ) *ᵥ A.ρz ζ = A.dz ζ⁻¹ := by
  funext r
  have h1 := congrArg (ev p ζ) (hA.2.2.1 (Pi.single r 1))
  rw [ap_ev_b A hζ, ap_ev_inv hζ, ap_ev_d A (ap_tor_inv hζ), sh_r_single A (ap_tor_inv hζ), ChainFormData.bz] at h1
  simp only [single_dotProduct, dotProduct_single, one_mul, mul_one] at h1
  exact h1

theorem relation_inv_vecMul_formMatrix_eq_neg_boundary (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    A.ρz ζ⁻¹ ᵥ* A.B.map (ev p ζ) = -A.dz ζ := by
  funext r
  have h1 := congrArg (torsionEvalHom hζ) (hA.2.2.2.1 (Pi.single r 1))
  rw [map_neg, torsionEvalHom_apply, torsionEvalHom_apply, ap_ev_b A hζ, ap_ev_d A hζ, sh_r_single A hζ, ChainFormData.bz,
    Matrix.dotProduct_mulVec] at h1
  simp only [dotProduct_single, mul_one] at h1
  exact h1

theorem boundary_mem_annihilator_sup_orthogonalComplementAt (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : A.dz ζ ∈ sh_ann (A.SpanOfValuesAt ζ ⊔ A.orthogonalComplementAt ζ) := by
  rw [sh_ann_sup, Submodule.mem_inf, sh_mem_ann, sh_mem_ann]
  refine ⟨fun z hz => ?_, fun v hv => ?_⟩
  · induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      rw [← ap_ev_d A hζ, hA.2.2.2.2.2.2 z hz, ← torsionEvalHom_apply hζ, map_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  · have := (mem_orthogonalComplementAt A).1 hv _ (relation_at_point_mem_values A hA ζ⁻¹)
    rw [ChainFormData.bz, Matrix.dotProduct_mulVec, relation_inv_vecMul_formMatrix_eq_neg_boundary A hA hζ, neg_dotProduct, neg_eq_zero] at this
    exact this

theorem sh_r_rho_d (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : A.ρz ζ = 0 ↔ A.dz ζ = 0 := by
  rw [boundary_at_point_eq_zero_iff A hA hζ, ← inv_eq_one, ← boundary_at_point_eq_zero_iff A hA (ap_tor_inv hζ), ← formMatrix_mulVec_relation_at_point A hA hζ]
  exact ⟨fun e => by rw [e, Matrix.mulVec_zero], fun e => sh_r_inj A hA hζ (by rw [e, Matrix.mulVec_zero])⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
