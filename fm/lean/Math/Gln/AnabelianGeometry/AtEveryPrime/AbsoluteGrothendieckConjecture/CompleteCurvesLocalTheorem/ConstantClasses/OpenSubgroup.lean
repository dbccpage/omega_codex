import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OpenSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetStabiliser

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_subgroup_as_second_group_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab) (X1 : CtxAtEveryPrime p)
    (j : X1.F →* X.F) (hjc : Continuous j) (hji : Function.Injective j) (hjr : j.range = M.V) (hH : X1.H0 ≤ X.H0)
    (hρ : ∀ (τ1 : X1.H0) (τ : X.H0), (τ1 : padicInertiaSubgroup p) = τ → ∀ v, j (X1.ρ τ1 v) = X.ρ τ (j v))
    (f : X.F) (hf : ∀ w, w ∈ M.V ↔ f * w * f⁻¹ ∈ M.V) :
    ∃ (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (hle : G ≤ act.G) (hG1 : G ≤ X1.H0)
      (ψ : X1.F → X.F) (φ : X.F → X1.F), (∀ w, ψ w ∈ M.V) ∧ (∀ v w, ψ (v * w) = ψ v * ψ w) ∧ Continuous ψ ∧ ψ 1 = 1 ∧
      (∀ v ∈ M.V, ψ (φ v) = v) ∧ (∀ w, φ (ψ w) = w) ∧ (∀ v ∈ M.V, ∀ w ∈ M.V, φ (v * w) = φ v * φ w) ∧
      ContinuousOn φ M.V ∧ (∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ G → cosetCocycle₃AtEveryPrime X f τ ∈ M.V) ∧
      (∀ (τ : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ G), ∀ v ∈ M.V,
        X1.ρ ⟨τ, hG1 hτ⟩ (φ v) = φ (cosetCocycle₃AtEveryPrime X f τ * X.ρ τ v * (cosetCocycle₃AtEveryPrime X f τ)⁻¹)) ∧
      (∀ (σ : X1.H0) (_ : (σ : padicInertiaSubgroup p) ∈ G) (w : X1.F), M.ab (ψ (X1.ρ σ w)) = M.ab (X.ρ ⟨σ, hH σ.2⟩ (ψ w))) ∧
      Pair p X1.ρ ⊤ (W71.Ex.restrictToOpenSubgroup act G hG hle) fun w => M.ab (ψ w) := by
  let G : Subgroup (padicInertiaSubgroup p) := cosetStabilizerAtEveryPrime X M act hP f ⊓ X1.H0
  have hG : IsOpen (G : Set (padicInertiaSubgroup p)) := (isOpen_cosetStabilizer_atEveryPrime X M act hP f).inter X1.hyp.1.2.1
  have hle : G ≤ act.G := fun τ h => h.1.1
  have hjV : ∀ w, j w ∈ M.V := fun w => hjr ▸ ⟨w, rfl⟩
  let ψ : X1.F → X.F := fun w => f⁻¹ * j w * f
  have hψV : ∀ w, ψ w ∈ M.V := fun w => (hf _).2 (by simpa [ψ, mul_assoc] using hjV w)
  have hψm : ∀ v w, ψ (v * w) = ψ v * ψ w := fun v w => by simp [ψ, mul_assoc]
  have hψc : Continuous ψ := (continuous_const.mul hjc).mul continuous_const
  let φ : X.F → X1.F := fun v => Function.invFun j (f * v * f⁻¹)
  have hφ : ∀ v ∈ M.V, j (φ v) = f * v * f⁻¹ := fun v hv =>
    Function.invFun_eq (show _ ∈ j.range from hjr ▸ (hf v).1 hv)
  have hψφ : ∀ v ∈ M.V, ψ (φ v) = v := fun v hv => by simp [ψ, hφ v hv, mul_assoc]
  have hφψ : ∀ w, φ (ψ w) = w := fun w => hji (by rw [hφ _ (hψV w)]; simp [ψ, mul_assoc])
  have hφm : ∀ v ∈ M.V, ∀ w ∈ M.V, φ (v * w) = φ v * φ w := fun v hv w hw => hji (by
    rw [map_mul, hφ _ (mul_mem hv hw), hφ v hv, hφ w hw]; group)
  have hφc : ContinuousOn φ M.V := (hjc.isClosedEmbedding hji).isInducing.continuousOn_iff.mpr
    (((continuous_const.mul continuous_id).mul continuous_const).continuousOn.congr fun v hv => hφ v hv)
  have hu : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ G → cosetCocycle₃AtEveryPrime X f τ ∈ M.V := fun τ hτ => by
    rw [cosetCocycle_of_mem_atEveryPrime X f τ.2]; exact hτ.1.2.2
  have htw : ∀ (τ : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ G), ∀ v ∈ M.V,
      X1.ρ ⟨τ, hτ.2⟩ (φ v) = φ (cosetCocycle₃AtEveryPrime X f τ * X.ρ τ v * (cosetCocycle₃AtEveryPrime X f τ)⁻¹) := fun τ hτ v hv => hji (by
    rw [hρ ⟨τ, hτ.2⟩ τ rfl, hφ v hv, hφ _ (mul_mem (mul_mem (hu τ hτ) ((hP.2.1 τ (hle hτ) v).2 hv))
      (inv_mem (hu τ hτ))), cosetCocycle_of_mem_atEveryPrime X f τ.2, map_mul, map_mul, map_inv]
    group)
  have hab : ∀ (σ : X1.H0) (hσ : (σ : padicInertiaSubgroup p) ∈ G) (w : X1.F),
      M.ab (ψ (X1.ρ σ w)) = M.ab (X.ρ ⟨σ, hH σ.2⟩ (ψ w)) := fun σ hσ w => by
    have h1 := hu ⟨σ, hH σ.2⟩ hσ
    have h2 := (hP.2.1 ⟨σ, hH σ.2⟩ (hle hσ) _).2 (hψV w)
    have h := htw ⟨σ, hH σ.2⟩ hσ _ (hψV w)
    rw [hφψ] at h
    rw [show X1.ρ σ w = _ from h, hψφ _ (mul_mem (mul_mem h1 h2) (inv_mem h1)),
      ab_mul_of_isHom₂ hP.2.2.1 (mul_mem h1 h2) (inv_mem h1), ab_mul_of_isHom₂ hP.2.2.1 h1 h2, ab_inv_of_isHom₂ hP.2.2.1 h1]
    abel
  have hP1 : Pair p X1.ρ ⊤ (W71.Ex.restrictToOpenSubgroup act G hG hle) fun w => M.ab (ψ w) := by
    refine ⟨inf_le_right, fun _ _ _ => Iff.rfl, fun i => ⟨((hP.2.2.1 i).1.comp_continuous hψc hψV).continuousOn,
      fun v _ w _ => ?_⟩, fun a => ?_, fun σ hσ w _ i => ?_⟩
    · simp only [hψm]
      exact (hP.2.2.1 i).2 _ (hψV v) _ (hψV w)
    · obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
      exact ⟨φ v, trivial, congrArg M.ab (hψφ v hv)⟩
    · rw [W71.Ex.restrictToOpenSubgroup_mem (show (σ : padicInertiaSubgroup p) ∈ G from hσ)]
      simp only [hab σ hσ]
      exact hP.2.2.2.2 ⟨σ, hH σ.2⟩ (hle hσ) _ (hψV w) i
  exact ⟨G, hG, hle, inf_le_right, ψ, φ, hψV, hψm, hψc, by simp [ψ], hψφ, hφψ, hφm, hφc, hu, htw, hab, hP1⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
