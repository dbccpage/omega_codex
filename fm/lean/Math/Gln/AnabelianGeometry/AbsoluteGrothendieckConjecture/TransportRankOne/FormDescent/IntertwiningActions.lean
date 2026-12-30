import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FormDescent.PullbackOfForm

namespace AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
  AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem single_one_eq_toV {h : ℕ} (i : Fin h) : (Pi.single i 1 : padicRationalSpace p h) = toV p (Pi.single i 1) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [toV]
  · simp [toV, hk]

theorem h2_form_F {h : ℕ} (F : padicRationalSpace p h →+ ℂ_[p]) (hF : Continuous F) (b : Fin h → ℤ_[p]) :
    F (toV p b) = form (fun i => F (Pi.single i 1)) b := by
  rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single F hF]
  simp only [form, zc_eq_algebraMap]
  rfl

theorem vM_toV_eq_toV_map {h h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (a : Fin h' → ℤ_[p]) :
    vM p (fun i k => π (Pi.single i 1) k) (toV p a) = toV p (π a) := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin h' → ℤ_[p]) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  funext k
  conv_rhs => rw [ha]
  simp only [vM, toV, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e := map_sum (PadicInt.Coe.ringHom (p := p)) (fun x => a x * π (Pi.single x 1) k) Finset.univ
  simp only [map_mul] at e
  exact e.symm

theorem pullbackFormCoords_add {h h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (u v : Fin h → ℂ_[p]) :
    pullbackFormCoords π (u + v) = pullbackFormCoords π u + pullbackFormCoords π v := by
  funext i
  simp only [pullbackFormCoords, form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pullbackFormCoords_sum_smul {h h' n : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (g : Fin n → ℂ_[p])
    (c : Fin n → Fin h → ℂ_[p]) : pullbackFormCoords π (∑ j, g j • c j) = ∑ j, g j • pullbackFormCoords π (c j) := by
  funext i
  simp only [pullbackFormCoords, form_lin_c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem isCj_one_refl : IsConjugationBy p 1 (MulEquiv.refl (padicInertiaSubgroup p)) := fun τ => by simp

theorem latticeMap_intertwines_actions {X : Ctx p} {M M' : Mod X} (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (act : OpenInertiaAction p M.h) (act' : OpenInertiaAction p M'.h)
    (hP : Pair p X.ρ M.V act M.ab) (hP' : Pair p X.ρ M'.V act' M'.ab) :
    IntertwinesAlong₂ p act' act (MulEquiv.refl (padicInertiaSubgroup p)) (fun i k => π (Pi.single i 1) k) (act'.G ⊓ act.G) := by
  refine ⟨by rw [Subgroup.coe_inf]; exact act'.G_open.inter act.G_open, fun τ hτ => ⟨hτ.1, hτ.2, ?_⟩⟩
  set Mπ : Fin M'.h → Fin M.h → ℤ_[p] := fun i k => π (Pi.single i 1) k
  let L : padicRationalSpace p M'.h →ₗ[ℚ_[p]] padicRationalSpace p M.h :=
    { toFun := vM p Mπ
      map_add' := fun a b => by funext k; simp [vM, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by funext k; simp [vM, Finset.mul_sum, mul_assoc] }
  let σ : X.H0 := ⟨τ, hP'.1 hτ.1⟩
  have hint : ∀ a' : M'.B, act τ (vM p Mπ (toV p a')) = vM p Mπ (act' τ (toV p a')) := by
    intro a'
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    have hv' : X.ρ σ v ∈ M'.V := (hP'.2.1 σ hτ.1 v).2 hv
    have e1 : toV p (M.ab (X.ρ σ v)) = act τ (toV p (M.ab v)) := funext fun i => hP.2.2.2.2 σ hτ.2 v (hle hv) i
    have e2 : toV p (M'.ab (X.ρ σ v)) = act' τ (toV p (M'.ab v)) := funext fun i => hP'.2.2.2.2 σ hτ.1 v hv i
    rw [vM_toV_eq_toV_map, ← hπ v hv, ← e1, ← e2, vM_toV_eq_toV_map, ← hπ _ hv']
  have hL : (act τ).toLinearMap ∘ₗ L = L ∘ₗ (act' τ).toLinearMap := by
    refine LinearMap.pi_ext fun i x => ?_
    have hx : (Pi.single i x : padicRationalSpace p M'.h) = x • toV p (Pi.single i 1) := by
      rw [← single_one_eq_toV]; funext k; by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_apply, hk]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx, map_smul]
    exact congrArg (x • ·) (hint _)
  intro a
  exact LinearMap.congr_fun hL a

end
end AbsoluteGrothendieck.TransportRankOne.FormDescentKernel
