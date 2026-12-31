import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Composition
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.O MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' : ℕ}

theorem intertwiner_actionMatrix_eq {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p}
    {M : Fin h → Fin h' → ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hint' : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h'), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act' σ a i‖ ≤ 1)
    (hI : IntertwinesAlong₂ p act act' κ M H) {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) :
    (fun i => ∑ k, M i k • openActionMatrixEntry p act' (κ τ) k) = fun i => ∑ j, openActionMatrixEntry p act τ i j • M j := by
  funext i l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have key := congrFun ((hI.2 τ hτ).2.2 (Pi.single i 1)) l
  have hv : vM p M (Pi.single i 1) = fun k => ((M i k : ℤ_[p]) : ℚ_[p]) := by
    funext k
    simp [vM, Pi.single_apply]
  rw [hv, linearEquiv_apply_eq_sum_single₃] at key
  simp only [vM] at key
  apply Subtype.ext
  show (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) _ = (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) _
  simp only [map_sum, map_mul, coe_openActionMatrixEntry act hint, coe_openActionMatrixEntry act' hint']
  exact key

theorem act_th {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'} {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p}
    {M : Fin h → Fin h' → ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hint' : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h'), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act' σ a i‖ ≤ 1)
    (hC : IsConjugationBy p σ0 κ) (hI : IntertwinesAlong₂ p act act' κ M H) {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) (f : padicComplexPowerSeries p h) :
    semilinearSeriesAction₂ p act' (κ τ) (twistedSubstitutionCp p σ0 M f) = twistedSubstitutionCp p σ0 M (semilinearSeriesAction₂ p act τ f) := by
  rw [actA_eq, actA_eq, semilinear_pushforward_comp, semilinear_pushforward_comp, intertwiner_actionMatrix_eq hint hint' hI hτ, hC τ,
    show σ0 * (τ : padicAbsGaloisGroup p) * σ0⁻¹ * σ0 = σ0 * τ by group]

theorem cyclotomicChar_conj {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p} (hC : IsConjugationBy p σ0 κ) (τ : padicInertiaSubgroup p) :
    inertiaCyclotomicCharVal p (κ τ) = inertiaCyclotomicCharVal p τ := by
  show ((padicCyclotomicChar ((κ τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) =
    ((padicCyclotomicChar (τ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
  rw [hC τ, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem continuous_symm_of_isConjugationBy {σ0 : padicAbsGaloisGroup p} {κ : padicInertiaSubgroup p ≃* padicInertiaSubgroup p} (hC : IsConjugationBy p σ0 κ) :
    Continuous κ.symm := by
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ κ.symm : padicInertiaSubgroup p → padicAbsGaloisGroup p) =
      fun x : padicInertiaSubgroup p => σ0⁻¹ * (x : padicAbsGaloisGroup p) * σ0 := by
    funext x
    have := hC (κ.symm x)
    rw [MulEquiv.apply_symm_apply] at this
    simp only [Function.comp_apply]
    rw [this]
    group
  rw [e]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
