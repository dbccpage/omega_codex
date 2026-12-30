import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.CrossedMapsToCycles

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Du
  AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V N : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
  {b : Fin R → V} {D : F → Fin R → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {g n : ℕ} {s : Gen g n → V}

theorem crossedMaps_finitely_generated [V.Normal] [Fintype (F ⧸ V)] (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) :
    ∃ k : F → Fin R ⊕ F ⧸ V → padicIntMvPowerSeries p h, ∀ f, isCrossedMap V N (groupLikeCharacter hP)⁻¹ f →
      ∃ c : Fin R ⊕ F ⧸ V → padicIntMvPowerSeries p h, ∀ y, f y = ∑ i, c i * k y i := by
  classical
  obtain ⟨τ, hτ, -⟩ := exists_coset_section_extending V (ι := Empty) Empty.elim fun e => e.elim
  refine ⟨fun y => Sum.elim (fun r => integralInversionRingHom (D (y * (τ (QuotientGroup.mk y))⁻¹) r))
    fun q => if q = QuotientGroup.mk y then ((groupLikeCharacter hP)⁻¹ ⟨_, hτ y⟩ : padicIntMvPowerSeries p h) else 0,
    fun f hf => ⟨Sum.elim (fun r => f (b r)) fun q => f (τ q), fun y => ?_⟩⟩
  have h1 := hf.2.1 ⟨_, hτ y⟩ (τ (QuotientGroup.mk y))
  have h2 := cycleJet_co' hb hP hD _ (isCoc_of_crossed_map hf) ⟨_, hτ y⟩
  simp only [inv_mul_cancel_right] at h1 h2
  rw [h1, h2, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_comm (f (τ _))]

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem coeff_crossed_map_cycle_mem {Y : Type} (ψ : V →* (padicIntMvPowerSeries p h)ˣ) (t : Fin n → F) (ev : Y → F → padicIntMvPowerSeries p h) {j : ℕ}
    (W : Submodule ℂ_[p] (Y → ℂ_[p]))
    (hW : ∀ y0 J, multiIndexTotalDegree J < j → (fun f => GaussFieldAbelConverse.zc p (coeff J (ev f y0))) ∈ W) (r : Fin R) (I : Fin h →₀ ℕ)
    (hI : multiIndexTotalDegree I < j) : (fun f => GaussFieldAbelConverse.zc p (coeff I (crossedMapCycle ψ D s t (ev f) r))) ∈ W := by
  let pt : Gen g n → F := Sum.elim (fun i => s (ga i)) (Sum.elim (fun i => s (gb i)) t)
  let ε : Gen g n → padicIntMvPowerSeries p h := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => -1)
  have h1 : ∀ f : F → padicIntMvPowerSeries p h, crossedMapCycle ψ D s t f r =
      ∑ l, (((fun j => D (s j) r) ᵥ* CupProductMatrix (ψ ∘ s)) l * ε l) * f (pt l) := by
    intro f
    rw [crossedMapCycle, dotProduct_mulVec]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases l with i | i | c <;> simp [crossedMapRelativeCochain, relativeCochain, pt, ε]
  simp only [h1]
  exact comp_mem_of_mem_coeffFunctions (fun f l => ev f (pt l)) id W (fun l J hJ => hW (pt l) J hJ) _
    (coeff_linear_comb_mem_coeffFunctions (fun f l => ev f (pt l)) _ I hI)

theorem coeff_omv_mem_coeffFunctions {X : Type} (ev : X → Fin R → padicIntMvPowerSeries p h) (act : OpenInertiaAction p h)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) {j : ℕ} (r : Fin R) (I : Fin h →₀ ℕ)
    (hI : multiIndexTotalDegree I < j) : (fun x => GaussFieldAbelConverse.zc p (coeff I (auxiliaryActionDatum p act U σ (ev x) r))) ∈ coeffFunctionSpan j ev := by
  let L : (Fin R → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h :=
    { toFun := fun m => ∑ l, U σ r l * galoisSubstLinearMap act σ (m l)
      map_add' := fun m m' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c m => by simp [Finset.smul_sum] }
  have hL : ∀ m, L m = auxiliaryActionDatum p act U σ m r := fun m => by
    show ∑ l, U σ r l * galoisSubstLinearMap act σ (m l) = _
    simp only [subL_apply]
    rfl
  have := coeff_linear_map_mem_coeffFunctions ev L (j := j) (fun m hm => by
    rw [hL]
    exact le_order_finset_sum Finset.univ _ fun l => le_order_mul_left₂ (U σ r l) (le_order_galois_subst act σ (hm l))) I hI
  simpa only [hL] using this

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
