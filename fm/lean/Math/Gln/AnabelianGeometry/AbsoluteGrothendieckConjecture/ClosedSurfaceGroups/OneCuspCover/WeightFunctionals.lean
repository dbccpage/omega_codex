import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology AbsoluteGrothendieck.SenOperatorOnFunctions
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem functionals_spanned_by_weight_vectors {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (N : Subgroup F) (hNn : N.Normal) (hT : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.JetsHodgeTate p ρ N)
    (V W : Subgroup F) (hVo : IsOpen (V : Set F)) (hNV : N ≤ V)
    {R m : ℕ} (b : Fin R → V) (q : Fin m → F) (hB : Bas p V W b q)
    {h : ℕ} (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]) (hP : Pair p ρ V act ab) (hab0 : ∀ y ∈ N, ab y = 0)
    (hK : actionPreservesSubgroup p ρ act.G W)
    (D : F → Fin (R + m) → padicIntMvPowerSeries p h) (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h))
    (hF : IsFoxDerivationMatrix p ρ V W act ab b q D U) (n' j m' : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m' → ℤ_[p]))
    (hπ : Coord p h n' j π) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      ∀ l : Fin (R + m) × Fin m' → ℂ_[p],
        (fun y : W => ∑ i, l i * complexPadicCoordinates p π (D (y : F)) i) ∈ WeightFunctionSpan p (acW p ρ W) H (JetWeightSet j) := by
  classical
  have hVW : V ≤ W := hB.1
  have hWo : IsOpen (W : Set F) := Subgroup.isOpen_mono hVW hVo
  have hab := hP.2.2.1
  have hV'o : IsOpen (powDivisibleSubgroup p V ab hab n' : Set F) := isOpen_divisibilitySubgroup p hVo ab hab n'
  set C := (powDivisibleSubgroup p V ab hab n').normalCore with hC
  have hCo : IsOpen (C : Set F) := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.isOpen_normalCore_of_isOpen₄ _ hV'o
  have hCn : C.Normal := Subgroup.normalCore_normal _
  have hCV' : C ≤ powDivisibleSubgroup p V ab hab n' := Subgroup.normalCore_le _
  have hCV : C ≤ V := fun v hv => (hCV' hv).1
  have hNC : N ≤ C := Subgroup.normal_le_normalCore.2 fun v hv =>
    ⟨hNV hv, fun i => by rw [hab0 v hv]; exact dvd_zero _⟩
  obtain ⟨H, hHo, hH0, hsp⟩ := hT C hCn hCo hNC j
  refine ⟨H ⊓ act.G, hHo.inter act.G_open, inf_le_right, fun l => ?_⟩
  have hf := isJet_coordinateJetFunctional p hVW hVo hWo ab hab D hF.1 hF.2.2.2.1 π hπ l
  have hdy : ∀ x ∈ V, ∀ y, coordinateJetFunctional p π l (extendCrossedMap W V D (x * y)) - coordinateJetFunctional p π l (extendCrossedMap W V D x) =
      coordinateJetFunctional p π l (th p (ab x) • extendCrossedMap W V D y) := fun x hx y => by
    rw [extendCrossedMap_mul p hVW ab D hF.1 hx y, coordinateJetFunctional_add, add_sub_cancel_left]
  have hJ : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.IsQuotientJetFunctional p N C j (fun y => coordinateJetFunctional p π l (extendCrossedMap W V D y)) := by
    refine ⟨⟨hf.1, hf.2.1,
      fun u hu v hv w hw => hf.2.2.1 u (hCV' hu) v (hCV' hv) w (hCV' hw), fun L hl h1 y => ?_⟩, ?_⟩
    · obtain ⟨l', h2, h4⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.Top.exists_dif_eq_twistedDifference p (powDivisibleSubgroup p V ab hab n')
        (fun v => (((1 : powDivisibleSubgroup p V ab hab n' →* ℂ_[p]ˣ) v : ℂ_[p]ˣ) : ℂ_[p])) C hCV' (fun v hv => by simp) L hl
      rw [h4]; exact hf.2.2.2 l' (h2.trans h1) y
    · intro r hr w hw y
      beta_reduce
      have e : ab (w * r) = ab w := by
        funext i
        have := (hab i).2 w (hCV hw) r (hNV hr)
        beta_reduce at this
        rw [this, hab0 r hr]; simp
      rw [hdy _ (V.mul_mem (hCV hw) (hNV hr)), hdy _ (hCV hw), e]
  have hs := hsp _ hJ
  let r : (F → ℂ_[p]) →ₗ[ℂ_[p]] (W → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : W → F)
  have e : (fun y : W => ∑ i, l i * complexPadicCoordinates p π (D (y : F)) i) =
      r (fun y => coordinateJetFunctional p π l (extendCrossedMap W V D y)) := by
    funext y
    simp [r, LinearMap.funLeft_apply, coordinateJetFunctional, extendCrossedMap]
  rw [e]
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span r hs)
  rintro _ ⟨f', ⟨hf'J, k, hk0, hkj, hk⟩, rfl⟩
  unfold WeightFunctionSpan
  refine Submodule.subset_span ⟨k, ⟨hk0, fun hj => ?_⟩, ?_⟩
  · subst hj
    simpa using hkj
  · intro σ hσ y
    have hσ0 : σ ∈ H0 := hP.1 hσ.2
    have hy : ρ ⟨σ, hσ0⟩ (y : F) ∈ W := (hK ⟨σ, hσ0⟩ hσ.2 y).2 y.2
    have ea : acW p ρ W σ y = ⟨ρ ⟨σ, hσ0⟩ y, hy⟩ := by
      rw [acW, dif_pos ⟨hσ0, hy⟩]
    simp only [r, LinearMap.funLeft_apply, Function.comp_apply, ea]
    exact hk ⟨σ, hσ0⟩ hσ.1 y
end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
