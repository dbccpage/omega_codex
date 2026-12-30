import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.Naturality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements


namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem derivativeNaturality_holds₃_atEveryPrime : SenDerivativePropertyAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hVo j H k f hHo hH hf0 hf hw
  classical
  have hE := SenOperatorExistence.ext_main_atEveryPrime p
  have hWt := weightVectorIsEigenvector_holds_atEveryPrime p
  have hF := polyDifferenceFiniteDim_holds_atEveryPrime p
  have hQ := bidegreeSpaceBasicProperties_holds_atEveryPrime p
  have hY := senFunctions_polynomialFunctionsSpan_holds_atEveryPrime p
  have h3 := w60_P3_of_atEveryPrime p (senOperator_traceBound_holds_atEveryPrime p) (depthFourStatement_holds_atEveryPrime p)
  set ψ : V →* ℂ_[p]ˣ := 1 with hψdef
  have hψ : IsPPowerOrderChar p V ψ := isPPowerOrderChar_one₂ p V
  have hp2 : 2 ≤ p := hM.1.1
  have hC := senOnFunctions_setting_holds_atEveryPrime p H0 F ρ g n α β x hM hW c hc
  obtain ⟨T, hT⟩ := hE hp2 F (ac p ρ)
  set N := (ψ.ker.map V.subtype).normalCore with hNdef
  have hNo : IsOpen (N : Set F) := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.isOpen_normalCore_of_isOpen₄ _
    (hVo.isOpenEmbedding_subtypeVal.isOpenMap _ (hψ.1.isOpen_fiber 1))
  have hNn : N.Normal := Subgroup.normalCore_normal _
  have hNk : ∀ v ∈ N, ∃ h : v ∈ V, ψ ⟨v, h⟩ = 1 := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := Subgroup.normalCore_le _ hv
    exact ⟨u.2, hu⟩
  have hNV : N ≤ V := fun v hv => (hNk v hv).1
  set ψc : V → ℂ_[p] := fun v => (ψ v : ℂ_[p]) with hψc
  have hψ1 : ∀ v : V, (v : F) ∈ N → ψ v = 1 := fun v hv => (hNk v hv).2
  have hJ : ∀ j f, IsTwistedJetFunctional p V ψ j f → f ∈ BidegreeFunctionals p ρ N (TotalDegreeBelow j) := fun j f hf =>
    (hY H0 F ρ hC N hNn hNo j f).1.1 ⟨hf.1, hf.2.1,
      fun u hu v hv w hw => hf.2.2.1 u (hNV hu) v (hNV hv) w (hNV hw), fun l hl h1 y => by
        obtain ⟨l', h2, h4⟩ := exists_dif_eq_twistedDifference p V ψc N hNV (fun v hv => by simp [hψc, hψ1 v hv]) l hl
        rw [h4]; exact hf.2.2.2 l' (h2.trans h1) y⟩
  have polarization_condition := (hQ H0 F ρ hC N hNn hNo).2.2.2.2.2.2.2.2.1
  have hP := h3 H0 F ρ g n α β x hM hW c hc T hT N hNn hNo
  have e := hWt hp2 F _ T hT f ((hF H0 F ρ hC T hT N hNn hNo (j + 1)).1 f (polarization_condition j (hJ j f hf))).1 H k hHo
    fun σ hσ y => by rw [ac, dif_pos (hH hσ)]; exact hw ⟨σ, hH hσ⟩ hσ y
  have := hP j f (hJ j f hf)
  rw [fallingFactorial_apply_eigenvector T _ _ f e, smul_eq_zero] at this
  have h0 := this.resolve_right hf0
  rw [Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, -, hi⟩ := h0
  have : k = (i : ℤ) := by rw [sub_eq_zero] at hi; exact_mod_cast hi
  omega

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
