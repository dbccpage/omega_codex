import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.SectionIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneDimension.InertiaGroupCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightFreeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.JetConditionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
open AbsoluteGrothendieck.L0 (NoStableNoncuspidalProcyclic)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 G3 : Subgroup (padicAbsGaloisGroup p)} {H0 H3 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)} {ρ3 : G3 →* MulAut F} {ρ' : H3 →* MulAut F}

theorem as_tw (hS : GalHypS p H0 F ρ) (hA : CurveSurfaceGroup.Act p ρ1 ρ) (hH : H2G p ρ1 a b) (h31 : G3 ≤ G1)
    (hA3 : CurveSurfaceGroup.Act p ρ3 ρ')
    (hc : ∀ (τ : G3) (σ : G1), (τ : padicAbsGaloisGroup p) = σ → ∃ u : F, ∀ y : F, ρ3 τ y = u * ρ1 σ y * u⁻¹) :
    GalHypS p H3 F ρ' ∧ H2G p ρ3 a b ∧ (OnlyWeightsZeroOne p ρ' → OnlyWeightsZeroOne p ρ) ∧ (NoStableNoncuspidalProcyclic p ρ1 (nil F) → NoStableNoncuspidalProcyclic p ρ3 (nil F)) := by
  have hle : H3 ≤ H0 := fun τ hτ => (hA.2.2.1 τ).2 (h31 ((hA3.2.2.1 τ).1 hτ))
  have ho : IsOpen (H3 : Set (padicInertiaSubgroup p)) := by
    have e : (H3 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G3 : Set (padicAbsGaloisGroup p)) := Set.ext hA3.2.2.1
    rw [e]; exact hA3.1.preimage continuous_subtype_val
  let j : H3 → G3 := fun τ => ⟨_, (hA3.2.2.1 τ).1 τ.2⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have ej : ∀ τ, ρ3 (j τ) = ρ' τ := fun τ => hA3.2.2.2 τ (j τ) rfl
  have hA' : isJointlyContinuousAction p H3 F ρ' := by
    have h1 : Continuous fun q : H3 × F => ρ3 (j q.1) q.2 :=
      hA3.2.1.comp ((hj.comp continuous_fst).prodMk continuous_snd)
    simp only [ej] at h1
    exact h1
  have hc' : ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → ∃ u : F, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹ := fun τ σ e => by
    rw [← ej, ← hA.2.2.2 σ ⟨_, (hA.2.2.1 σ).1 σ.2⟩ rfl]
    exact hc _ _ (congrArg Subtype.val e)
  have key := fun (U : Subgroup F) (hU : IsOpen (U : Set F)) =>
    ratioField_key hle ho hS.2.2.2.2.1 hA' hS.2.2.2.2.2 hc' hU
  refine ⟨⟨hS.1, ho, hS.2.2.1, hS.2.2.2.1, hA', fun U hU => ?_⟩, fun τ l l' hl hl' => ?_,
    fun hW V H k φ hV hHo _ hφ he => ?_, fun hN c hm hx => ?_⟩
  · obtain ⟨K, hK, hK3, h⟩ := key U hU
    obtain ⟨H, hHo, -, -, hd⟩ := hS.2.2.2.2.2 U hU
    refine ⟨K ⊓ H, hK.inter hHo, inf_le_left.trans hK3, fun τ hτ y => ?_, fun φ hφ => ?_⟩
    · obtain ⟨⟨u, hu, e⟩, hk⟩ := h τ ⟨τ, hle τ.2⟩ rfl hτ.1
      rw [e, conj_mem_iff_of_mem₂ hu, hk]
    · obtain ⟨n, c, ψ, k, hψ, e⟩ := hd φ hφ
      exact ⟨n, c, ψ, k, fun i => eig_of_conj_section inf_le_right (inf_le_left.trans (hK3.trans hle))
        (fun τ σ e hτ => ⟨(h τ σ e hτ.1).1, fun y hy => ((h τ σ e hτ.1).2 y).2 hy⟩) (hψ i), e⟩
  · obtain ⟨u, hu⟩ := hc τ ⟨τ, h31 τ.2⟩ rfl
    have e : ∀ l0, IsHom p ⊤ l0 → (fun z : F => l0 (ρ3 τ z)) = fun z : F => l0 (ρ1 ⟨τ, h31 τ.2⟩ z) :=
      fun l0 h0 => funext fun z => by
        rw [hu, isHom_apply_conj_of_mem p ⊤ l0 h0 (Subgroup.mem_top _) (Subgroup.mem_top _)]
    rw [e l hl, e l' hl']
    exact hH ⟨τ, h31 τ.2⟩ l l' hl hl'
  · obtain ⟨K, hK, hK3, h⟩ := key V hV
    exact hW V (K ⊓ H) k φ hV (hK.inter hHo) (inf_le_left.trans hK3) hφ
      (eig_of_conj_section inf_le_right (inf_le_left.trans (hK3.trans hle))
        (fun τ σ e hτ => ⟨(h τ σ e hτ.1).1, fun y hy => ((h τ σ e hτ.1).2 y).2 hy⟩) he)
  · rintro ⟨H, hHo, h⟩
    refine hN c hm hx ⟨H ⊓ G3, hHo.inter hA3.1, fun σ hσ => ?_⟩
    obtain ⟨t, ht⟩ := h ⟨σ, hσ.2⟩ hσ.1
    obtain ⟨u, hu⟩ := hc ⟨σ, hσ.2⟩ σ rfl
    refine ⟨u⁻¹ * t, Subgroup.ext fun d => ?_⟩
    have h1 := SetLike.ext_iff.mp ht (u * d * u⁻¹)
    rw [hu, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem] at h1
    rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem]
    simpa [mul_assoc] using h1

theorem weights_zero_one_of_metabelian_jets (hW : UniformWeights.WcP p (UniformWeights.cM p)) (h1 : GalHypS p H0 F ρ) (h2 : SurfSys p ⊤ g a b) (h3 : CurveSurfaceGroup.Act p ρ1 ρ)
    (h4 : H2G p ρ1 a b) (h6 : UniformWeights.HasHodgeTateMetabelianJets p ρ) (h7 : NoStableNoncuspidalProcyclic p ρ1 (nil F)) : OnlyWeightsZeroOne p ρ := by
  have h5 : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b := fun σ l l' hl hl' => by
    rw [← h3.2.2.2 σ ⟨_, (h3.2.2.1 σ).1 σ.2⟩ rfl]
    exact h4 _ l l' hl hl'
  obtain ⟨-, ⟨s, -, -, -, -, hs⟩, -⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.weightTheoremNoStableClass_holds p H0 F ρ g a b h1 h2 h5
    (WeightOneDimension.noStableProcyclicClass_of_restrict ⟨h1, h2, h5⟩ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 h7)
  exact hW H0 F ρ g a b s ⟨h1, h2, h5, hs⟩ h6
end

theorem localTheoremWithoutWeights_of_completeCurves (hW : UniformWeights.WcP p (UniformWeights.cM p)) (hL : LocalTheoremCompleteCurves p) : LocalTheoremWithoutWeights p :=
  fun G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b h1 h2 h3 h4 h6 h7 =>
    hL G1 H0 F ρ1 ρ g a b h1 h2 h3 h4 (weights_zero_one_of_metabelian_jets hW h1 h2 h3 h4 h6 h7) h6 h7

theorem equivalenceWithoutWeights_of_local (hW : UniformWeights.WcP p (UniformWeights.cM p)) (hI : LocalTheoremEquivalence p) : EquivalenceWithoutWeights p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b hP hS hA hN
  rw [← hI hp G1 H0 F ρ1 ρ g a b hP hS hA hN]
  refine ⟨fun ⟨h1, h3, h4⟩ => ⟨h1, ?_, h3, h4⟩, fun h => ⟨h.1, h.2.2⟩⟩
  obtain ⟨G3, H3, ρ3, ρ', k1, k2, k3, k4⟩ := h4
  have hG : GalHypS p H0 F ρ := by
    refine ⟨hp, ?_, hP, ⟨g, a, b, hS⟩, ?_, h1⟩
    · have e : (H0 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := Set.ext hA.2.2.1
      rw [e]
      exact hA.1.preimage continuous_subtype_val
    · have e : (fun q : H0 × F => ρ q.1 q.2) = fun q : H0 × F => ρ1 ⟨_, (hA.2.2.1 q.1).1 q.1.2⟩ q.2 :=
        funext fun q => by rw [hA.2.2.2 q.1 _ rfl]
      show Continuous fun q : H0 × F => ρ q.1 q.2
      rw [e]
      exact hA.2.1.comp
        ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk _).prodMk
          continuous_snd)
  obtain ⟨l1, l2, l3, l4⟩ := as_tw hG hA h3 k1 k2 k3
  exact l3 (weights_zero_one_of_metabelian_jets hW l1 hS k2 l2 k4 (l4 hN))

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
