import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Reachability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.GaugeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Tripod
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def linearPartSubgroup {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (K : Submodule ℂ_[p] (Fin R → ℂ_[p])) :
    Subgroup V where
  carrier := {v | seriesLinearPart (mu0 p μ 2 v) ∈ K}
  mul_mem' := fun {u v} hu hv => by
    show seriesLinearPart _ ∈ K
    rw [seriesLinearPart_magnusTruncation_mul p hμ]; exact K.add_mem hu hv
  one_mem' := by
    show seriesLinearPart _ ∈ K
    rw [seriesLinearPart_magnusTruncation_one p hμ]; exact K.zero_mem
  inv_mem' := fun {u} hu => by
    show seriesLinearPart _ ∈ K
    rw [seriesLinearPart_magnusTruncation_inv p hμ]; exact K.neg_mem hu

theorem continuous_padicIntToComplexPadic : Continuous (padicIntToComplexPadic p) := (rankOneBaseCp p).ι_cont

theorem eigenvectorLinearPartsSpan_of_vertexSections (hZ : GraphOfGroupsVertexTheorem p) (hSch : OpenSubgroupTypeWithCusps p) (hLink : LinkStatement p) (hG : VertexGroupPresentation p)
    (hVX : VertexSectionsTrivial p) (hC : CentralityStatement p)
    (hEX : EX_Cut p) (hL : DerivativeLeibnizRule p) (hBAS : BasicProperties₂ p) : EigenvectorLinearPartsSpan p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc R b μ hB hμ
  obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hGr, -, hmax, hV⟩ := hZ H0 F ρ g n α β x hM
  have hA := hM.1.2.2.2.2.1
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ0, h0⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ h1 h1
  have hVH : ∀ v, MarkedVertexData p ρ (D v) (α' v) (β' v) (y v) := by
    intro v
    obtain ⟨H1, h, f, ρ1, ht, hm, hz, hw⟩ := hV v
    refine ⟨(hGr.1 v).1, fun e τ hτ => ?_, H1, h, f, ρ1, ht, hm, hz, hw hW⟩
    obtain ⟨s, γ, hs⟩ := hGr.2.2.2.1 v e
    have hle : Cyc (y v e : F) ≤ D v :=
      Subgroup.topologicalClosure_minimal _ (by rw [Subgroup.zpowers_le]; exact (y v e).2) (hGr.1 v).1
    have descentField1 : Cyc (y v e : F) ≤ Subgroup.centralizer {τ} :=
      Subgroup.topologicalClosure_minimal _
        (by rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]; exact hτ.symm)
        (by
          have : ((Subgroup.centralizer {τ} : Subgroup F) : Set F) = {w | w * τ = τ * w} := by
            ext w; exact Subgroup.mem_centralizer_singleton_iff
          rw [this]
          exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
    have h2 := Subgroup.mem_centralizer_singleton_iff.1 (descentField1 (hs ▸ CuspGroups₂.grp_self (γ * z s * γ⁻¹)))
    have h3 := (hC F g n α β x hM.1.2.2.1 hM.2.1).1 (z s) (γ⁻¹ * τ * γ) (hmax s).1 (by
      have : γ⁻¹ * τ * γ * z s = γ⁻¹ * (τ * (γ * z s * γ⁻¹)) * γ := by group
      rw [this, ← h2]; group)
    have h4 := CuspGroups₂.grp_map_mem (MulAut.conj γ).toMonoidHom
      ((continuous_const.mul continuous_id).mul continuous_const) h3
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h4
    rw [← hs] at h4
    have h5 : γ * (γ⁻¹ * τ * γ) * γ⁻¹ = τ := by group
    rw [h5] at h4
    exact hle h4
  let P : Fin r → F → Prop := fun v s => ∃ f w, Coc p ρ f ∧ Bdry (D v) (y v) w ∧ TwistActsByCharacterPower p ρ f w ∧
    Tr p ρ μ (KK p Θ0) f s
  have hvx := fun v => hVX hSch hLink H0 F ρ R b μ hB hμ Θ0 h0 (D v) _ _ _ _ _ (hVH v)
  have hmove : ∀ v v' (w : F) (u u' s : F), Bdry (D v) (y v) (u⁻¹ * w * u) →
      Bdry (D v') (y v') (u'⁻¹ * w * u') → P v (s * u) → P v' (s * u') := by
    rintro v v' w u u' s hb1 hb2 ⟨f, w0, hf, hw0, hat, htr⟩
    obtain ⟨f1, hf1, hat1⟩ := (hG hSch hLink H0 F ρ (D v) _ _ _ _ _ hA (hVH v)).1 _ hb1
    have h2 := (hvx v _ f w0 hf hw0 hat htr).2 f1 _ hf1 hb1 hat1
    refine ⟨gg p ρ (u'⁻¹ * u) f1, _, cocycle_gauge_transform p hA _ hf1, hb2, ?_, ?_⟩
    · convert twistActsByCharacterPower_gauge p (u'⁻¹ * u) hat1 using 1
      group
    · convert trivialSection_gauge p hEX hL hBAS hB hμ (u'⁻¹ * u) hf1 h2 using 1
      group
  obtain ⟨s0, hs0⟩ := hGr.2.1 c
  have hbase : P (o s0) (a s0) := by
    obtain ⟨e, he, he1, hes⟩ := hc
    have hat : TwistActsByCharacterPower p ρ (fun _ => 1) (x c) :=
      ⟨e, he, he1, top_near_all p hB.2.1 fun σ => by simpa using hes σ⟩
    have htr : Tr p ρ μ (KK p Θ0) (fun _ => 1) 1 := by
      intro Θ hΘ
      refine ⟨mu0 p μ 2 1, magnusTruncation_emptyWord p hμ 2 1, (hBAS H0 F ρ R b μ hμ).2.2.1 2 _ _ Θ hΘ 1
        (top_near_all p hB.2.1 fun σ => by simp), ?_⟩
      rw [seriesLinearPart_magnusTruncation_one p hμ, add_zero]; exact Submodule.zero_mem _
    refine ⟨gg p ρ (a s0)⁻¹ fun _ => 1, _, cocycle_gauge_transform p hA _ h1, (hGr.2.2.1 s0).1, ?_, ?_⟩
    · convert twistActsByCharacterPower_gauge p (a s0)⁻¹ hat using 1
      rw [hs0, inv_inv]
    · convert trivialSection_gauge p hEX hL hBAS hB hμ (a s0)⁻¹ h1 htr using 1
      group
  have hcl : IsClosed ((linearPartSubgroup p hμ (KK p Θ0) : Subgroup F) : Set F) :=
    (KK p Θ0).closed_of_finiteDimensional.preimage
      (continuous_pi fun i => (continuous_padicIntToComplexPadic p).comp (hμ.1 [i]))
  have hE : ∀ s γ, P (o s) (γ * a s) ↔ P (t s) (γ * a' s) :=
    fun s γ => ⟨hmove _ _ (z s) _ _ γ (hGr.2.2.1 s).1 (hGr.2.2.1 s).2,
      hmove _ _ (z s) _ _ γ (hGr.2.2.1 s).2 (hGr.2.2.1 s).1⟩
  have htop := top_reach p F n k r x z D o t a a' gv nv α' β' y hM.1.2.2.1 hGr
    (linearPartSubgroup p hμ (KK p Θ0)) P (o s0) (a s0) hcl hbase hE
    (by
      rintro v s ⟨f, w0, hf, hw0, hat, htr⟩ d hd
      exact (hvx v _ f w0 hf hw0 hat htr).1 d hd)
    (by
      rintro v s s' ⟨f, w0, hf, hw0, hat, htr⟩ ⟨f', w1, hf', hw1, hat', htr'⟩
      exact top_tr_two p hEX hL hBAS hB hμ h0 hf' ((hvx v _ f w0 hf hw0 hat htr).2 f' w1 hf' hw1 hat')
        htr')
  refine ⟨fun Θ' hΘ' => ?_, fun f c' v hf hat => ?_⟩
  swap
  · obtain ⟨s1, hs1⟩ := hGr.2.1 c'
    obtain ⟨γ, f1, w1, hf1, hw1, hat1, htr1⟩ := top_reach_all p hGr P (o s0) (a s0) hbase hE (o s1)
    have hc2 := cocycle_gauge_transform p hA ((a s1)⁻¹ * v⁻¹) hf
    have h2 := (hvx _ _ f1 w1 hf1 hw1 hat1 htr1).2 _ _ hc2 (hGr.2.2.1 s1).1 (by
      convert twistActsByCharacterPower_gauge p ((a s1)⁻¹ * v⁻¹) hat using 1
      rw [hs1]; group)
    have h3 := trivialSection_gauge p hEX hL hBAS hB hμ (v * a s1) hc2 h2
    have h4 : gg p ρ (v * a s1) (gg p ρ ((a s1)⁻¹ * v⁻¹) f) = f := by
      funext σ; simp only [gg, map_mul, map_inv]; group
    rw [h4] at h3
    intro Θ hΘ
    obtain ⟨u, hu0, hu, -⟩ := h3 Θ hΘ
    exact ⟨u, hu0, hu, trivial⟩
  rw [(hBAS H0 F ρ R b μ hμ).1 2 _ _ Θ' Θ0 hΘ' h0]
  rw [eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin R)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hi : (b i : F) ∈ linearPartSubgroup p hμ (KK p Θ0) := by rw [htop]; trivial
  have : seriesLinearPart (mu0 p μ 2 (b i : F)) = Pi.basisFun ℂ_[p] (Fin R) i := by
    funext j
    simp only [seriesLinearPart, mu0, hμ.2.2.2 i, wordSeriesOnePlusX, Pi.basisFun_apply, Pi.single_apply]
    by_cases h : j = i <;> simp [h]
  exact this ▸ hi

theorem top_ht_of (hGB : EigenvectorLinearPartsSpan p) (hK : HodgeTateOfEigenvectorSpan p) (hEX : EX_Cut p) : HT_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc
  obtain ⟨R, b, hb⟩ := hM.1.2.2.2.1
  have hB : IsFreeProPContinuousAction p H0 F ρ b := ⟨hM.1.1, hM.1.2.1, hM.1.2.2.1, hb, hM.1.2.2.2.2.1⟩
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H0 F ρ _ _ hB
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ0, h0⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ h1 h1
  exact hK H0 F ρ R b μ hB hμ Θ0 h0 ((hGB H0 F ρ g n α β x hM hW c hc R b μ hB hμ).1 Θ0 h0)

theorem conditionDOfWAtCusps_of_restriction (hSch : OpenSubgroupTypeWithCusps p) (hRes : RestrictionStatement p) (hHT : HT_Cut p) : ConditionDOfWAtCusps p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hV
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨g', m, α', β', y, hMS, hCO, hlast⟩ := hSch F g n α β x hM.1.2.2.1 hM.2.1 V hV c
  obtain ⟨H1, h10, ρ1, hρ1, hM1, -, hW1⟩ :=
    hRes H0 F ρ g n α β x hM V g' (m + 1) α' β' y hV hMS hCO
  obtain ⟨H, hHo, hH1, hf⟩ := hHT H1 V ρ1 g' (m + 1) α' β' y hM1 (hW1 hW) (Fin.last m)
    (atCusp_res p ρ hM.1.2.2.2.2.1 (x c) hc V (y (Fin.last m)) hlast h10 ρ1 hρ1)
  have hin : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : F, u ∈ V → ρ σ u ∈ V := by
    intro σ hσ u hu
    have h2 : ((ρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩ : V) : F) = ρ σ u := hρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩
    rw [← h2]
    exact (ρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩).2
  refine ⟨H, hHo, hH1.trans h10, fun σ hσ u => ⟨fun hu => ?_, hin σ hσ u⟩, fun f hfp => ?_⟩
  · have h3 := hin σ⁻¹ (by simpa using H.inv_mem hσ) _ hu
    simpa using h3
  · obtain ⟨k, cc, ψ, kk, hψ, hsum⟩ := hf f hfp
    refine ⟨k, cc, ψ, kk, fun i => ⟨(hψ i).1, fun σ hσ v hv => ?_⟩, hsum⟩
    have h4 := (hψ i).2 ⟨σ, hH1 hσ⟩ hσ v
    have h5 : ρ1 ⟨σ, hH1 hσ⟩ v = ⟨ρ σ (v : F), hv⟩ := Subtype.ext (hρ1 _ _)
    rw [h5] at h4
    exact h4

theorem top_d0_of (hG0 : GenusZeroStatement p) (hDW : ConditionDOfWAtCusps p) : ConditionDGenusZero p :=
  fun H0 F _ _ _ _ _ _ ρ g n α β x hM hg => hDW H0 F ρ g n α β x hM (hG0 H0 F ρ g n α β x hM hg)

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
