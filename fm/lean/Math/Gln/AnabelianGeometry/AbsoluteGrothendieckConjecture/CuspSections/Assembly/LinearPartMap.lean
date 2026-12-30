import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def padicMatrixLinearMap {I J : Type} [Fintype I] (L : J → I → ℤ_[p]) : (I → ℂ_[p]) →ₗ[ℂ_[p]] (J → ℂ_[p]) where
  toFun := linZ p L
  map_add' u v := by funext j; simp [linZ, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by funext j; simp [linZ, Finset.mul_sum, mul_left_comm]

def topLin1 (R : ℕ) : (W0 R 2 → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) where
  toFun := seriesLinearPart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem padicMatrix_apply_magnusTruncation {V V' : Type} {R R' n n' : ℕ} {μ : V → List (Fin R) → ℤ_[p]}
    {μ' : V' → List (Fin R') → ℤ_[p]} {ι : V' → V} {L : W0 R n → W0 R' n' → ℤ_[p]}
    (h : ∀ v w, μ (ι v) w.1 = ∑ w', L w w' * μ' v w'.1) (v : V') :
    linZ p L (mu0 p μ' n' v) = mu0 p μ n (ι v) := by
  funext w
  simp only [linZ, mu0, h v w, padicIntToComplexPadic, map_sum, map_mul]

theorem holdsNearOnePair_and {H H' : Subgroup (padicInertiaSubgroup p)} {P Q : H → H' → Prop} (h : HoldsNearOnePair p H H' P)
    (h' : HoldsNearOnePair p H H' Q) : HoldsNearOnePair p H H' fun σ σ' => P σ σ' ∧ Q σ σ' := by
  obtain ⟨A, ho, h1, h2, hA⟩ := h
  obtain ⟨B, ho', -, -, hB⟩ := h'
  exact ⟨A ⊓ B, ho.inter ho', inf_le_left.trans h1, inf_le_left.trans h2,
    fun σ σ' e hm => ⟨hA σ σ' e hm.1, hB σ σ' e hm.2⟩⟩

theorem holdsNearOnePair_mono {H H' : Subgroup (padicInertiaSubgroup p)} {P Q : H → H' → Prop} (h : HoldsNearOnePair p H H' P)
    (hPQ : ∀ σ σ', P σ σ' → Q σ σ') : HoldsNearOnePair p H H' Q := by
  obtain ⟨A, ho, h1, h2, hA⟩ := h
  exact ⟨A, ho, h1, h2, fun σ σ' e hm => hPQ _ _ (hA σ σ' e hm)⟩

theorem vertexSectionsTrivial_of_magnusImagesSpan (hG : VertexGroupPresentation p) (hPB : CuspSectionDerivativeProperty p) (hGN : DerivativeDiagonalisableLengthTwo p) (hJ : HomActsByPadicMatrix p)
    (hT : DerivativeCommutesEquivariant p) (hEX : EX_Cut p) (hL : DerivativeLeibnizRule p) (hBAS : BasicProperties₂ p) (hS : SpanningStatement p) :
    VertexSectionsTrivial p := by
  intro hSch hLink H0 F _ _ _ _ _ _ ρ R b μ hB hμ Θ0 h0 D g n α β y hV s f z hf hz hat htr
  obtain ⟨-, HG, G, _, _, _, _, _, _, ρG, g', m, α', β', x, e, ι, f0, hP, hι, hr, hf0, hcomp, hsec⟩ :=
    hG hSch hLink H0 F ρ D g n α β y hB.2.2.2.2 hV
  have hBG := basis_hypothesis_of_presentation_hypothesis p (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis p) hP
  obtain ⟨ν, hν⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p HG G ρG _ _ hBG
  obtain ⟨L, hLm⟩ := hJ G _ _ ν hBG.2.2.1 hBG.2.2.2.1 hν F R b μ hμ ι hι 2
  have hL0 : ∀ u, linZ p L u emptyWord = u emptyWord := by
    intro u
    have hu : u ∈ Submodule.span ℂ_[p] (Set.range (mu0 p ν 2)) := by
      rw [hS G _ _ ν hν 2]; trivial
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨γ, rfl⟩ := hv
      rw [padicMatrix_apply_magnusTruncation p hLm, magnusTruncation_emptyWord p hμ, magnusTruncation_emptyWord p hν]
    | zero => simp [linZ]
    | add u v _ _ h1 h2 =>
      have := congrFun ((padicMatrixLinearMap p L).map_add u v) emptyWord
      exact this.trans (by show linZ p L u emptyWord + linZ p L v emptyWord = _; rw [h1, h2]; rfl)
    | smul a u _ h1 =>
      have := congrFun ((padicMatrixLinearMap p L).map_smul a u) emptyWord
      exact this.trans (by show a * linZ p L u emptyWord = _; rw [h1]; rfl)
  have hrel : ∀ f z, Coc p ρ f → Bdry D y z → TwistActsByCharacterPower p ρ f z → ∃ u, linZ p L u emptyWord = 1 ∧
      ∀ Θ, Der p ρ μ 2 f f0 Θ → infiniteMatrixMulVec p Θ (linZ p L u) = 0 := by
    intro f z hf hz hat
    obtain ⟨c, k, v, hc, hatc, hn⟩ := hsec f z hf hz hat
    obtain ⟨Θc, hΘc⟩ := hEX HG G ρG _ _ ν hBG hν 2 _ _ hc (cocycle_const_one p hBG.2.1)
    obtain ⟨u, hu0, hu, -⟩ := hPB HG G ρG g' m α' β' x e hP ν hν c hc k v hatc Θc hΘc
    refine ⟨u, by rw [hL0, hu0], fun Θ hΘ => ?_⟩
    rw [hT HG G ρG _ _ ν hν H0 F ρ R μ ι 2 2 L hLm f f0 c (fun _ => 1) Θ Θc
      (holdsNearOnePair_mono p (holdsNearOnePair_and p hcomp hn) fun σ σ' h γ => by
        rw [h.2, inv_one, mul_one, map_mul, h.1]; group) hΘ hΘc u, hu]
    exact (padicMatrixLinearMap p L).map_zero
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θf, hΘf⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ hf h1
  obtain ⟨u, hu0, hu, hK⟩ := htr Θf hΘf
  obtain ⟨w, hw0, hw⟩ := hrel f z hf hz hat
  obtain ⟨w', hw'0, hm, hm'⟩ := exists_truncMul_inverse _ hw0
  obtain ⟨Θa, hΘa⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ hf hf0
  obtain ⟨Θb, hΘb⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ hf0 hf
  obtain ⟨Θ1, hΘ1⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ hf0 h1
  obtain ⟨Θ2, hΘ2⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ hf0 hf0
  have hi := top_inv p hEX hL hBAS hB hμ hf hΘa hΘb (hw Θa hΘa) hm hm'
  have hu1 : infiniteMatrixMulVec p Θ1 (truncMul w' u) = 0 := by
    rw [hL H0 F ρ R b μ hμ 2 _ _ _ Θb Θf Θ1 hΘb hΘf hΘ1, hi, hu, zero_truncMul, truncMul_zero, add_zero]
  have hu10 : truncMul w' u emptyWord = 1 := by rw [truncMul_emptyWord, hw'0, hu0, one_mul]
  have hin : ∀ v, seriesLinearPart (linZ p L v) ∈ KK p Θ0 := by
    intro v
    obtain ⟨ΘG, hΘG⟩ := hEX HG G ρG _ _ ν hBG hν 2 _ _ (cocycle_const_one p hBG.2.1) (cocycle_const_one p hBG.2.1)
    obtain ⟨-, N, E, k, hE, hsp⟩ := hGN HG G ρG g' m α' β' x e hP ν hν ΘG hΘG
    obtain ⟨t, rfl⟩ := hsp v
    show topLin1 p R (padicMatrixLinearMap p L _) ∈ _
    rw [map_sum, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine top_conj p hEX hL hBAS hB hμ h0 hf0 hΘ1 hΘ2 hu10 hu1 (k l) (w := linZ p L (E l)) ?_
    rw [hT HG G ρG _ _ ν hν H0 F ρ R μ ι 2 2 L hLm f0 f0 (fun _ => 1) (fun _ => 1) Θ2 ΘG
      (holdsNearOnePair_mono p hcomp fun σ σ' h γ => by rw [inv_one, mul_one, one_mul, h]) hΘ2 hΘG, hE]
    exact (padicMatrixLinearMap p L).map_smul _ _
  refine ⟨fun d hd => ?_, fun f' z' hf' hz' hat' Θ hΘ => ?_⟩
  · rw [← hr] at hd
    obtain ⟨γ, rfl⟩ := hd
    rw [← padicMatrix_apply_magnusTruncation p hLm]
    exact hin _
  · obtain ⟨v, hv0, hv⟩ := hrel f' z' hf' hz' hat'
    obtain ⟨Θc, hΘc⟩ := hEX H0 F ρ R b μ hB hμ 2 _ _ hf' hf0
    refine ⟨truncMul (linZ p L v) (truncMul w' u), ?_, ?_, ?_⟩
    · rw [truncMul_emptyWord, hv0, hu10, one_mul]
    · rw [hL H0 F ρ R b μ hμ 2 _ _ _ Θc Θ1 Θ hΘc hΘ1 hΘ, hv Θc hΘc, hu1, zero_truncMul, truncMul_zero, add_zero]
    · rw [seriesLinearPart_truncMul, hv0, hu10, one_smul, one_smul, seriesLinearPart_truncMul, hw'0, hu0, one_smul, one_smul,
        seriesLinearPart_eq_neg_of_truncMul_eq_one p hw0 hw'0 hm]
      have := (KK p Θ0).sub_mem ((KK p Θ0).add_mem hK (hin v)) (hin w)
      convert this using 1
      abel

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
