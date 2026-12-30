import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.DifferenceLemmas
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F) [V.Normal]
  [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)] {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) (j : ℕ)

theorem mul_out_inv_mem (y : F) : y * (y : F ⧸ V).out⁻¹ ∈ V := by
  have h : (((y : F ⧸ V).out : F) : F ⧸ V) = y := QuotientGroup.out_eq' _
  have h2 : ((y : F ⧸ V).out)⁻¹ * y ∈ V := QuotientGroup.eq.1 h
  have h3 := (inferInstance : V.Normal).conj_mem _ h2 ((y : F ⧸ V).out)
  simpa [mul_assoc] using h3

def cosetMagnusCoordinate (y : F) (i : (F ⧸ V) × W0 R j) : ℤ_[p] :=
  if (y : F ⧸ V) = i.1 then μ ⟨y * (y : F ⧸ V).out⁻¹, mul_out_inv_mem V y⟩ i.2.1 else 0

theorem mk_mul_out₂ (v : V) (q : F ⧸ V) : (((v : F) * q.out : F) : F ⧸ V) = q := by
  have h : ((v : F) * q.out)⁻¹ * q.out ∈ V := by
    have := (inferInstance : V.Normal).conj_mem _ (V.inv_mem v.2) (q.out)⁻¹
    simpa [mul_assoc] using this
  rw [QuotientGroup.eq.2 h]
  exact QuotientGroup.out_eq' q

theorem cosetMagnusCoordinate_coset (v : V) (q q' : F ⧸ V) (w : W0 R j) :
    cosetMagnusCoordinate p V μ j ((v : F) * q.out) (q', w) = if q = q' then μ v w.1 else 0 := by
  have hq := mk_mul_out₂ V v q
  have e : (⟨(v : F) * q.out * (((v : F) * q.out : F) : F ⧸ V).out⁻¹, mul_out_inv_mem V _⟩ : V) = v :=
    Subtype.ext (by simp only; rw [hq]; group)
  unfold cosetMagnusCoordinate
  rw [e]
  simp only [hq]

theorem cosetMagnusCoordinate_cont (hV : IsOpen (V : Set F)) (hμc : ∀ w, Continuous fun v => μ v w)
    (i : (F ⧸ V) × W0 R j) : Continuous fun y => cosetMagnusCoordinate p V μ j y i := by
  rw [continuous_iff_continuousAt]
  intro y0
  set q : F ⧸ V := (y0 : F ⧸ V)
  have hemb : Topology.IsOpenEmbedding fun v : V => (v : F) * q.out :=
    (Homeomorph.mulRight q.out).isOpenEmbedding.comp hV.isOpenEmbedding_subtypeVal
  set v0 : V := ⟨y0 * q.out⁻¹, mul_out_inv_mem V y0⟩
  have hv0 : (v0 : F) * q.out = y0 := by simp [v0]
  have hc : Continuous ((fun y => cosetMagnusCoordinate p V μ j y i) ∘ fun v : V => (v : F) * q.out) := by
    have : ((fun y => cosetMagnusCoordinate p V μ j y i) ∘ fun v : V => (v : F) * q.out) =
        fun v => if q = i.1 then μ v i.2.1 else 0 := by
      funext v; exact cosetMagnusCoordinate_coset p V μ j v q i.1 i.2
    rw [this]
    split_ifs
    · exact hμc _
    · exact continuous_const
  have := (hemb.continuousAt_iff (x := v0)).1 hc.continuousAt
  rwa [hv0] at this

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
