import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CuspSection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Pr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_cusp_section_open_subgroup_atEveryPrime (h : ProPCurveIsomorphisms.InAtEveryPrime p) : CuspSectionOpenSubgroupAtEveryPrime p := by
  classical
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε c0 hX hG1 h3
  obtain ⟨hg, hb, hS, hc, hsu, hk, hcont, hσ, hε, hν⟩ := hX
  have hπ : Grp p S π := ⟨hc, hsu, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  have hP := ((h.grp (Qb p) M (AlgebraicClosure M) S).2.2 F π hπ).1
  choose O γ hO using hν
  have hγ : ∀ c : Fin n, NuO p ε (b c) (O c) (γ c) := fun c => ⟨⟨(hO c).1, (hO c).2.1⟩, (hO c).2.2.2⟩
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M
  obtain ⟨Ux, hUx, hx⟩ := hcont (algebraMap (RatFunc (Qb p)) M RatFunc.X)
  obtain ⟨Uy, hUy, hy'⟩ := hcont y0
  obtain ⟨G, s, hG, hGle, hs, hf, hfx, hsO⟩ := h.sec M (AlgebraicClosure M) S
    {algebraMap M (AlgebraicClosure M) (algebraMap (RatFunc (Qb p)) M RatFunc.X), algebraMap M (AlgebraicClosure M) y0}
    (b c0) (O c0) (G1 ⊓ Ux ⊓ Uy) (hO c0).1 ((hG1.inter hUx).inter hUy)
  have hle : G ≤ G1 := fun σ h => (hGle h).1.1
  let a3 : G →* RingAut M := a.comp (Subgroup.inclusion hle)
  have hsemi : ∀ (σ : G) (c : Qb p), a3 σ (algebraMap (Qb p) M c) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c) :=
    fun σ c => (hσ (Subgroup.inclusion hle σ)).1 c
  have hpl : ∀ (σ : G) (c : Fin n) (z : M), z ∈ (b c).1 ↔ a3 σ z ∈ (b c).1 :=
    fun σ => (hσ (Subgroup.inclusion hle σ)).2.1
  have hsa : ∀ (σ : G) (z : M),
      s σ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a3 σ z) := by
    intro σ z
    refine as_ext ((s σ).toRingHom.comp (algebraMap M (AlgebraicClosure M)))
      ((algebraMap M (AlgebraicClosure M)).comp (a3 σ).toRingHom) hy0 (fun c => ?_) ?_ ?_ z
    · exact (hs.1 σ c).trans (congrArg _ (hsemi σ c).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hx (Subgroup.inclusion hle σ) (hGle σ.2).1.2).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hy' (Subgroup.inclusion hle σ) (hGle σ.2).2).symm)
  obtain ⟨H0, ρ3, ρ, ha, hj⟩ := h.rho M (AlgebraicClosure M) F π S G s hG hπ hs hf
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hX3 : IsCurve1 p ρ3 (fun c => π (γ c)) g := by
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π, a3, ε, hg, hb, hS,
      hc, hsu, hk, fun z => ?_, fun σ => ⟨hsemi σ, hpl σ, s σ, hsa σ, hj σ⟩, hε,
      fun c => ⟨O c, γ c, (hγ c).1.1, (hγ c).1.2, IsConj.refl _, (hγ c).2⟩⟩
    obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩
  obtain ⟨α, β, y, hy, hc0, hM, hE, hH, hW, -⟩ := h.conv hp G H0 F ρ3 ρ g n _ c0 h3 ha hX3
  refine ⟨G, H0, ρ3, ρ, α, β, y, s, hle, fun c => (hO c).2.2.1.symm.trans (hy c), hM, hW, hE, hH, ?_, hπ, hε,
    ⟨hb, hS, fun c => ⟨γ c, ⟨O c, hγ c⟩, hy c⟩⟩, hs, hj, fun τ τ1 e => ?_⟩
  · rw [hc0]
    obtain ⟨e, he1, he2⟩ := h.zp F (π (γ c0)) hP
    refine ⟨e, he1, he2, fun τ => ?_⟩
    let σ : G := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) (s σ) (fun z => ⟨(a3 σ).symm z, by rw [hsa]; simp⟩) (γ c0)
    obtain ⟨t, ht, ht1⟩ := h.mk' M (AlgebraicClosure M) F π ε (b c0) (O c0) (γ c0) γ' σ (a3 σ) (s σ) e hP hπ.1 hε
      (hγ c0) (hsemi σ) (hpl σ c0) (hsa σ) hγ' he1 he2
    rw [ht1 (hsO σ), one_mul, inv_one, mul_one] at ht
    rw [← ha.2.2.2 τ σ rfl, ← hj σ _ _ hγ', ht]
    rfl
  · obtain rfl : τ1 = Subgroup.inclusion hle τ := Subtype.ext e.symm
    refine ⟨hsa τ, ?_⟩
    obtain ⟨T, hT1, hT2⟩ := (hσ (Subgroup.inclusion hle τ)).2.2
    obtain ⟨δ, hδ⟩ := as_quot T (s τ) _ hT1 (hsa τ)
    refine ⟨π δ, fun w => ?_⟩
    obtain ⟨γ, rfl⟩ := hsu w
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) T (fun z => ⟨(a (Subgroup.inclusion hle τ)).symm z, by rw [hT1]; simp⟩) γ
    rw [← hT2 γ γ' hγ', ← map_inv, ← map_mul, ← map_mul]
    refine (hj τ γ _ fun z => ?_).symm
    rw [← hδ, ← hδ, ← hγ']
    simp

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Pr
