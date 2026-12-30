import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.LocalSection.FaithfulFieldActions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.SectionAtPoint

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ExtensionsWithSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.SmoothCurveNoNode.LocalSection
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.L1 (IsCurve1)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_section_hodgeTate_jets_weights (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* Γ) {g : ℕ}
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hpc : Continuous pr) (hps : Function.Surjective pr) (hg1 : 1 ≤ g)
    (hX : CrossedProductExtension.IsCurveE p pr.ker.subtype pr (nil pr.ker) g) :
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (H3 : Subgroup (padicInertiaSubgroup p)) (s : G3 →* E) (ρ3 : G3 →* MulAut pr.ker)
      (ρ : H3 →* MulAut pr.ker), Sct p pr s ρ3 ∧ CurveSurfaceGroup.Act p ρ3 ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ OnlyWeightsZeroOne p ρ ∧
      IsCurve1 p ρ3 (nil pr.ker) g := by
  classical
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, Φ, hg, hb, hS, hc, hsu, hk, hσ, hΦi, hΦo, hΦγ, hΦa, hΦs, hε, hν⟩ := hX
  have : CompactSpace pr.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hpc : IsClosed (pr.ker : Set E)).isCompact
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hS V).1 hV
    exact c.elim0
  have hπ : CurveSurfaceGroup.Grp p ∅ π := ⟨hc, hsu, fun γ => (hk γ).trans (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ ∅ γ)⟩
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hcont := action_continuous_of_open_stabilisers pr hpc hps hΓ a Φ hΦo hΦa
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M
  obtain ⟨Ux, hUx, hx⟩ := hcont (algebraMap (RatFunc (Qb p)) M RatFunc.X)
  obtain ⟨Uy, hUy, hy'⟩ := hcont y0
  obtain ⟨G, s, H0, ρ3, ρ, hGle, ha, hs, hfx, hj, hM, hW, -⟩ := ClosedSurfaceTowers.Cv.exists_section_at_point hp π hπ (by omega)
    {algebraMap M (AlgebraicClosure M) (algebraMap (RatFunc (Qb p)) M RatFunc.X),
      algebraMap M (AlgebraicClosure M) y0} (Γ ⊓ Ux ⊓ Uy) ((hΓ.inter hUx).inter hUy)
  have hle : G ≤ Γ := fun σ h => (hGle h).1.1
  let a3 : G →* RingAut M := a.comp (Subgroup.inclusion hle)
  have hsemi : ∀ (σ : G) (c : Qb p), a3 σ (algebraMap (Qb p) M c) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c) :=
    fun σ c => (hσ (Subgroup.inclusion hle σ)).1 c
  have hsa : ∀ (σ : G) (z : M),
      s σ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a3 σ z) := by
    intro σ z
    refine CurveSurfaceGroup.as_ext ((s σ).toRingHom.comp (algebraMap M (AlgebraicClosure M)))
      ((algebraMap M (AlgebraicClosure M)).comp (a3 σ).toRingHom) hy0 (fun c => ?_) ?_ ?_ z
    · exact (hs.1 σ c).trans (congrArg _ (hsemi σ c).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hx (Subgroup.inclusion hle σ) (hGle σ.2).1.2).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hy' (Subgroup.inclusion hle σ) (hGle σ.2).2).symm)
  have hinv : ∀ (σ : G) (z : AlgebraicClosure M), s σ (s σ⁻¹ z) = z := fun σ z => by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hcj : ∀ (σ : G) (γ : GaM M), ∃ γ' : GaM M, ∀ z, γ' (s σ z) = s σ (γ z) := fun σ γ =>
    CurveSurfaceGroup.as_conj (M := M) (s σ) (fun z => by
      obtain ⟨z', hz'⟩ := hs.2.1 σ⁻¹ z
      exact ⟨z', by rw [← hz', hinv]⟩) γ
  obtain ⟨r, hr⟩ := CurveSurfaceGroup.as_restr (M := CrossedProductExtension.Fx π) s fun σ z => ⟨⟨s σ z, by
    rw [IntermediateField.mem_fixedField_iff]
    intro γ' hγ'
    obtain ⟨γ, h1⟩ := hcj σ⁻¹ γ'
    have h2 : π γ = 1 := by rw [hj _ _ _ h1, (MonoidHom.mem_ker.1 hγ' : π γ' = 1), map_one]
    have h3 := (IntermediateField.mem_fixedField_iff _ _).1 z.2 γ h2
    have h4 := hinv σ⁻¹ z
    rw [inv_inv] at h4
    have h5 := h1 (s σ z)
    rw [h4, h3] at h5
    rw [← hinv σ (γ' _), ← h5]⟩, rfl⟩
  have hr' : ∀ (σ : G) (z : CrossedProductExtension.Fx π), ((r σ z : CrossedProductExtension.Fx π) : AlgebraicClosure M) = s σ z :=
    fun σ z => (hr σ z).symm
  have hfixM : ∀ (σ : G) (z : M), (∀ τ : Γ, a τ z = z) →
      r σ (algebraMap M (CrossedProductExtension.Fx π) z) = algebraMap M (CrossedProductExtension.Fx π) z := fun σ z hz => Subtype.ext (by
    rw [hr']
    show s σ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) z
    rw [hsa]
    exact congrArg _ (hz _))
  choose e0 he0 using fun σ : G => hΦs (r σ) (hfixM σ)
  let sH : G →* E :=
    { toFun := e0
      map_one' := hΦi (by rw [he0, map_one, map_one])
      map_mul' := fun σ τ => hΦi (by rw [map_mul, he0, he0, he0, map_mul]) }
  have hsH : ∀ σ : G, Φ (sH σ) = r σ := he0
  have hpr : ∀ σ : G, ((pr (sH σ) : Γ) : padicAbsGaloisGroup p) = σ := by
    intro σ
    have h1 : ∀ z : M, a (pr (sH σ)) z = a3 σ z := fun z => hi (by
      have h2 := congrArg Subtype.val (hΦa (sH σ) z)
      rw [hsH, hr'] at h2
      rw [← hsa]
      exact h2.symm)
    refine AlgEquiv.ext fun c => (algebraMap (Qb p) M).injective ?_
    rw [← (hσ (pr (sH σ))).1 c, h1, hsemi]
  have hsc : Continuous sH := continuous_of_faithful_action Φ hΦi hΦo sH fun z => by
    obtain ⟨U, hU, hU1⟩ := hs.2.2 (z : AlgebraicClosure M)
    refine Filter.mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds (by exact U.one_mem))) ?_
    intro σ hσU
    show Φ (sH σ) z = z
    rw [hsH]
    exact Subtype.ext ((hr' σ z).trans (hU1 σ hσU))
  have hcj2 : ∀ (σ : G) (v : pr.ker), ((ρ3 σ v : pr.ker) : E) = sH σ * (v : E) * (sH σ)⁻¹ := by
    intro σ v
    obtain ⟨γ, rfl⟩ := hsu v
    obtain ⟨γ', h1⟩ := hcj σ γ
    rw [← hj σ γ γ' h1]
    exact lift_conj_galois_action pr.ker.subtype Φ hΦi hΦγ (s σ) (sH σ) (fun z => by rw [hsH]; exact hr' σ z) γ γ' h1
  refine ⟨G, H0, sH, ρ3, ρ, ⟨hsc, hpr, hcj2⟩, ha, hM, hW, M, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, b, ∅, π, a3, ε, hg, hb, hS, hc, hsu, hk, fun z => ?_,
    fun σ => ⟨hsemi σ, fun c => c.elim0, s σ, hsa σ, hj σ⟩, hε, hν⟩
  obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
  exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩

theorem complete_curve_hodgeTate_section : Sec_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g hΓ hπ hsu hg hX
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hπ : IsClosed (π.ker : Set E)).isCompact
  obtain ⟨G, H, s, ρ3, ρ, h1, h2, h3, -, h5⟩ := exists_section_hodgeTate_jets_weights hp π hΓ hπ hsu (by omega) hX
  exact ⟨G, H, s, ρ3, ρ, h1, h2, CurveSurfaceGroup.as_g1 (CurveSurfaceGroup.homologyHodgeTateWeightsLeOne_holds p hp G H π.ker ρ3 ρ g 0 _ h2 h5), h3⟩

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ExtensionsWithSection
