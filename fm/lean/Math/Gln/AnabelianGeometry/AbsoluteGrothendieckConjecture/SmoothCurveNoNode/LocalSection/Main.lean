import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.LocalSection.FaithfulFieldActions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.SmoothCurveNoNode.LocalSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conj_conj_eq_of_conj_eq {E : Type} [Group E] (e w t u g : E) (h : t * u * t⁻¹ = e * g * e⁻¹) :
    e * (w * g * w⁻¹) * e⁻¹ = (e * w * e⁻¹ * t * w⁻¹) * (w * u * w⁻¹) * (e * w * e⁻¹ * t * w⁻¹)⁻¹ := by
  have hg : g = e⁻¹ * (t * u * t⁻¹) * e := by rw [h]; group
  rw [hg]
  group

theorem curve_group_section_of_inputs (h : ProPCurveIsomorphisms.In p) : CurveGroupHasMarkedSection p := by
  classical
  intro Γ E _ _ _ _ _ _ pr g n x hΓ hpc hps hX
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, Φ, hg, hb, hS, hc, hsu, hk, hσ, hΦi, hΦo, hΦγ, hΦa, hΦs, hε, hν⟩ := hX
  have : CompactSpace pr.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hpc : IsClosed (pr.ker : Set E)).isCompact
  have hπ : CurveSurfaceGroup.Grp p S π := ⟨hc, hsu, fun γ => (hk γ).trans (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  have hP := ((h.grp (Qb p) M (AlgebraicClosure M) S).2.2 pr.ker π hπ).1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hcont := action_continuous_of_open_stabilisers pr hpc hps hΓ a Φ hΦo hΦa
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M
  obtain ⟨Ux, hUx, hx⟩ := hcont (algebraMap (RatFunc (Qb p)) M RatFunc.X)
  obtain ⟨Uy, hUy, hy'⟩ := hcont y0
  have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M)
  obtain ⟨V0⟩ : Nonempty (Place (Qb p) M) := inferInstance
  obtain ⟨O0, hO0⟩ := (h.pow (Qb p) M (AlgebraicClosure M) ε V0 hε).1
  obtain ⟨G, s, hG, hGle, hs, hf, hfx, -⟩ := h.sec M (AlgebraicClosure M) S
    {algebraMap M (AlgebraicClosure M) (algebraMap (RatFunc (Qb p)) M RatFunc.X),
      algebraMap M (AlgebraicClosure M) y0} V0 O0 (Γ ⊓ Ux ⊓ Uy) hO0 ((hΓ.inter hUx).inter hUy)
  have hle : G ≤ Γ := fun σ h => (hGle h).1.1
  let a3 : G →* RingAut M := a.comp (Subgroup.inclusion hle)
  have hsemi : ∀ (σ : G) (c : Qb p), a3 σ (algebraMap (Qb p) M c) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c) :=
    fun σ c => (hσ (Subgroup.inclusion hle σ)).1 c
  have hpl : ∀ (σ : G) (c : Fin n) (z : M), z ∈ (b c).1 ↔ a3 σ z ∈ (b c).1 :=
    fun σ => (hσ (Subgroup.inclusion hle σ)).2
  have hsa : ∀ (σ : G) (z : M),
      s σ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a3 σ z) := by
    intro σ z
    refine CurveSurfaceGroup.as_ext ((s σ).toRingHom.comp (algebraMap M (AlgebraicClosure M)))
      ((algebraMap M (AlgebraicClosure M)).comp (a3 σ).toRingHom) hy0 (fun c => ?_) ?_ ?_ z
    · exact (hs.1 σ c).trans (congrArg _ (hsemi σ c).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hx (Subgroup.inclusion hle σ) (hGle σ.2).1.2).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hy' (Subgroup.inclusion hle σ) (hGle σ.2).2).symm)
  obtain ⟨H0, ρ3, ρ, ha, hj⟩ := h.rho M (AlgebraicClosure M) pr.ker π S G s hG hπ hs hf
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
  have hX3 : IsCurve1 p ρ3 x g := by
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π, a3, ε, hg, hb,
      hS, hc, hsu, hk, fun z => ?_, fun σ => ⟨hsemi σ, hpl σ, s σ, hsa σ, hj σ⟩, hε, hν⟩
    obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩
  refine ⟨fun c => ?_, G, H0, ρ3, ρ, ⟨hG, by exact continuous_id, sH, hsc, hpr, fun σ v => hcj2 σ v⟩, ha, hX3⟩
  obtain ⟨O, γ, hO1, hO2, hconj, hγr⟩ := hν c
  obtain ⟨w, hw⟩ := isConj_iff.1 hconj
  obtain ⟨u0, hu0c, hu01⟩ := h.zp pr.ker (π γ) hP
  refine ⟨(MulAut.conj w).toMonoidHom.comp u0,
    ((continuous_const.mul continuous_id).mul continuous_const).comp hu0c, ?_, fun e => ?_⟩
  · show w * u0 (Multiplicative.ofAdd 1) * w⁻¹ = x c
    rw [hu01, hw]
  obtain ⟨T, hT⟩ := exists_algebraicClosure_aut_extending (CrossedProductExtension.Fx π) (Φ e)
  have hTM : ∀ z : M, T (algebraMap M (AlgebraicClosure M) z) =
      algebraMap M (AlgebraicClosure M) (a (pr e) z) := fun z => by
    have h1 := hT (algebraMap M (CrossedProductExtension.Fx π) z)
    rw [hΦa] at h1
    exact h1
  obtain ⟨γ', hγ'⟩ := CurveSurfaceGroup.as_conj (M := M) T (fun z => ⟨(a (pr e)).symm z, by rw [hTM]; simp⟩) γ
  obtain ⟨t, ht, -⟩ := h.mk' M (AlgebraicClosure M) pr.ker π ε (b c) O γ γ' (pr e : padicAbsGaloisGroup p) (a (pr e)) T u0
    hP hc hε ⟨⟨hO1, hO2⟩, hγr⟩ (hσ (pr e)).1 ((hσ (pr e)).2 c) hTM hγ' hu0c hu01
  have hk1 := lift_conj_galois_action pr.ker.subtype Φ hΦi hΦγ T e (fun z => (hT z).symm) γ γ' hγ'
  rw [ht] at hk1
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv] at hk1
  refine ⟨⟨e * w * e⁻¹, pr.normal_ker.conj_mem _ w.2 e⟩ * t * w⁻¹, ?_⟩
  rw [← hw]
  exact conj_conj_eq_of_conj_eq e (w : E) (t : E) _ _ hk1

end
end AbsoluteGrothendieck.SmoothCurveNoNode.LocalSection
