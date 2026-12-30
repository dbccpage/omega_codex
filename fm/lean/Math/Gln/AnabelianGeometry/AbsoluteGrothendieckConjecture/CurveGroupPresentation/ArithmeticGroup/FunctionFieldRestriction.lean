import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ArtinTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Assembly.Existence

namespace AbsoluteGrothendieck.CurveGroupType.ArithmeticGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

theorem exists_continuous_surjective_restriction {M0 M Ω : Type} [Field M0] [Field M] [Field Ω] [Algebra M0 M] [Algebra M Ω] [Algebra M0 Ω]
    [IsScalarTower M0 M Ω] [IsGalois M0 Ω] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] (a : Γ →* RingAut M) (hi : Function.Injective a)
    (hO : ∀ z : M, IsOpen {σ : Γ | a σ z = z})
    (hF : ∀ z : M, (∀ σ : Γ, a σ z = z) → z ∈ Set.range (algebraMap M0 M))
    (hM : ∀ (σ : Γ) (m : M0), a σ (algebraMap M0 M m) = algebraMap M0 M m) :
    ∃ r : (Ω ≃ₐ[M0] Ω) →* Γ, Continuous r ∧ Function.Surjective r ∧
      ∀ (T : Ω ≃ₐ[M0] Ω) (z : M), T (algebraMap M Ω z) = algebraMap M Ω (a (r T) z) := by
  have hG : IsGalois M0 M := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO hF
  have hb : Function.Bijective (ProfiniteSurfaceGroupLocal.CompactGroupGalois.actionToAlgEquiv hM) := by
    refine ⟨fun σ τ h => hi (RingEquiv.ext fun z => ?_), fun δ => ?_⟩
    · exact congrArg (fun e : M ≃ₐ[M0] M => e z) h
    · obtain ⟨f, hf⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv hO hF hM δ
      exact ⟨f, AlgEquiv.ext hf⟩
  let φ : Γ ≃* (M ≃ₐ[M0] M) := MulEquiv.ofBijective _ hb
  have hφ : Continuous φ.toEquiv.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) (ProfiniteSurfaceGroupLocal.CompactGroupGalois.continuous_actionToAlgEquiv hO hM)
  let s : (Ω ≃ₐ[M0] Ω) →* (M ≃ₐ[M0] M) := AlgEquiv.restrictNormalHom M
  have hs : ∀ (T : Ω ≃ₐ[M0] Ω) (z : M), algebraMap M Ω (s T z) = T (algebraMap M Ω z) :=
    fun T z => AlgEquiv.restrictNormal_commutes T M z
  have hc : Continuous s := CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun T z =>
    Filter.mem_of_superset ((CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (M := M0) (algebraMap M Ω z) (T (algebraMap M Ω z))).mem_nhds rfl)
      fun T' h => (algebraMap M Ω).injective (by rw [hs, hs]; exact h)
  refine ⟨φ.symm.toMonoidHom.comp s, hφ.comp hc,
    φ.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ω), fun T z => ?_⟩
  rw [← hs]
  exact congrArg (fun e : M ≃ₐ[M0] M => algebraMap M Ω (e z)) (φ.apply_symm_apply (s T)).symm

theorem mem_inertiaClosure_of_semilinear_conj {k M G : Type} [Field k] [Field M] [Algebra k M] [Group G]
    (S : Finset (Place k M)) (s : G →* RingAut (AlgebraicClosure M)) (a : G →* RingAut M)
    (ha : ∀ (σ : G) (z : M), s σ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a σ z))
    (hk : ∀ (σ : G) (c : k), ∃ c' : k, a σ (algebraMap k M c) = algebraMap k M c')
    (hf : ∀ V ∈ S, ∀ (σ : G) (z : M), z ∈ V.1 ↔ a σ z ∈ V.1)
    (σ : G) (γ γ' : GaM M) (h : ∀ z : AlgebraicClosure M, γ' (s σ z) = s σ (γ z))
    (hγ : ProfiniteSurfaceGroupLocal.InAll S γ) : ProfiniteSurfaceGroupLocal.InAll S γ' := by
  obtain ⟨c, hc⟩ := CurveSurfaceGroup.exists_conjugation_action s fun σ z => ⟨_, ha σ z⟩
  have e : γ' = c σ γ := AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := (s σ).surjective z
    rw [h, hc]
  have hc1 : Continuous (c σ) := CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun δ z => by
    obtain ⟨z, rfl⟩ := (s σ).surjective z
    refine Filter.mem_of_superset ((CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (M := M) z (δ z)).mem_nhds rfl) fun δ' h' => ?_
    show c σ δ' (s σ z) = c σ δ (s σ z)
    rw [hc, hc, show δ' z = δ z from h']
  rw [e]
  intro N hN hNo hU
  refine hγ (N.comap (c σ).toMonoidHom) (hN.comap _) (hNo.preimage hc1) fun V O δ hV hδ => ?_
  let W : Place k M := ⟨V.1.comap (a σ⁻¹).toRingHom, fun r => by
    obtain ⟨r', hr⟩ := hk σ⁻¹ r
    show a σ⁻¹ _ ∈ V.1
    rw [hr]
    exact V.2.1 _, fun h => V.2.2 (by
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨z, rfl⟩ := (a σ⁻¹).surjective z
      have h' : z ∈ V.1.comap (a σ⁻¹).toRingHom := by rw [h]; exact ValuationSubring.mem_top z
      exact h')⟩
  have hi' : ∀ z : AlgebraicClosure M, s σ⁻¹ (s σ z) = z := ProfiniteSurfaceGroupLocal.CompactGroupGalois.ringAutAction_inv_apply_apply s σ
  refine hU W (O.comap (s σ⁻¹).toRingHom) (c σ δ) (fun hW => hV ?_) ⟨?_, fun z => ?_⟩
  · have : V = W := Subtype.ext (ValuationSubring.ext _ _ fun z => by
      obtain ⟨z, rfl⟩ := (a σ⁻¹).surjective z
      exact hf W hW σ⁻¹ z)
    exact this ▸ hW
  · ext z
    show s σ⁻¹ (algebraMap M (AlgebraicClosure M) z) ∈ O ↔ a σ⁻¹ z ∈ V.1
    rw [ha, ← hδ.1]
    rfl
  · obtain ⟨z, rfl⟩ := (s σ).surjective z
    show s σ⁻¹ (s σ z) ∈ O ↔ s σ⁻¹ (c σ δ (s σ z)) ∈ O
    rw [hc, hi', hi']
    exact hδ.2 z

end
end AbsoluteGrothendieck.CurveGroupType.ArithmeticGroup
