import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.FundamentalGroup

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open scoped IntermediateField

variable {K k : Type} [Field K] [Field k] [CharZero k] [Algebra K k] {X : Ext K}

@[reducible] def lawCurve {F : Type} [Field F] [Algebra k F] {S : Set (ValuationSubring F)} (hF : IsCurve k F) (hS : S.Finite) :
    FieldCurve k where
  Ω := AlgebraicClosure F
  F := img k F
  fg := hF.fg_img
  trdeg := hF.trdeg_img
  constants := le_bot_iff.1 fun ⟨_, a, rfl⟩ ha => by
    obtain ⟨b, rfl⟩ := hF.const a ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom k F (AlgebraicClosure F)) (RingHom.injective _)).1
      ((mem_algebraicClosure_iff.1 ha).algHom (img k F).val))
    exact IntermediateField.mem_bot.2 ⟨b, rfl⟩
  algebraic := inferInstance
  cusps := (·.comap (IsScalarTower.toAlgHom k F (AlgebraicClosure F)).equivFieldRange.toRingHom) ⁻¹' S
  finite := hS.preimage fun u _ v _ h => ValuationSubring.ext _ _ fun ⟨_, a, rfl⟩ => SetLike.ext_iff.1 h a

theorem Ext.Realises.model {j : AlgebraicClosure K →ₐ[K] AlgebraicClosure k} {res : Gal k →ₜ* Gal K} (hr : IsRes j res)
    {F : Type} [Field F] [Algebra k F] {S : Set (ValuationSubring F)} (h : X.Realises res F S) : Nonempty (X.toLaw.Model k) := by
  obtain ⟨hF, hS, hp, ι, α, hα, hran, hpr, hc⟩ := h
  let C := lawCurve hF hS
  have he (x : C.Ω) : x ∈ C.F ↔ (AlgEquiv.refl : C.Ω ≃ₐ[k] _) x ∈ (algebraMap F (AlgebraicClosure F)).range := Iff.rfl
  have hpr' (γ) : X.pr (α γ) = res (FunctionField₂.pr F ι γ) := hpr γ _ fun a => (ι_pr ι γ a).symm
  have hk := ker_toPi (S := S) C .refl he fun _ _ => Iff.rfl
  refine ⟨{
    C := C
    θ := ((unr k F S).subtype.comp ι.toRingHom).comp j.toRingHom
    θ_algebraMap x := ?_
    f := α.toMonoidHom.comp (toPi S C .refl he)
    continuous := α.continuous.comp (continuous_toPi C .refl he)
    proj_apply s y := ?_
    ker := ?_
    map := le_antisymm ?_ fun x hx => ?_
    cuspGroups := hc.trans (map_cuspInertiaGroups C .refl he (fun _ _ => Iff.rfl) hF hp _) }⟩
  · change (ι (j (algebraMap K _ x))).1 = _
    rw [j.commutes, IsScalarTower.algebraMap_apply K k, ι.commutes]; rfl
  · change (ι (j (X.pr (α _) y))).1 = s (ι (j y)).1
    rw [hpr', hr.comm, ι_pr, coe_toPi]; rfl
  · rw [MonoidHom.ker_comp_of_injective _ _ hα, ← hk]
    exact inf_eq_left.2 fun s hs => (toPi_mem_geo (S := S) C .refl he s).1 (by rw [MonoidHom.mem_ker.1 hs]; exact one_mem _)
  · rintro _ ⟨s, hs, rfl⟩
    exact (hpr' _).trans (by rw [(pr_eq_one_iff_mem_geometric ι _).2 ((toPi_mem_geo C .refl he s).2 hs), map_one])
  · obtain ⟨γ, rfl⟩ := (hran x).2 ⟨1, (map_one res).trans (MonoidHom.mem_ker.1 hx).symm⟩
    obtain ⟨s, rfl⟩ := toPi_surjective C .refl he γ
    exact ⟨s, (toPi_mem_geo C .refl he s).1 ((pr_eq_one_iff_mem_geometric ι _).1 (hr.inj ((hpr' _).symm.trans
      ((MonoidHom.mem_ker.1 hx).trans (map_one res).symm)))), rfl⟩

theorem isCurve_of_fieldCurve (C : FieldCurve k) : IsCurve k C.F := by
  refine ⟨?_, fun a ha => IntermediateField.mem_bot.1 (C.constants ▸ mem_algebraicClosure_iff.2 ha)⟩
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (C.trdeg ▸ one_ne_zero : Algebra.trdeg k C.F ≠ 0)).transcendental
  have hb : IsTranscendenceBasis k ![t] :=
    (algebraicIndependent_iff_transcendental.2 ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [C.trdeg])
  have : Algebra.IsAlgebraic k⟮t⟯ C.F := by
    have h : Set.range ![t] = {t} := by simp
    exact h ▸ hb.isAlgebraic_field
  have : Algebra.EssFiniteType k C.F := IntermediateField.essFiniteType_iff.2 C.fg
  have : Algebra.EssFiniteType k⟮t⟯ C.F := .of_comp k _ _
  exact ⟨t, ht, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

theorem Ext.realises_of_model [CharZero K] (M : X.toLaw.Model K) :
    X.Realises (.id _) M.C.F {v ∈ M.C.cusps | IsPlace K v} := by
  set S := {v ∈ M.C.cusps | IsPlace K v}
  have hF := isCurve_of_fieldCurve M.C
  have : IsAlgClosure M.C.F M.C.Ω := ⟨inferInstance, inferInstance⟩
  let e₀ := IsAlgClosure.equiv M.C.F M.C.Ω (AlgebraicClosure M.C.F)
  let e := e₀.restrictScalars K
  have he (x : M.C.Ω) : x ∈ M.C.F ↔ e x ∈ (algebraMap M.C.F (AlgebraicClosure M.C.F)).range :=
    ⟨fun h => ⟨⟨x, h⟩, (e₀.commutes _).symm⟩, fun ⟨b, h⟩ => e₀.injective ((e₀.commutes b).trans h) ▸ b.2⟩
  have hS : ∀ V ∈ M.C.places, V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps ↔ (across M.C e V).comap (algebraMap M.C.F _) ∈ S := by
    intro V hV
    have h : (across M.C e V).comap (algebraMap M.C.F _) = V.comap (algebraMap M.C.F M.C.Ω) :=
      ValuationSubring.ext _ _ fun b => (congrArg (· ∈ V) (e₀.symm.commutes b)).to_iff
    exact ⟨fun H => ⟨h ▸ H, (isPlace_comap_iff _).2 ((isPlace_across M.C e V).2 hV)⟩, fun H => h ▸ H.1⟩
  let θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M.C.F := e.toAlgHom.comp ⟨M.θ, M.θ_algebraMap⟩
  let ι : AlgebraicClosure K →ₐ[K] unr K M.C.F S := θ.codRestrict ((unr K M.C.F S).toSubalgebra.restrictScalars K) fun a =>
    mem_unr_of_isAlgebraic S ((Algebra.IsAlgebraic.isAlgebraic a).algHom θ)
  let ρ := toPi S M.C e he
  have hρ : Function.Surjective ρ := toPi_surjective M.C e he
  have hk : ρ.ker = M.C.kernel := ker_toPi M.C e he hS
  have hpr (s) : FunctionField₂.pr M.C.F ι (ρ s) = X.pr (M.f s) := (constantProjection_eq_iff ι _ _).2 fun a => Subtype.ext ((coe_toPi M.C e he s _).trans
    ((galAcross_apply M.C e he s (M.θ a)).trans (congrArg e (M.proj_apply s a).symm)))
  let α : FundamentalGroupOutside K M.C.F S →* X.E := ρ.liftOfSurjective hρ ⟨M.f, hk.le.trans (M.ker.ge.trans inf_le_left)⟩
  have hα (s) : α (ρ s) = M.f s := ρ.liftOfRightInverse_comp_apply ..
  have : T2Space (FundamentalGroupOutside K M.C.F S) := krullTopology_t2
  have hc : Continuous α := ((continuous_toPi M.C e he).isClosedMap.isQuotientMap (continuous_toPi M.C e he) hρ).continuous_iff.2
    (M.continuous.congr fun s => (hα s).symm)
  refine ⟨hF, M.C.finite.subset fun _ h => h.1, fun _ h => h.2, ι, ⟨α, hc⟩, (injective_iff_map_eq_one α).2 fun γ h => ?_,
    fun x => iff_of_true ?_ ⟨_, rfl⟩, fun γ σ h => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := hρ γ
    rw [hα] at h
    exact hk.ge (M.ker.le ⟨h, (toPi_mem_geo M.C e he s).1 ((pr_eq_one_iff_mem_geometric ι _).1 ((hpr s).trans (by rw [h, map_one])))⟩)
  · obtain ⟨γ, hγ⟩ := constantProjection_surjective hF ι (X.pr x)
    obtain ⟨s, rfl⟩ := hρ γ
    obtain ⟨t, -, ht⟩ := M.map.ge (show X.pr (x * (M.f s)⁻¹) = 1 by rw [map_mul, map_inv, ← hpr, hγ, mul_inv_cancel])
    exact ⟨ρ (t * s), (hα _).trans (by rw [map_mul, ht, inv_mul_cancel_right])⟩
  · obtain ⟨s, rfl⟩ := hρ γ
    exact (congrArg X.pr (hα s)).trans ((hpr s).symm.trans ((constantProjection_eq_iff ι _ _).2 h))
  · refine M.cuspGroups.trans (Eq.trans ?_ (map_cuspInertiaGroups M.C e he hS hF (fun _ h => h.2) α).symm)
    rw [show α.comp ρ = M.f from MonoidHom.ext hα]

end SectionsAndComplements.FunctionField₂
