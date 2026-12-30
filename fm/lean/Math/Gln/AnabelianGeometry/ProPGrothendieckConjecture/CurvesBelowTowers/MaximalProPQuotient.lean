import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
section
variable {p : ℕ} {k M Ω Ω' : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [Field Ω'] [Algebra M Ω']
theorem ine_autCongr (e : Ω ≃ₐ[M] Ω') {V : Place k M} {O : ValuationSubring Ω} {δ : Ω ≃ₐ[M] Ω} (h : Ine V O δ) :
    Ine V (O.comap (e.symm : Ω' →+* Ω)) (AlgEquiv.autCongr e δ) := by
  refine ⟨?_, fun z => ?_⟩
  · rw [← h.1]
    ext z
    simp [ValuationSubring.mem_comap]
  · simpa [ValuationSubring.mem_comap, AlgEquiv.autCongr_apply] using h.2 (e.symm z)
theorem inG_autCongr₂ [Algebra.IsIntegral M Ω] (e : Ω ≃ₐ[M] Ω') {S : Finset (Place k M)} {γ : Ω ≃ₐ[M] Ω} (h : FixesMaxProPUnramifiedExtension p S γ) :
    FixesMaxProPUnramifiedExtension p S (AlgEquiv.autCongr e γ) := by
  intro N hN hO he hI
  refine h (N.comap (AlgEquiv.autCongr e).toMonoidHom) (hN.comap _) (hO.preimage (continuous_autCongr₂ e)) ?_
    fun V O δ hV hδ => hI V _ _ hV (ine_autCongr e hδ)
  rwa [Subgroup.index_comap_of_surjective _ (AlgEquiv.autCongr e).surjective]
theorem maxProPQuotient_comp_autCongr [Algebra.IsIntegral M Ω] [Algebra.IsIntegral M Ω'] (e : Ω ≃ₐ[M] Ω') {S : Finset (Place k M)}
    {F : Type} [Group F] [TopologicalSpace F] {π : (Ω' ≃ₐ[M] Ω') →* F} (h : Grp p S π) :
    Grp p S (π.comp (AlgEquiv.autCongr e).toMonoidHom) := by
  refine ⟨h.1.comp (continuous_autCongr₂ e), h.2.1.comp (AlgEquiv.autCongr e).surjective, fun γ => (h.2.2 _).trans ⟨fun h1 => ?_, inG_autCongr₂ e⟩⟩
  have h2 := inG_autCongr₂ e.symm h1
  rw [← AlgEquiv.autCongr_symm] at h2
  exact (AlgEquiv.autCongr e).symm_apply_apply γ ▸ h2
theorem eq_one_of_kills_inertia_of_mem_unramifiedKernel [Fact p.Prime] {S : Finset (Place k M)} {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    (t : (Ω ≃ₐ[M] Ω) →* P) (ht : IsLocallyConstant t) (hI : ∀ V O δ, V ∉ S → Ine V O δ → t δ = 1) {γ : Ω ≃ₐ[M] Ω}
    (h : FixesMaxProPUnramifiedExtension p S γ) : t γ = 1 := by
  refine h t.ker inferInstance (ht.isOpen_fiber 1) ?_ hI
  rw [Subgroup.index_ker]
  exact IsPGroup.iff_card.1 (hP.to_subgroup _)
end

theorem pk : CurvesBelowTowersStatements.AllPrimesProPKernelProperty := by
  intro p _ k _ _ _ M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π0 S ⟨ι⟩ h0
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : Algebra.IsAlgebraic M Ω := IsAlgClosure.isAlgebraic
  have hπ := maxProPQuotient_comp_autCongr (IsAlgClosure.equiv M (AlgebraicClosure M) Ω) h0
  generalize π0.comp (AlgEquiv.autCongr (IsAlgClosure.equiv M (AlgebraicClosure M) Ω)).toMonoidHom = π at hπ
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  have hcard : Cardinal.mk k ≤ Cardinal.continuum := CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E S.card (fun c => (S.equivFin.symm c : Place k M)) S ρ hcard
    ⟨Subtype.val_injective.comp S.equivFin.symm.injective, fun V =>
      ⟨fun hV => ⟨S.equivFin ⟨V, hV⟩, by simp⟩, fun ⟨c, hc⟩ => hc ▸ (S.equivFin.symm c).2⟩⟩ ⟨hc, hs, hk⟩
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπ.1 fun γ h =>
    (hπ.2.2 γ).2 fun N h1 h2 _ h4 => (hk γ).1 h N h1 h2 h4
  refine ⟨fun i => q (α i), fun i => q (β i), fun c => q (x c), by rw [← as_rel_map, hE.1, map_one], ?_⟩
  intro P _ _ hP a b ξ hr
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, hu⟩ := hE.2 P a b ξ hr
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have hl : IsLocallyConstant (t.comp ρ) := h1.comp_continuous hc
  obtain ⟨s, hsc, hsπ⟩ := as_lift π (t.comp ρ) hπ.1 hπ.2.1 hl.continuous fun γ h =>
    eq_one_of_kills_inertia_of_mem_unramifiedKernel hP _ hl (fun V O δ hV hδ => by
      rw [MonoidHom.comp_apply, (hk δ).2 fun N _ _ h4 => h4 V O δ hV hδ, map_one]) ((hπ.2.2 γ).1 h)
  have hst : ∀ y, s (q y) = t y := fun y => by
    obtain ⟨γ, rfl⟩ := hs y
    rw [hqπ, hsπ]; rfl
  refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 hsc, fun i => (hst _).trans (h2 i), fun i => (hst _).trans (h3 i),
    fun c => (hst _).trans (h4 c)⟩, ?_⟩
  rintro s' ⟨k1, k2, k3, k4⟩
  have e := hu (s'.comp q) ⟨k1.comp_continuous hq, k2, k3, k4⟩
  ext y
  obtain ⟨γ, rfl⟩ := hπ.2.1 y
  rw [← hqπ, hst, ← e]; rfl
end ProPGrothendieck
