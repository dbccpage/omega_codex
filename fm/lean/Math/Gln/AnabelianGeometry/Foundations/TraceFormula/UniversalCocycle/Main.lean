import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Conjugation

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula

theorem finiteLevelCocycleTrace_of_parts (hB : UniversalCocycleExists) (hC : StC) (hDr : AugmentationOnUniversalCocycle) (hDp : StDp) (hDt : AugmentationSequenceTrace) (hE : StE)
    (hF : StF) : PadicSections.G.TraceFormulaFiniteLevelParts.FiniteLevelCocycleTrace := by
  classical
  intro l _ D _ _ _ _ _ d x hP hFr α hα hα' U hN hUo hS k _ _ hk M _ _ _ _ _ _ ρ Φ hρU hΦ T hT
  have hfin : Finite (D ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  letI : Fintype (D ⧸ U) := Fintype.ofFinite _
  obtain ⟨Dc, hDc⟩ := hB l D d x hP hFr U hUo
  obtain ⟨s, hs, hsD⟩ := hC l D d x hFr.1 U hUo Dc hDc α hα hα' hS
  obtain ⟨hεD, hrange, hεlt, hεs⟩ := hDr l D d x hFr.1 U hUo Dc hDc α hS s hs hsD
  let ρP := mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs
  let ρM := mkRep (qAut α U hS) (rhoBar ρ U hρU) Φ (semi_rhoBar ρ U hρU α hS Φ hΦ)
  let ε := generatorBoundaryMap l U x
  have hεG : ∀ g, ε ∘ₗ ρP g = permRep ℤ_[l] (qAut α U hS) g ∘ₗ ε :=
    intertwine_of_gen ρP (permRep ℤ_[l] (qAut α U hS)) ε
      (fun q => by simp only [ρP, permRep, mkRep_inl]; exact hεlt q)
      (by simp only [ρP, permRep, sSig, mkRep_one]; exact hεs)
  have hNst : ∀ g, ∀ p ∈ LinearMap.ker ε, ρP g p ∈ LinearMap.ker ε := by
    intro g p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have := congrArg (fun f => f p) (hεG g)
    simp only [LinearMap.comp_apply] at this
    rw [this, hp, map_zero]
  let ρN := subRep ρP (LinearMap.ker ε) hNst
  have hA := twistedConjugacy_holds D α U hS
  have hFiniteAdelicSubgroup : Finite (sGam (D ⧸ U) (qAut α U hS)) :=
    Finite.of_surjective (fun q : D ⧸ U => (⟨SemidirectProduct.inl q, q, rfl⟩ : sGam _ _))
      (fun γ => ⟨(γ : SG (D ⧸ U) (qAut α U hS)).left, Subtype.ext (sGam_eq α U hS γ).symm⟩)
  letI : Fintype (sGam (D ⧸ U) (qAut α U hS)) := Fintype.ofFinite _
  refine ⟨SG (D ⧸ U) (qAut α U hS), inferInstance, ((D ⧸ U) × Fin d → ℤ_[l]),
    LinearMap.ker ε, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sGam (D ⧸ U) (qAut α U hS), inferInstance, sGam_normal _ _, ρP, ρN, ρM,
    sSig (D ⧸ U) (qAut α U hS), twistedClassLift α U hS, ?_, ?_, ?_, ?_, hA.1, hA.2.1, hA.2.2, ?_, ?_⟩
  · let eq : sGam (D ⧸ U) (qAut α U hS) ≃ D ⧸ U :=
      { toFun := fun γ => (γ : SG (D ⧸ U) (qAut α U hS)).left
        invFun := fun q => ⟨(SemidirectProduct.inl q : SG (D ⧸ U) (qAut α U hS)), q, rfl⟩
        left_inv := fun γ => Subtype.ext (sGam_eq α U hS γ).symm
        right_inv := fun q => rfl }
    refine ⟨Fin d, inferInstance,
      (Pi.basisFun ℤ_[l] ((D ⧸ U) × Fin d)).reindex (eq.prodCongr (Equiv.refl (Fin d))).symm, ?_⟩
    intro γ δ i
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.prodCongr_apply, Pi.basisFun_apply,
      Equiv.refl_apply, Prod.map]
    have hρ : ρP γ = leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) (γ : SG (D ⧸ U) (qAut α U hS)).left := by
      dsimp only [ρP]; rw [sGam_eq α U hS γ, mkRep_inl, SemidirectProduct.left_inl]
    have hm : ((γ * δ : sGam (D ⧸ U) (qAut α U hS)) : SG (D ⧸ U) (qAut α U hS)).left =
        (γ : SG (D ⧸ U) (qAut α U hS)).left * (δ : SG (D ⧸ U) (qAut α U hS)).left := by
      rw [Subgroup.coe_mul, sGam_eq α U hS γ, sGam_eq α U hS δ, ← map_mul]
      simp only [SemidirectProduct.left_inl]
    rw [hρ]
    convert leftTranslationProdRep_single (R := ℤ_[l]) (ι := Fin d) ((γ : SG (D ⧸ U) (qAut α U hS)).left) (eq δ, i) using 2
    · congr
      funext a b; exact Subsingleton.elim _ _
    · exact Prod.ext hm rfl
  · intro γ
    have hsurj : Function.Surjective (aug ℤ_[l] (D ⧸ U)) := fun r =>
      ⟨Pi.single 1 r, by simp [aug]⟩
    have := hDt l _ _ ε (aug ℤ_[l] (D ⧸ U)) hsurj hrange (ρP (sSig (D ⧸ U) (qAut α U hS) * (γ : SG (D ⧸ U) (qAut α U hS)))⁻¹)
      (permRep ℤ_[l] (qAut α U hS) (sSig (D ⧸ U) (qAut α U hS) * (γ : SG (D ⧸ U) (qAut α U hS)))⁻¹) (hεG _) (aug_perm _ _ _) (hNst _)
    rw [this, hDp l (D ⧸ U) (qAut α U hS) γ]
    show _ + _ - 1 = LinearMap.trace ℤ_[l] _ ((ρP _).restrict (hNst _)) - 1 + _
    ring_nf
    congr
  · exact mkRep_one _ _ _
  · intro γ
    dsimp only [ρM]
    rw [map_mul, sSig, mkRep_one, sGam_eq α U hS γ, mkRep_inl]
    conv_lhs => rw [← QuotientGroup.out_eq' ((γ : SG (D ⧸ U) (qAut α U hS)).left)]
    rw [rhoBar_mk]
    ext v
    simp [twistedClassLift, hΦ]
  · intro γ m
    have hfu : ∀ u ∈ U, ρP (sSig (D ⧸ U) (qAut α U hS) * (γ : SG (D ⧸ U) (qAut α U hS)))⁻¹ (Dc u) =
        Dc (twConj α (twistedClassLift α U hS γ) u) := by
      intro u hu
      have hw : α.symm u ∈ U := (hS _).2 (by simpa using hu)
      have h1 : s.symm (Dc u) = Dc (α.symm u) := by
        rw [LinearEquiv.symm_apply_eq, hsD, MulEquiv.apply_symm_apply]
      dsimp only [ρP]
      rw [mul_inv_rev, map_mul, Module.End.mul_apply, mkRep_sig_inv, h1, sGam_eq α U hS γ,
        ← map_inv, mkRep_inl]
      have h2 : leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) ((γ : SG (D ⧸ U) (qAut α U hS)).left)⁻¹ =
          quotientTranslationRep ℤ_[l] U d ((γ : SG (D ⧸ U) (qAut α U hS)).left.out)⁻¹ := by
        ext p c; simp [quotientTranslationRep_apply]
      rw [h2, universalCocycle_conj hDc _ _ hw]
      congr 1
      simp [twConj, twistedClassLift, mul_assoc]
    exact hE l D d x hFr.1 U hUo Dc hDc α hα' hS (twistedClassLift α U hS γ)
      (ρP (sSig (D ⧸ U) (qAut α U hS) * (γ : SG (D ⧸ U) (qAut α U hS)))⁻¹) hfu
      (hNst _) m
  · exact hF l D d x hFr.1 U hUo Dc hDc α hα hα' hS s hs hsD k hk M ρ Φ hρU hΦ T hT

end SemidirectIntRepresentation
end G
end PadicSections
