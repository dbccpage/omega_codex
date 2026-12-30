import Gln.Functoriality.TensorProducts.ExactParameter.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer (rt)
open SymplecticTransfer.LB (fx)
open LocalHarmonicAnalysis.Jac (Inv)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam GLFiniteAdeles)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule AtI Fin' Pre)
open AutomorphicRepComparison.ScalarSubquotient (Stab IsIrreducibleSubquotient Line)
open InducedModule (AdelicLeviFunction AdelicLevi slc finiteVectorTensor globalInducedModule finitePlaceProjection GenBy IsFinitelyGeneratedGK)
open InducedModule.IsotypicModuleQuotient (SmV localRightTranslationRep)
open RamanujanSelberg (GK Pl cj capelli)
open CompactSubgroupAverage (av)
namespace LocalLanglandsQuotient
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac InducedModule.IsotypicModuleQuotient in
theorem ex_irr {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {E P : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup P] [Module ℂ P] {τ : Representation ℂ G E} {σ : Representation ℂ G P} {V₀ V₁ : Submodule ℂ E}
    (h0 : Inv τ V₀) (h1 : Inv τ V₁) (hV₁ : V₁ ≤ SmV τ) {I : Submodule ℂ P} (hI : Inv σ I) (hIs : I ≤ SmV σ)
    (hJ : ∀ f ∈ V₁, ∃ J : Subgroup G, IsCompact (J : Set G) ∧ (∀ j ∈ J, τ j f = f) ∧ FiniteDimensional ℂ (fx (sub σ I hI) J))
    {𝒟 : Set ((V₁ ⧸ V₀.comap V₁.subtype) →ₗ[ℂ] (V₁ ⧸ V₀.comap V₁.subtype))}
    (hD : ∀ U, Inv (qR h0 h1) U → (∀ D ∈ 𝒟, ∀ x ∈ U, D x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hc : ∀ D ∈ 𝒟, ∀ g x, D (qR h0 h1 g x) = qR h0 h1 g (D x)) {f} (hf1 : f ∈ V₁) (hf0 : f ∉ V₀) {s} (α : Fin s → P →ₗ[ℂ] E)
    (hα : ∀ l g, ∀ F ∈ I, α l (σ g F) = τ g (α l F)) (hfS : f ∈ PartialImageSum α I s) :
    ∃ (N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)) (hN : Inv (qR h0 h1) N'), SymplecticTransfer.Irred (sub _ N' hN) ∧ SymplecticTransfer.Smooth (sub _ N' hN) := by
  obtain ⟨J, hJc, hJf, hfd⟩ := hJ f hf1
  have hs1 : SymplecticTransfer.Smooth (sub τ V₁ h1) := smooth_of h1 hV₁
  have hsX : SymplecticTransfer.Smooth (qR h0 h1) := smooth_quo hs1 _
  have hx₀ : (V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩ ∈ fx (qR h0 h1) J := fun j hj => by
    rw [qR_mk]; congr 2; exact hJf j hj
  have h0' : (V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩ ≠ 0 := fun e => hf0
    ((Submodule.Quotient.mk_eq_zero (V₀.comap V₁.subtype) (x := ⟨f, hf1⟩)).1 (by rwa [Submodule.mkQ_apply] at e))
  have hB : Inv (sub τ V₁ h1) ((PartialImageSum α I s).comap V₁.subtype) := fun g x hx => inv_Asum_of_equivariant hI hα s g _ hx
  have hgen : gen (qR h0 h1) {(V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩} ≤
      ((PartialImageSum α I s).comap V₁.subtype).map (V₀.comap V₁.subtype).mkQ :=
    gen_le ((eqOn_mkQ _).map hB le_top) (by
      rintro _ rfl; exact ⟨⟨f, hf1⟩, hfS, rfl⟩)
  have fdS := finiteDimensional_Asum_inf_fx hI hIs hα hJc hfd
  have hle : gen (qR h0 h1) {(V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩} ⊓ fx (qR h0 h1) J ≤
      (((PartialImageSum α I s).comap V₁.subtype) ⊓ fx (sub τ V₁ h1) J).map (V₀.comap V₁.subtype).mkQ := by
    rintro y ⟨hy, hyf⟩
    have e : EqOn (sub τ V₁ h1) (qR h0 h1) ((PartialImageSum α I s).comap V₁.subtype) (V₀.comap V₁.subtype).mkQ :=
      fun g x _ => eqOn_mkQ _ g x trivial
    obtain ⟨x, hxB, hxf, rfl⟩ := e.fx hs1 hJc hB hsX hyf (hgen hy)
    exact ⟨x, ⟨hxB, hxf⟩, rfl⟩
  have h2 : (((PartialImageSum α I s).comap V₁.subtype) ⊓ fx (sub τ V₁ h1) J).map V₁.subtype ≤ PartialImageSum α I s ⊓ fx τ J := by
    rintro _ ⟨x, ⟨hx, hxf⟩, rfl⟩
    exact ⟨hx, fun j hj => congrArg Subtype.val (hxf j hj)⟩
  have := Submodule.finiteDimensional_of_le h2
  have := LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective V₁.subtype Subtype.val_injective
    (((PartialImageSum α I s).comap V₁.subtype) ⊓ fx (sub τ V₁ h1) J)).symm
  have hfdX := Submodule.finiteDimensional_of_le hle
  obtain ⟨N', hN, hNle, hirr⟩ := exists_irr hsX hJc hD hc hx₀ h0' hfdX
  exact ⟨N', hN, hirr, smooth_sub hsX hN⟩
theorem exponent_unique₂ {x : WeilDeligneTheory.Pt} {m : ℕ} {σ : Rp (GLv (Fin m) x.v)} (s : SC σ) {t t' : ℝ} (e : HasCentralExponent₄ σ t) (e' : HasCentralExponent₄ σ t') : t = t' := by
  obtain ⟨ω, c⟩ := AutomorphicRepresentationsGL.Lt.exists_isLocalCentralCharacter s.2.1
  have h := (e ω c (SymplecticTransfer.unif x.v)).symm.trans (e' ω c (SymplecticTransfer.unif x.v))
  rw [SymplecticTransfer.norm_unif] at h
  have q := SymplecticTransfer.one_lt_residueCard₇ (v := x.v)
  have := Real.rpow_right_inj (inv_pos.2 (zero_lt_one.trans q)) (inv_lt_one_of_one_lt₀ q).ne |>.1 h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 s.1.ne') this
end LocalLanglandsQuotient
open InducedModule.IsotypicModuleQuotient in
theorem localComponent_holds : LocalComponentIsQuotientOfInduced := by
  rintro K _ _ N W V v β Δ hg hI hF ⟨α, hα, F, hF1, hF0⟩
  have h0 : Inv (localRightTranslationRep v) W := fun g a ha => AutomorphicRepComparison.LocalComponent.rtF hI.1 g a ha
  have h1 : Inv (localRightTranslationRep v) V := fun g a ha => AutomorphicRepComparison.LocalComponent.rtF hI.2.1 g a ha
  have hsm := smV (v := v) InducedModule.placeStructure_holds hF
  have hS : ∀ φ ∈ V, RankinSelbergTheory.Sm φ := fun φ hφ => (hF φ hφ).sm
  obtain ⟨N', hN, hirr, hsmo⟩ := LocalLanglandsQuotient.ex_irr h0 h1 hsm (invariant_smoothInduction (β := β) (ρ := Δ)) smoothInduction_le_smoothVectors (exJ hsm invariant_smoothInduction (finiteDimensional_fixed_smoothInduction hg))
    (dop_irreducible_of_irrS hI hS h0 h1) (dop_comm_of_inv h0 h1) (hα F hF1).1 hF0 (fun _ : Fin 1 => α) (fun _ g F hF => (hα F hF).2 g)
    (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem one_pos ⟨F, hF1, rfl⟩))
  have := hirr.1
  obtain ⟨TL, a, b⟩ := lift_of h0 h1 hN
  obtain ⟨T', hT'⟩ := exists_equivariant_surjection_subquotient h0 h1 hN hirr (dop_irreducible_of_irrS hI hS h0 h1) (dop_comm_of_inv h0 h1) (invariant_smoothInduction (β := β) (ρ := Δ))
    (fun g F hF => (hα F hF).2 g) (by rintro _ ⟨F, hF, rfl⟩; exact (hα F hF).1) fun h => hF0 (h ⟨F, hF1, rfl⟩)
  exact ⟨⟨N', LocalHarmonicAnalysis.Jac.sub _ N' hN⟩, ⟨hsmo, hirr⟩, ⟨TL, a, b⟩, T', hT'.1, hT'.2⟩
theorem langlandsQuotient_holds : LanglandsQuotientProperties := by
  rintro S x n β Δ ⟨t, an, h⟩
  have P := (LocalLanglandsCorrespondence.recs.locP S).ht
  choose m σ k s e using h
  have g : ∀ i, (Δ i).Good := fun i => AutomorphicRepresentationsGL.Lt.good_fin (s i).2.1
  have : ∀ i, ∃ a, rec' x _ (Δ i) = {((a, k i), t i)} := fun i => by
    obtain ⟨a, t', r⟩ := ((AutomorphicRepresentationsGL.Lc.isRec P x).sc _ (σ i) ⟨⟨0, (s i).1.1⟩⟩ (s i).1.2.1).1 (s i).1.2.2
    rw [LocalLanglandsQuotient.exponent_unique₂ (s i).1 (e i) (AutomorphicRepresentationsGL.Lt.expo LocalCoefficients.wlf P (s i).1.2.1 r)]
    exact ⟨a, (AutomorphicRepresentationsGL.Red.rec_reidx P _ (g i)).symm.trans (AutomorphicRepresentationsGL.Lt.seg_rec P (s i) r)⟩
  choose a ha using this
  refine ⟨g, fun ρ gρ q => ?_⟩
  rw [(AutomorphicRepresentationsGL.Lc.isRec P x).lang n β Δ (fun i => ((a i, k i), t i)) ρ (fun i => ⟨g i, ha i⟩) (AutomorphicRepresentationsGL.Lc.noPrec an) gρ q]
  exact Finset.sum_congr rfl fun i _ => (ha i).symm
namespace LocalLanglandsQuotient
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {v : Pl K} {β : SymplecticTransfer.Blocks N} {Δ : ∀ i, Rp (GLv (β.B i) v)}
  {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle}
theorem whittaker_eq_image_induced (h : ∃ Λ ≠ 0, WhF (parabolicProduct β Δ) ψ Λ ∧ ∀ Λ', WhF (parabolicProduct β Δ) ψ Λ' → ∃ c : ℂ, Λ' = c • Λ) :
    ∃ A : (GLv (Fin N) v → _) →ₗ[ℂ] (GLv (Fin N) v → ℂ), (ParabolicInducedSpace β Δ 0).map A = Submodule.span ℂ (Wh (parabolicProduct β Δ) ψ) ∧
      ∀ F ∈ ParabolicInducedSpace β Δ 0, ∀ g, A (rt g F) = rt g (A F) := by
  obtain ⟨Λ, -, w, u⟩ := h
  let A₀ : ParabolicInducedSpace β Δ 0 →ₗ[ℂ] (GLv (Fin N) v → ℂ) := LinearMap.pi fun g => Λ ∘ₗ (parabolicProduct β Δ).π g
  obtain ⟨A, e⟩ := LinearMap.exists_extend A₀
  have eA : ∀ F (hF : F ∈ ParabolicInducedSpace β Δ 0), A F = fun g => Λ ((parabolicProduct β Δ).π g ⟨F, hF⟩) := fun F hF => LinearMap.congr_fun e ⟨F, hF⟩
  refine ⟨A, le_antisymm ?_ (Submodule.span_le.2 ?_), fun F hF g => ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact Submodule.subset_span ⟨Λ, w, ⟨F, hF⟩, eA F hF⟩
  · rintro _ ⟨Λ', w', y, rfl⟩
    obtain ⟨c, rfl⟩ := u Λ' w'
    refine Submodule.smul_mem _ c (x := fun g => Λ ((parabolicProduct β Δ).π g y)) ⟨y.1, y.2, eA _ _⟩
  · rw [eA F hF, eA _ (AutomorphicComparison.rightInvariant_parabolicInducedSpace β Δ 0 g F hF)]
    funext x
    show Λ _ = Λ ((parabolicProduct β Δ).π (x * g) _)
    rw [map_mul]; rfl
theorem gen_img {Y : Type} [AddCommGroup Y] [Module ℂ Y] {I : Submodule ℂ (GLv (Fin N) v → Y)} (hI : SymplecticTransfer.IsRightInvariantSpace I)
    {A : (GLv (Fin N) v → Y) →ₗ[ℂ] (GLv (Fin N) v → ℂ)} (e : ∀ F ∈ I, ∀ g, A (rt g F) = rt g (A F)) {s} (h : GenBy I s) :
    GenBy (I.map A) (A '' s) := by
  refine ⟨by rintro _ ⟨F, hF, rfl⟩; exact ⟨F, h.1 hF, rfl⟩, fun Q l r m => l.antisymm ?_⟩
  have := h.2 (I ⊓ Q.comap A) inf_le_left (fun g F hF => ⟨hI g F hF.1, by
    show A _ ∈ Q
    rw [e F hF.1]; exact r g _ hF.2⟩) fun F hF => ⟨h.1 hF, m ⟨F, hF, rfl⟩⟩
  rintro _ ⟨F, hF, rfl⟩
  rw [← this] at hF
  exact hF.2
theorem rcf_of_rcf_map {Y : Type} [AddCommGroup Y] [Module ℂ Y] {I : Submodule ℂ (GLv (Fin N) v → Y)}
    {A : (GLv (Fin N) v → Y) →ₗ[ℂ] (GLv (Fin N) v → ℂ)} (e : ∀ F ∈ I, ∀ g, A (rt g F) = rt g (A F)) {W V : Submodule ℂ (Fa K N)}
    (h : Rcf W V v (I.map A)) : Rcf W V v I := by
  obtain ⟨α, a, _, ⟨F, hF, rfl⟩, b⟩ := h
  exact ⟨α ∘ₗ A, fun F hF => ⟨(a _ ⟨F, hF, rfl⟩).1, fun g => by
    rw [LinearMap.comp_apply, e F hF, (a _ ⟨F, hF, rfl⟩).2]; rfl⟩, F, hF, b⟩
theorem exists_capelli_eq_smul_real (β : SymplecticTransfer.Blocks N) (a ε) (c : InducedModule.Card β a) (z : ℂ) : ∃ c : ℂ, ∀ f ∈ realStandardModule β a ε, capelli (.id _) z f = c • f := by
  obtain ⟨e, u, ht, -⟩ := RamanujanSelberg.CapelliAlongHomomorphism.exR β a ε c
  refine ⟨∏ i, (z + u i), fun f hf => funext fun g => (RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.capAlg RamanujanSelberg.capCalc N).1 e u f ?_ z g⟩
  have : realStandardModule β a ε ≤ AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ (realInducingCharacter β a ε) := Submodule.span_le.2 fun f hf => hf.1
  exact ht ▸ this hf
theorem exists_capelli_eq_smul_complex (a : Fin N → ℤ × ℂ) (z : ℂ) : ∃ c c' : ℂ, ∀ f ∈ AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2,
    capelli (.id _) z f = c • f ∧ capelli (cj N) z f = c' • f :=
  ⟨_, _, fun f hf => ⟨funext fun g => ((RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.capAlg RamanujanSelberg.capCalc N).2 (fun i => (a i).1) (fun i => (a i).2) f hf z g).1,
    funext fun g => ((RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.capAlg RamanujanSelberg.capCalc N).2 (fun i => (a i).1) (fun i => (a i).2) f hf z g).2⟩⟩
end LocalLanglandsQuotient
theorem asEx : AsEx := by
  intro hS hQ hL hG S12 k _ N S d 𝒲 T P Q J ψ hN hP hT hJ sR sC hd
  choose β a ε c1 c2 c3 c4 using sR
  choose b d1 d2 d3 using sC
  have eP : ∀ w, P w = realStandardModule (β w) (a w) (ε w) := fun w => SetLike.ext' (c4 w).symm
  have eQ : ∀ w, Q w = AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ fun i => chC (b w i).1 (b w i).2 := fun w => (show Q w = Submodule.span ℂ _ from SetLike.ext' (d3 w).symm).trans (AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite _)
  have gP : ∀ w, IsGK (P w) := fun w => by rw [eP, AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span]; exact AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard
  have gQ : ∀ w, IsGK (Q w) := fun w => eQ w ▸ InducedModule.PrincipalSeriesImageFinGen.isGK_PR₂
  obtain ⟨B, hB⟩ := hS k N S d.P 𝒲 T P Q J gP gQ hP hT hJ
  have G := fun v (hv : v ∉ S) => hG S12 (ptV k v) N (d.β v) (d.Δ v) (d.lt v hv)
  have Z := fun v (hv : v ∉ S) => LocalLanglandsQuotient.whittaker_eq_image_induced (LocalCoefficients.z98 (ptV k v) N (d.β v) (d.Δ v) (AutomorphicTensorProduct.ψv v) (LocalCoefficients.wlf.psi.std _).2 fun i =>
    let ⟨_, _, h⟩ := d.lt v hv; let ⟨m, σ, l, s, _⟩ := h i; ⟨m, σ, l, s⟩)
  obtain ⟨W, V, hR, r1, r2, r3⟩ := hQ k N S d.P P Q B
    (fun w => ⟨gP w, eP w ▸ InducedModule.PrincipalSeriesImageFinGen.finitelyGenerated_standardModule InducedModule.flat InducedModule.principalSeriesFinitelyGenerated_holds _ _ _ (c1 w), eP w ▸ LocalLanglandsQuotient.exists_capelli_eq_smul_real _ _ _ (c1 w)⟩)
    (fun w => ⟨gQ w, eQ w ▸ InducedModule.PrincipalSeriesImageFinGen.finitelyGenerated_complex_principalSeries InducedModule.principalSeriesFinitelyGenerated_holds _, eQ w ▸ LocalLanglandsQuotient.exists_capelli_eq_smul_complex _⟩) hP (fun v => by
      obtain ⟨A, e, q⟩ := Z v.1 v.2
      obtain ⟨s, f, g⟩ := (InducedModule.fgFin k v.1 N (d.β v.1) (d.Δ v.1) (G v.1 v.2).1).1
      exact ⟨A '' s, f.image _, (show _ = d.P v from e) ▸ LocalLanglandsQuotient.gen_img (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q g⟩) hB
  refine ⟨W, V, hR, fun v hv => ?_, fun w => ⟨fun h => ⟨β _, a _, ε _, c1 _, c2 _, c3 _, ?_⟩, fun h => ⟨b _, d1 _, d2 _, ?_⟩⟩⟩
  · obtain ⟨A, e, q⟩ := Z v hv
    obtain ⟨ρ, g, l, o⟩ := hL k N W V v (d.β v) (d.Δ v) (G v hv).1 hR.1 (fun φ h => (hR.2 φ h).1.toFin')
      (LocalLanglandsQuotient.rcf_of_rcf_map q ((show _ = d.P ⟨v, hv⟩ from e) ▸ r3 ⟨v, hv⟩))
    exact ⟨ρ, g, l, ((G v hv).2 ρ g o).trans (hd v hv)⟩
  · exact c4 _ ▸ r1 _
  · exact d3 _ ▸ r2 _
end FontaineMazurTheory
