import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.LocalComponentsAction
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.EllipticComponents
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

theorem norm_centralCharacter_le_one {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ)
    (Z : (RamanujanSelberg.Ad F)ˣ) : ‖(ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ)‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := h.bdd
  have hp := ArtinGaloisProofs.FamilyCount.pt_ne h
  have hpos : 0 < ‖φ (ArtinGaloisProofs.FamilyCount.pt h)‖ := norm_pos_iff.2 hp
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖φ (ArtinGaloisProofs.FamilyCount.pt h)‖) hlt
  have h1 := ArtinGaloisProofs.FamilyCount.cuspForm_scalar_mul_eq_centralCharacter_mul h (Z ^ m) (ArtinGaloisProofs.FamilyCount.pt h)
  have h2 := hC (RamanujanSelberg.blockScalarDiagonal n (Z ^ m) * ArtinGaloisProofs.FamilyCount.pt h)
  rw [h1, map_pow, Units.val_pow_eq_pow_val, norm_mul, norm_pow] at h2
  rw [div_lt_iff₀ hpos] at hm
  linarith

theorem norm_centralCharacter_eq_one {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ)
    (Z : (RamanujanSelberg.Ad F)ˣ) : ‖(ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ)‖ = 1 := by
  have h1 := norm_centralCharacter_le_one h Z
  have h2 := norm_centralCharacter_le_one h Z⁻¹
  have h3 : ‖(ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ)‖ * ‖(ArtinGaloisProofs.FamilyCount.ccU h Z⁻¹ : ℂ)‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
  nlinarith [norm_nonneg (ArtinGaloisProofs.FamilyCount.ccU h Z : ℂ), norm_nonneg (ArtinGaloisProofs.FamilyCount.ccU h Z⁻¹ : ℂ)]

open ArtinGaloisProofs.FamilyCount in
theorem ell_of (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) {k : Fld} [NumberField k] [IsCMField k]
    {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f) {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.Sd)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n} (hl : ArtinGalois.Aut.Loc w f.φ σ) : ArtinGalois.EllipticPrimeRank.Ell e σ := by
  obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ, hβ, ⟨s, c, hs⟩, hne, hlaw⟩ := hm.2.2.2.1 w hw
  have hsp := mem_space_of_sum_right_translates hST (member_sph hm) f.cusp s c hs
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (cong_nhds (ϖ ^ e)) ?_)
    intro g hg
    exact cong_fix hϖ he ψ₀ β φ' hlaw g hg
  obtain ⟨a, ha, hact⟩ := hSL k f w σ (eigSub w φ' hne) (eigVal w φ') φ' hl hsp hne hopen
    (fun g hg h => eigVal_spec w φ' hne g hg h)
  exact ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, fun X g hg => by
    have hin : g ∈ eigSub w φ' hne := ⟨_, hlaw X g hg⟩
    rw [hact g hin, eigVal_eq w φ' hne g (hlaw X g hg)]⟩

theorem thetaUnipotentAverageVanishing_of (hsupp : SupercuspidalWhittakerMirabolicSupport) (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (hEll : ArtinGalois.BaseChangeLemmaOfInputs.EllPar) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc)
    (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (hU : ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU) : ThetaUnipotentAverageVanishing := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hU'⟩ := hU hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S i => ?_⟩
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => absurd hp (Finset.notMem_empty p)
  obtain ⟨-, hmaj⟩ := hU' κ hκ Tw hN S i 0 hoff
  have hsum : ∀ z, Summable fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => S.Φ i 0 (g.act s.out.1.1 z) := by
    intro z
    obtain ⟨u, hu, hb⟩ := hmaj [] {z} isCompact_singleton
    exact Summable.of_norm_bounded hu fun s => hb s z rfl
  obtain ⟨w₀, hw₀⟩ := Tw.ne
  have hcp : ∀ w : RamanujanSelberg.Pl k, UnitaryTraceFormula.IsConjugatePlace w (conjOf w) := fun w => by
    rw [ArtinGaloisProofs.g1true.conjOf_eq]; exact ArtinGaloisProofs.g1true.isConjugatePlace_cv w
  obtain ⟨w, hwd, hwc⟩ : ∃ w ∈ Tw.Sd, Chosen w := by
    rcases ArtinGaloisProofs.g1true.chosen_or w₀ with h | h
    · exact ⟨w₀, hw₀, h⟩
    · exact ⟨conjOf w₀, (Tw.splitD w₀ hw₀).2 _ (hcp w₀), h⟩
  have hsplitw : conjOf w ≠ w := (Tw.splitD w hwd).1 _ (hcp w)
  let v₀ : (places k).V := ⟨w, hwc⟩
  have hsp : (places k).split v₀ := hsplitw
  have hv₀S : v₀ ∈ (W0 T Tw n gc).S := by
    show v₀ ∈ PlacesOfRealSubfield Tw
    exact Finset.mem_subtype.2 (Finset.mem_union_left _ hwd)
  obtain ⟨f, -, -, Φs, Φi, hprod, hae, hsplit, -⟩ := S.pure i 0 hoff
  obtain ⟨ω, E, -, hdual, hcase⟩ := hsplit v₀ hsp
  rw [if_pos hv₀S] at hcase
  have := E.prob
  obtain ⟨o⟩ : Nonempty E.Ω := MeasureTheory.nonempty_of_isProbabilityMeasure E.μ
  obtain ⟨-, hΦs, hloc⟩ := hcase o
  obtain ⟨hQw, hND, hNDy, -⟩ := g.hs v₀ hsp
  obtain ⟨t₀, ht₀F, hF0⟩ := i.2.2
  have ht₀ : t₀ ∈ i.2.1 := by rw [hF0]; exact ⟨ht₀F, ArtinGaloisProofs.FamilyCount.sameFam_refl hSubgroupTreeOfCharts ht₀F⟩
  obtain ⟨f₀, hm₀⟩ := ht₀F
  obtain ⟨n₀, hpos₀, φ₀, hφ₀⟩ := f₀
  have hn₀ : n₀ = 2 * n + 1 := hm₀.1.1.trans hN
  subst hn₀
  have hl : ArtinGalois.Aut.Loc (g.Qs v₀ hsp).w φ₀ (E.τ₁ o) := hloc t₀ ht₀ φ₀ hφ₀ hm₀
  have hQd : (g.Qs v₀ hsp).w ∈ Tw.Sd := by rw [hQw]; exact hwd
  have hell : ArtinGalois.EllipticPrimeRank.Ell i.1 (E.τ₁ o) := ell_of hST hSL hm₀ hQd hl
  obtain ⟨a, ε, r, hL⟩ := hSubgroupTreeOfCharts.llc.2.2.1
  have hprime : (2 * n + 1).Prime := hN ▸ Tw.prime
  have hSC1 : (E.τ₁ o).SC := (hEll a ε r hL _ (2 * n + 1) i.1 (E.τ₁ o) hprime ⟨n, rfl⟩ hell.1 hell).2.1
  have hcc := ArtinGaloisProofs.FamilyCount.isCentralCharacter_local_component ⟨2 * n + 1, hpos₀, φ₀, hφ₀⟩ (g.Qs v₀ hsp).w (E.τ₁ o) hl
  have hDist := (hSch _ _ g.G (g.Qs v₀ hsp) (2 * n) hND hNDy (E.τ₁ o) (E.τ₂ o) hSC1 (hdual o)
    ⟨_, hcc, fun a => norm_centralCharacter_eq_one hφ₀ _⟩).1
  refine ⟨(g.Qs v₀ hsp).w, by rw [hQw]; exact Finset.mem_union_left _ hwd, fun r hr hr' h => ?_⟩
  obtain ⟨s, hs, havg⟩ := splitPlace_unipotent_average_eq_zero (g.Qs v₀ hsp) hsupp hSC1 hDist (E.wh o).1 (E.wh o).2 hr hr' h
  refine ⟨s, hs, fun y => ?_⟩
  have hQsplit : conjOf (g.Qs v₀ hsp).w ≠ (g.Qs v₀ hsp).w := by rw [hQw]; exact hsplitw
  let Lf : (places k).V → RamanujanSelberg.G k (2 * n + 1) → ℂ := fun v s => if hv : (places k).split v then
    Φs v hv (cpt (g.Qs v hv).w s).val else Φi v hv (cpt (g.Qi v hv).w s).val
  have hother : ∀ v, v ≠ v₀ → ∀ (s₀ : RamanujanSelberg.G k (2 * n + 1)) (Y : GL (Fin (2 * n + 1)) ((g.Qs v₀ hsp).w.adicCompletion k)),
      Lf v (g.act s₀ (RamanujanSelberg.finitePlaceEmbedding (g.Qs v₀ hsp).w Y)) = Lf v s₀ := by
    intro v hv s₀ Y
    have hv1 : v.1 ≠ w := fun e => hv (Subtype.ext e)
    have hv2 : conjOf v.1 ≠ w := by
      intro e
      have e' : v.1 = conjOf w := by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf]
      exact hsplitw (ArtinGaloisProofs.g1true.conjOf_of_chosen hwc (e' ▸ v.2))
    simp only [Lf]
    split_ifs with hvs
    · rw [act_cpt_other hCS g _ _ (by rw [(g.hs v hvs).1, hQw]; exact hv1) (by rw [(g.hs v hvs).1, hQw]; exact hv2)]
    · rw [act_cpt_other hCS g _ _ (by rw [(g.hi v hvs).1, hQw]; exact hv1) (by rw [(g.hi v hvs).1, hQw]; exact hv2)]
  have hfin : ∀ s₀ : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s₀ → (Function.mulSupport fun v => Lf v s₀).Finite := by
    intro s₀ hs₀
    have h1 := Filter.eventually_cofinite.1 hae
    have h2 : {v : (places k).V | cpt v.1 s₀ ∉ RamanujanSelberg.KO v.1 (2 * n + 1)}.Finite :=
      (Filter.eventually_cofinite.1 (eventually_localComponent_mem_integralGL s₀)).preimage Subtype.val_injective.injOn
    refine (h1.union h2).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hv (hc.1 s₀ hs₀ hc.2)
  have key : ∀ σ : g.RationalSymmetricSpaceModCenter (2 * n + 1),
      ∑ x ∈ s, S.Φ i 0 (g.act σ.out.1.1 (y * RamanujanSelberg.finitePlaceEmbedding (g.Qs v₀ hsp).w (RamanujanSelberg.uni x * h))) = 0 := by
    intro σ
    have hs' : g.InAdelicSymmetricSpace (g.act σ.out.1.1 y) := act_mem_symmetricSpace₃ inv g _ _ σ.out.2
    have hterm : ∀ x : RamanujanSelberg.Blk (2 * n + 1) r → (g.Qs v₀ hsp).x.K, S.Φ i 0 (g.act σ.out.1.1 (y * RamanujanSelberg.finitePlaceEmbedding (g.Qs v₀ hsp).w (RamanujanSelberg.uni x * h))) =
        S.Φa (g.act σ.out.1.1 y) * ((g.Qs v₀ hsp).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)
          ((RamanujanSelberg.uni x * h)⁻¹ * cpt (g.Qs v₀ hsp).w (g.act σ.out.1.1 y)).val *
          ∏ᶠ (v) (_ : v ≠ v₀), Lf v (g.act σ.out.1.1 y)) := by
      intro x
      have hJ := act_mem_symmetricSpace₃ inv g (g.act σ.out.1.1 y) (RamanujanSelberg.finitePlaceEmbedding (g.Qs v₀ hsp).w (RamanujanSelberg.uni x * h)) hs'
      show S.Φa _ * S.Φf i 0 _ = _
      rw [apply_act_mul_eq_of_Arch_of_Fin1 thR g _ _ S.arch _ _ _ (fin1_jFin _ _), ← act_act]
      congr 1
      have hp := hprod _ hJ
      refine hp.trans ?_
      rw [← mul_finprod_cond_ne v₀ (hfin _ hJ)]
      congr 1
      · show Lf v₀ _ = _
        simp only [Lf, dif_pos hsp]
        rw [act_cpt_w hCS g _ hQsplit]
        exact congrFun hΦs _
      · exact finprod_congr fun v => finprod_congr fun hv => hother v hv _ _
    simp only [hterm]
    rw [← Finset.mul_sum, ← Finset.sum_mul, havg, zero_mul, mul_zero]
  unfold GlobalChoices.θ
  rw [← Summable.tsum_finsetSum fun x _ => hsum _]
  simp only [key, tsum_zero]

end ArtinGaloisProofs.ThetaSpectralExpansion
