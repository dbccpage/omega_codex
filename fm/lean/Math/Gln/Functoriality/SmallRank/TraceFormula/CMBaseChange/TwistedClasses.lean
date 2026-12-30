import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.AdelicEmbedding
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison SimpleTraceFormula.BaseChangeClassIndex
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem ext_geometric_expansion (hAP : AdelicToriProperties) (hn : 0 < n) (hsF : Soft F n) (hsL : Soft L n) (ι₀ : GA F (Fin n) →* GA L (Fin n))
    (hιe : Topology.IsClosedEmbedding ι₀)
    (c : ℝ) (hc : 0 < c) (μ : Measure (GA L (Fin n))) [μ.IsHaarMeasure] (D : Set (GA L (Fin n)))
    (hD : IsFundamentalDomain (Gam L n c) D μ) (Φ : GA L (Fin n) → ℂ) (hΦ : Measurable Φ) {ι : Type} [Fintype ι]
    (γ : ι → GL (Fin n) F) (δ : ι → GL (Fin n) L) (k : ι → ℤ) (hγ : ∀ p, Irreducible (γ p).val.charpoly)
    (ν : ∀ p, Measure (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p)))) [∀ p, (ν p).IsHaarMeasure]
    (hfix : ∀ p (t : ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))), (th σ n (ι₀ t))⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * ι₀ t =
      rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p)
    (hstab : ∀ p β, β ∈ ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p)))).map (ι₀.comp (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))).subtype) ↔
      β ∈ Gam L n c ∧ (th σ n β)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * β = rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p)
    (hint : ∀ p, Integrable (fun x => Φ ((th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * x))
      (qm (ι₀.comp (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))).subtype) (ν p) μ))
    (hdist : ∀ p p', ∀ g ∈ Gam L n c, (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g =
      rationalToAdelicGL₄ L _ (δ p') * scA (aI c) ^ k p' → p = p')
    (hcomp : ∀ δ' ∈ Gam L n c, ∀ x, Φ ((th σ n x)⁻¹ * δ' * x) ≠ 0 →
      ∃ p, ∃ g ∈ Gam L n c, δ' = (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g) :
    ∃ E : ∀ p, Set (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))), (∀ p, IsFundamentalDomain ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))))
      (E p) (ν p)) ∧ (∀ p, ν p (E p) < ⊤) ∧
      ∫ x in D, AutomorphicKernel (Gam L n c) Φ (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) x ∂μ = ∑ p, (ν p).real (E p) *
        TwistedOrbitalIntegral₂ (ι₀.comp (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))).subtype) (ν p) μ (th σ n) (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) Φ := by
  haveI := hsL.lgA; haveI := hsF.lgA; haveI := hsL.uhA μ inferInstance; haveI := hsL.cnt c
  haveI : ∀ p, LG (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, IsTwoSidedHaarMeasure (ν p) := fun p => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (((hAP F n hn).2.2.2 c hc (γ p) (hγ p)).2.1 x x.2 y y.2))
  choose E hE using fun p => fdE hAP hn c hc (γ p) (hγ p)
  refine ⟨E, fun p => (hE p (ν p) inferInstance).1, fun p => (hE p (ν p) inferInstance).2, ?_⟩
  exact geo (GA L (Fin n)) μ (Gam L n c) D hD (th σ n) th_cont (fun g hg => th_gam c g hg) Φ hΦ ι
    (fun p => ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))) ν (fun p => ι₀.comp (ElementCentralizer _).subtype) (fun p => (Gam F n c).subgroupOf (ElementCentralizer _)) E
    (fun p => rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p)
    (fun p => ⟨hιe.comp (isClosedEmbedding_elementCentralizer_subtype _), (hE p (ν p) inferInstance).1, (hE p (ν p) inferInstance).2, mem_gam c _ _,
      hfix p, hstab p, hint p⟩) hdist hcomp
variable [IsGalois F L]
theorem gcDist (ho : orderOf σ = m + 1) (hn : 0 < n) (hS : AdelicGroupProperties) (c : ℝ) (hc : 0 < c) :
    (∀ (γ γ' : GL (Fin n) F) (k k' : ℤ),
    ∀ g ∈ Gam F n ((m + 1) * c), g⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) * g =
      rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k' → γ.val.charpoly = γ'.val.charpoly ∧ k = k') ∧
    ∀ (γ γ' : GL (Fin n) F) (δ δ' : GL (Fin n) L) (k k' : ℤ),
    nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ →
    nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ' = GeneralLinearGroup.map (algebraMap F L) γ' →
    ∀ g ∈ Gam L n c, (GeometricComparison.th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * g = rationalToAdelicGL₄ L _ δ' * scA (aI c) ^ k' →
      γ.val.charpoly = γ'.val.charpoly ∧ k = k' := by
  have hC : 0 < ((m : ℝ) + 1) * c := by positivity
  refine ⟨fun γ γ' k k' g hg e => ?_, fun γ γ' δ δ' k k' hN hN' g hg e => ?_⟩
  · obtain ⟨h, l, rfl⟩ := dec (hS F n) hn hC hg
    rw [rc] at e
    obtain ⟨e1, e2⟩ := uq (hS F n) hn hC e
    exact ⟨by rw [← e1, charpoly_inv_mul_mul₂], e2⟩
  · obtain ⟨h, l, rfl⟩ := dec (hS L n) hn hc hg
    rw [tw] at e
    obtain ⟨e1, e2⟩ := uq (hS L n) hn hc e
    have h1 := GeometricComparison.nrm_conj' (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ h (CyclicCentraliserAlgebra.th_order ho h)
    rw [e1, hN, hN'] at h1
    refine ⟨Polynomial.map_injective _ (algebraMap F L).injective ?_, e2⟩
    rw [← SimpleTraceFormula.BaseChangeClassIndex.charpoly_map_algebraMap, ← SimpleTraceFormula.BaseChangeClassIndex.charpoly_map_algebraMap, h1, charpoly_inv_mul_mul₂]
theorem gcConjL (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (hS : AdelicGroupProperties) (hA : AdelicToriProperties) (γ γ' : GL (Fin n) F) (δ δ' : GL (Fin n) L)
    (hirr : Irreducible γ.val.charpoly) (hcp : γ.val.charpoly = γ'.val.charpoly)
    (hc : Commute δ (GeneralLinearGroup.map (algebraMap F L) γ)) (hc' : Commute δ' (GeneralLinearGroup.map (algebraMap F L) γ'))
    (hN : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ)
    (hN' : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ' = GeneralLinearGroup.map (algebraMap F L) γ')
    (c : ℝ) (hc0 : 0 < c) (j : ℤ) : ∃ g ∈ Gam L n c,
    rationalToAdelicGL₄ L _ δ' * scA (aI c) ^ j = (GeometricComparison.th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ j) * g := by
  obtain ⟨x, rfl⟩ := isConj_iff.1 (((hA F n hn).2.2.2 1 one_pos γ hirr).2.2.1 γ' hcp.symm)
  have hθ := th_fix σ x
  simp only [map_mul, map_inv] at hc' hN'
  obtain ⟨h1, h2⟩ := commute_conj_and_twistedNorm_conj_eq (GeneralLinearGroup.map σ.toRingHom) (m + 1) _ _ δ' hθ hc' hN'
  obtain ⟨k, hk⟩ := ((cyclicGlobalAlgebra_holds F L σ m n hp hd ho hn).2 γ hirr).2.1 δ _ hc h1 hN h2
  refine ⟨_, rat_mem c (k * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹) 0, ?_⟩
  have e : δ' = (GeneralLinearGroup.map σ.toRingHom (k * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹))⁻¹ * δ *
      (k * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹) := by
    rw [map_mul, map_inv, hθ]
    calc δ' = GeneralLinearGroup.map (algebraMap F L) x * ((GeneralLinearGroup.map (algebraMap F L) x)⁻¹ * δ' *
          GeneralLinearGroup.map (algebraMap F L) x) * (GeneralLinearGroup.map (algebraMap F L) x)⁻¹ := by group
      _ = _ := by rw [hk]; group
  rw [tw, ← e]
theorem gcStabL (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (hS : AdelicGroupProperties) (b : CMBaseChangeDatum σ m n T N wI) (γ : GL (Fin n) F) (hirr : Irreducible γ.val.charpoly) (δ : GL (Fin n) L)
    (hcom : Commute δ (GeneralLinearGroup.map (algebraMap F L) γ))
    (hN : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ)
    (c : ℝ) (hc : 0 < c) (k : ℤ) (β : GA L (Fin n)) :
    β ∈ ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ γ))).map ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) ↔
      β ∈ Gam L n c ∧ (GeometricComparison.th σ n β)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * β = rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k := by
  have hsF := hS F n
  have hsL := hS L n
  have hG := cyclicGlobalAlgebra_holds F L σ m n hp hd ho hn
  have hsep : (GeneralLinearGroup.map (algebraMap F L) γ).val.charpoly.Separable := by
    rw [SimpleTraceFormula.BaseChangeClassIndex.charpoly_map_algebraMap]; exact hirr.separable.map
  have hio : ∀ (h : GL (Fin n) F) (l : ℤ), iota b (rationalToAdelicGL₄ F _ h * scA (aI c) ^ l) =
      rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) h) * scA (aI c) ^ l := fun h l => by
    rw [map_mul, map_zpow, iota_rat, iota_a b hsF.ext]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h, l, e⟩ := dec hsF hn hc (Subgroup.mem_subgroupOf.1 ht)
    have hct := Subgroup.mem_centralizer_singleton_iff.1 t.2
    rw [e] at hct
    have hhγ : h * γ = γ * h := (uq hsF hn hc (k := l) (k' := l) (by
      rw [map_mul, map_mul]; exact cc _ _ _ (GeometricComparison.a_cen c l) hct)).1
    have hm : GeneralLinearGroup.map (algebraMap F L) h * GeneralLinearGroup.map (algebraMap F L) γ =
        GeneralLinearGroup.map (algebraMap F L) γ * GeneralLinearGroup.map (algebraMap F L) h := by
      rw [← map_mul, ← map_mul, hhγ]
    have hdc : GeneralLinearGroup.map (algebraMap F L) h * δ = δ * GeneralLinearGroup.map (algebraMap F L) h :=
      Units.ext (CyclicCentraliserAlgebra.cen_comm hn hsep (congrArg Units.val hm) (congrArg Units.val hcom.eq))
    change iota b t.1 ∈ _ ∧ (GeometricComparison.th σ n (iota b t.1))⁻¹ * _ * iota b t.1 = _
    rw [e, hio]
    refine ⟨rat_mem _ _ _, ?_⟩
    rw [tw, th_fix, GeometricComparison.fix0 hdc]
  · rintro ⟨hβ, e⟩
    obtain ⟨h, l, rfl⟩ := dec hsL hn hc hβ
    rw [tw] at e
    obtain ⟨e1, -⟩ := uq hsL hn hc e
    obtain ⟨b', hb, rfl⟩ := (hG.2 γ hirr).1 δ h hcom hN e1
    refine Subgroup.mem_map.2 ⟨⟨rationalToAdelicGL₄ F _ b' * scA (aI c) ^ l, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩,
      Subgroup.mem_subgroupOf.2 (rat_mem c b' l), hio b' l⟩
    exact cc' _ _ _ (GeometricComparison.a_cen c l) (by rw [← map_mul, ← map_mul, hb.eq])
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem gc_fin (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (hσ : orderOf σ = m + 1) (hn : 0 < n)
    (hsoft : AdelicGroupProperties) (hAP : AdelicToriProperties) (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hTPLu : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep) (hTPS : TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _))
    (hTPI : TwistedCentraliserProperties (jR n wI) (θR L n) (m + 1) IsRegularSemisimpleAtRealPlaces)
    (cU : ℝ) (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL))
    (hOMS : OrbitalIntegralsMatch b.jS b.θS (m + 1) sF sL (HasRegularRationalCharpoly _) cU (one b.SL) (one (T ∪ N))) (c : ℝ) (hc : 0 < c)
    (μF : Measure (GA F (Fin n))) (μL : Measure (GA L (Fin n))) (DF DL : Set _) (m₀ : Measure (CMLocalGLProduct n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u))) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [∀ u, (mL u).IsHaarMeasure] [sF.IsHaarMeasure] [sL.IsHaarMeasure]
    (hμF : μF.map b.eF = (m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n)))
    (hμL : μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n)))
    (hDF : IsFundamentalDomain (Gam F n ((m + 1) * c)) DF μF) (hDL : IsFundamentalDomain (Gam L n c) DL μL)
    (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ)
    (a : N → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (hloc : ∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u))
    (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ) (hA : Continuous A ∧ HasCompactSupport A) (hB : Continuous B ∧ HasCompactSupport B)
    (hOMI : OrbitalIntegralsMatch (jR n wI) (θR L n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleAtRealPlaces 1 A B)
    {ι : Type} [Fintype ι] (γ : ι → GL (Fin n) F) (δ : ι → GL (Fin n) L) (k : ι → ℤ)
    (hγ : ∀ p, Irreducible (γ p).val.charpoly) (hδc : ∀ p, Commute (δ p) (GeneralLinearGroup.map (algebraMap F L) (γ p)))
    (hδn : ∀ p, nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) (δ p) = GeneralLinearGroup.map (algebraMap F L) (γ p))
    (hdF : ∀ p p', ∀ g ∈ Gam F n ((m + 1) * c), (MonoidHom.id _ g)⁻¹ * (rationalToAdelicGL₄ F _ (γ p) * scA (aI ((m + 1) * c)) ^ k p) * g =
      rationalToAdelicGL₄ F _ (γ p') * scA (aI ((m + 1) * c)) ^ k p' → p = p')
    (hcF : ∀ γ'' ∈ Gam F n ((m + 1) * c), ∀ x, Psi b m₀ φ₀ f B ((MonoidHom.id _ x)⁻¹ * γ'' * x) ≠ 0 →
      ∃ p, ∃ g ∈ Gam F n ((m + 1) * c), γ'' = (MonoidHom.id _ g)⁻¹ * (rationalToAdelicGL₄ F _ (γ p) * scA (aI ((m + 1) * c)) ^ k p) * g)
    (hdL : ∀ p p', ∀ g ∈ Gam L n c, (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g =
      rationalToAdelicGL₄ L _ (δ p') * scA (aI c) ^ k p' → p = p')
    (hcL : ∀ δ' ∈ Gam L n c, ∀ x, Phi b φ₀ φ A ((th σ n x)⁻¹ * δ' * x) ≠ 0 →
      ∃ p, ∃ g ∈ Gam L n c, δ' = (th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ (δ p) * scA (aI c) ^ k p) * g) :
    ∫ x in DL, AutomorphicKernel (Gam L n c) (Phi b φ₀ φ A) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv x) x ∂μL =
      ((cU / (m + 1) : ℝ) : ℂ) * (∏ u, a u) * ∫ x in DF, AutomorphicKernel (Gam F n ((m + 1) * c)) (Psi b m₀ φ₀ f B) x x ∂μF := by
  have hsF := hsoft F n; have hsL := hsoft L n
  haveI := hsF.lgA; haveI := hsL.lgA; haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v
  haveI := fun v : Pl L => hsL.hasCompactOpenSubgroupBasis_local v; haveI := hsF.lgS (T ∪ N); haveI := hsL.lgS b.SL
  have hsep := fun p => (hγ p).separable
  choose νA hνA using fun p => exists_isHaarMeasure_elementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).1.1
  choose νB hνB using fun p (u : N) => exists_isHaarMeasure_elementCentralizer ((b.eF (rationalToAdelicGL₄ F _ (γ p))).1.2 u)
  choose νS hνS using fun p => exists_isHaarMeasure_elementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).2.1
  choose νI hνI using fun p => exists_isHaarMeasure_elementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).2.2
  haveI : ∀ p, LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).1.1) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ (γ p))).1.2 u)) := fun p u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).2.1) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ (γ p))).2.2) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, LG (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p))) := fun p => LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ p, IsTwoSidedHaarMeasure (νA p) := fun p => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νA p) (hνA p)
    (fun x y => Subtype.ext ((split_centralizer_proper_and_comm b hAP hn (hsep p)).2 x x.2 y y.2))
  haveI : ∀ p u, IsTwoSidedHaarMeasure (νB p u) := fun p u => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νB p u) (hνB p u) (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn (hsep p) u) x x.2 y y.2))
  haveI : ∀ p, IsTwoSidedHaarMeasure (νS p) := fun p => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νS p) (hνS p)
    (fun x y => Subtype.ext ((away_centralizer_proper_and_comm b hAP hn (hsep p)).2 x x.2 y y.2))
  haveI : ∀ p, IsTwoSidedHaarMeasure (νI p) := fun p => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νI p) (hνI p)
    (fun x y => Subtype.ext ((archimedean_centralizer_proper_and_comm b hAP hn (hsep p)).2 x x.2 y y.2))
  haveI : ∀ p, IsTwoSidedHaarMeasure (((νA p).prod (Measure.pi (νB p))).prod ((νS p).prod (νI p))) := fun p => inferInstance
  haveI hνH : ∀ p, ((((νA p).prod (Measure.pi (νB p))).prod ((νS p).prod (νI p))).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ (γ p))).symm).IsHaarMeasure :=
    fun p => (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ (γ p))).symm.isHaarMeasure_map _
  haveI : ∀ p, IsTwoSidedHaarMeasure ((((νA p).prod (Measure.pi (νB p))).prod ((νS p).prod (νI p))).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ (γ p))).symm) := fun p =>
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (((hAP F n hn).2.2.2 1 one_pos (γ p) (hγ p)).2.1 x x.2 y y.2))
  haveI := unimodular_haar_localProduct m₀; haveI := fun u : N => hsF.localHaarTwoSided u.1 (mF u) inferInstance
  haveI := fun u : N => hsL.localHaarTwoSided _ (mL u) inferInstance
  haveI := hsF.uhS _ sF inferInstance; haveI := hsL.uhS _ sL inferInstance
  haveI : IsTwoSidedHaarMeasure ((m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n))) := inferInstance
  haveI : IsTwoSidedHaarMeasure (((Measure.pi fun _ : Fin (m + 1) => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n))) := inferInstance
  haveI : μF.IsHaarMeasure := haar_of_map b.eF μF _ hμF
  haveI : μL.IsHaarMeasure := haar_of_map b.eL μL _ hμL
  have hF := fun p => base_class_contribution b qt qp qm' hAP hn hsF (γ p) (hγ p) c (k p) μF m₀ mF sF hμF (νA p) (νB p) (νS p) (νI p) φ₀ hφ₀ f
    (fun u => (hloc u).2.1) B hB
  have hL := fun p => ext_class_contribution b qt qp qm' qs hAP hn hσ hsF hsL hx hTPLu hTPS hTPI (γ p) (hγ p) (δ p) (hδc p) (hδn p) c (k p) μL
    m₀ mF mL sF sL hμL (νA p) (νB p) (νS p) (νI p) φ₀ hφ₀ φ f a cU (fun u => ⟨(hloc u).1, (hloc u).2.2⟩) hOMS A B hA hOMI
  have mPsi : Measurable (Psi b m₀ φ₀ f B) := (continuous_compactSupport_triple_prod b.eF.toHomeomorph _ _ _ (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution m φ₀ hφ₀)
    (fun u => ⟨(hloc u).2.1.1.continuous, (hloc u).2.1.2⟩)
    (continuous_hasCompactSupport_prod_mul ⟨(hsF.one_locConstCompact _).1.continuous, (hsF.one_locConstCompact _).2⟩ hB)).1.measurable
  have mPhi : Measurable (Phi b φ₀ φ A) := (continuous_compactSupport_triple_prod b.eL.toHomeomorph _ _ _ (continuous_and_hasCompactSupport_prod φ₀ hφ₀)
    (fun u => ⟨(hloc u).1.1.continuous, (hloc u).1.2⟩)
    (continuous_hasCompactSupport_prod_mul ⟨(hsL.one_locConstCompact _).1.continuous, (hsL.one_locConstCompact _).2⟩ hA)).1.measurable
  obtain ⟨EF, hEF, -, hRHS⟩ := geometric_side_expansion hAP hn hsF ((m + 1) * c) (by positivity) μF DF hDF (Psi b m₀ φ₀ f B) mPsi γ k hγ _
    (fun p => (hF p).1) hdF hcF
  obtain ⟨EL, hEL, hELf, hLHS⟩ := ext_geometric_expansion (σ := σ) hAP hn hsF hsL (iota b) (iota_emb b (fun u => (hTPLu u).1) hTPS.1 hTPI.1)
    c hc μL DL hDL (Phi b φ₀ φ A) mPhi γ δ k hγ _ (fun p => (hL p).2.1)
    (fun p β => gcStabL hp hd hσ hn hsoft b (γ p) (hγ p) (δ p) (hδc p) (hδn p) c hc (k p) β)
    (fun p => (hL p).1) hdL hcL
  have hvol : ∀ p, (((((νA p).prod (Measure.pi (νB p))).prod ((νS p).prod (νI p))).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ (γ p))).symm).real (EF p)) =
      (m + 1) * ((((νA p).prod (Measure.pi (νB p))).prod ((νS p).prod (νI p))).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ (γ p))).symm).real (EL p) := by
    intro p
    obtain ⟨hle, hidx⟩ := gcIdx F n hn hsF c hc m (γ p)
    haveI : Countable ((Gam F n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ F _ (γ p)))) := by
      haveI := hsF.cnt c
      exact Function.Injective.countable (f := fun x => (⟨x.1.1, x.2⟩ : Gam F n c))
        (fun x y h => Subtype.ext (Subtype.ext (by have := congrArg Subtype.val h; exact this)))
    have := gcVol _ _ _ _ (EL p) (EF p) hle (by rw [hidx]; exact Nat.succ_ne_zero m) (hEL p) (hEF p)
    rw [hidx] at this
    simp only [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_natCast]; push_cast; ring
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(hL p).2.2, ← (hF p).2, hvol p]
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
