import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ParabolicSubgroups
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
open LocallySymmetricDeRham (OpenLev)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel standardParabolic matRep coefficientCohomology latticeCoefficientCohomology coefficientModule)
open AutomorphicCohomology.CohomologyPullbackLevel AutomorphicCohomology.CohomologicalNormalization
open ArtinGalois.ArchimedeanStandardDatum (A0 GiN GeneralLinearDatum₂)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.cohn
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem isOpen_integralAdelicSubgroup (hS : SimpleTraceFormula.Soft E (n + 1)) : IsOpen {x : SimpleTraceFormula.GF E (n + 1) | ∀ u, SimpleTraceFormula.cp u x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (n + 1))} := by
  have c : Continuous fun x : SimpleTraceFormula.GF E (n + 1) => (⟨x, by simp [SimpleTraceFormula.FiniteAdelicGLAwayFrom₂]⟩ : SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ (n + 1) (∅ : Finset (Pl E))) :=
    continuous_id.subtype_mk _
  have := ((hS.one_locConstCompact ∅).1.comp_continuous c) {1}
  convert this using 1
  ext x
  simp [SimpleTraceFormula.one]
theorem J0_open (sf : SimpleTraceFormula.Soft E (n + 1)) {J : ∀ w : Pl E, Subgroup (AutomorphicComparison.GLv (Fin (n + 1)) w)} (hJ : IsLev J) :
    IsOpen (prodGL J : Set (GLa E (n + 1))) := by
  have := sf.lgF
  have hU : IsOpen ({x : SimpleTraceFormula.GF E (n + 1) | ∀ u, SimpleTraceFormula.cp u x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (n + 1))} ∩
      ⋂ w ∈ hJ.2.toFinset, (SimpleTraceFormula.cp w) ⁻¹' (J w : Set (AutomorphicComparison.GLv (Fin (n + 1)) w))) :=
    (isOpen_integralAdelicSubgroup sf).inter (isOpen_biInter_finset fun w _ => (hJ.1 w).1.preimage (sf.continuousLocalComponent w))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hU.mem_nhds ?_) fun x hx => ?_)
  · simp [one_mem]
  · refine Subgroup.mem_iInf.2 fun w => ?_
    show SimpleTraceFormula.cp w x ∈ J w
    by_cases h : w ∈ hJ.2.toFinset
    · simpa using Set.mem_iInter₂.1 hx.2 w h
    · have e : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := by simpa using h
      rw [e]; exact hx.1 w
theorem J0_compact (sf : SimpleTraceFormula.Soft E (n + 1)) {J : ∀ w : Pl E, Subgroup (AutomorphicComparison.GLv (Fin (n + 1)) w)} (hJ : IsLev J) :
    IsCompact (prodGL J : Set (GLa E (n + 1))) := by
  have h := sf.cptS ∅ (fun w => (J w : Set (AutomorphicComparison.GLv (Fin (n + 1)) w))) (fun w => by
    have := sf.hasCompactOpenSubgroupBasis_local w
    exact SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (hJ.1 w).1) (hJ.1 w).2) (fun w _ => (hJ.1 w).2)
  convert h using 1
  ext x
  exact Subgroup.mem_iInf
theorem W_xA (u : GeneralLinearDatum₂ l) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ)
    (hW : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) (γ : GLq E (n + 1)) (k : ℤ) :
    u.w.W (ArtinGalois.ArchimedeanStandardDatum.eH E n (xA γ k)).1 = ((nu E (n + 1) (l.ex / 2) (rationalToAdelicGL₅ E _ γ) : ℂˣ) : ℂ) • W γ := by
  refine Matrix.ext fun p q => ?_
  have hr : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have ht : ((t2 k : ℂˣ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by simp [t2]
  have hf := fun i : AutomorphicRepresentationsGL.CP E => AutomorphicCohomology.ConjugateScalarFactor.fac (u.c i) l.ex (u.cW i) (l.hw i) (l.hw' i) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) _ hr (t2 k) ht (p i) (q i)
  have hR : ∀ p q : l.δ, (((nu E (n + 1) (l.ex / 2) (rationalToAdelicGL₅ E _ γ) : ℂˣ) : ℂ) • W γ) p q = ((abD (rationalToAdelicGL₅ E (n + 1) γ) ^ (l.ex / 2) : ℝ) : ℂ) *
      ∏ i, (l.ξ i (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) (p i).1 (q i).1 *
        l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) (p i).2 (q i).2) := fun p q => by
    rw [Matrix.smul_apply, hW, smul_eq_mul, nu_val]
    rfl
  refine Eq.trans ?_ (hR p q).symm
  rw [UnitaryBaseChange.Sym.CoefficientSystem.pi_W, SP.piKronecker_apply₂]
  have h3 : ∀ i, (u.c i).W ((ArtinGalois.ArchimedeanStandardDatum.eH E n (xA γ k)).1 i) (p i) (q i) = _ := fun i => (congrArg (fun g => (u.c i).W g (p i) (q i)) (adelicSplit_fst_rational_two_pow γ k i)).trans (hf i)
  rw [Finset.prod_congr rfl fun i _ => h3 i, Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (congrArg _ ?_) rfl
  exact (congrArg₂ (· * ·) (S1 γ l.ex) (S2 l _ hr)).trans (mul_one _)
theorem lev_facts (u : GeneralLinearDatum₂ l) (L : Level ℂ (GLa E (n + 1))) (S : Finset (Pl E)) (h : ArtinGalois.RCt.IsLevelOutsideGL L S) :
    OpenLev (pulledBackGeneralLinearLevel L) ∧ IsCompact ((pulledBackGeneralLinearLevel L).K : Set (GfN E n)) ∧ (pulledBackGeneralLinearLevel L).K ≤ KfN E n := by
  obtain ⟨J1, h1, hK, -⟩ := h.prod
  obtain ⟨J2, h2, -, hk⟩ := h.ker
  let J3 : ∀ w : Pl E, Subgroup (AutomorphicComparison.GLv (Fin (n + 1)) w) := fun w => J1 w ⊓ J2 w
  have h3 : IsLev J3 := ⟨fun w => ⟨(h1.1 w).1.inter (h2.1 w).1, inf_le_left.trans (h1.1 w).2⟩,
    (h1.2.union h2.2).subset fun w hw => by
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hw (by simp only [J3]; rw [hc.1, hc.2, inf_idem])⟩
  have op3 : IsOpen (prodGL J3 : Set (GLa E (n + 1))) := J0_open u.d.hS (J := J3) h3
  have cp3 : IsCompact (prodGL J3 : Set (GLa E (n + 1))) := J0_compact u.d.hS (J := J3) h3
  have cp1 : IsCompact (L.K : Set (GLa E (n + 1))) := hK ▸ J0_compact u.d.hS (J := J1) h1
  have m31 : ∀ x, x ∈ prodGL J3 → x ∈ L.K := fun x hx => hK ▸ Subgroup.mem_iInf.2 fun w => (Subgroup.mem_iInf.1 hx w).1
  have m32 : ∀ x, x ∈ prodGL J3 → x ∈ prodGL J2 := fun x hx => Subgroup.mem_iInf.2 fun w => (Subgroup.mem_iInf.1 hx w).2
  refine ⟨⟨fun x => ?_, (prodGL J3).comap (eN E n), op3.preimage (UnitaryTraceFormula.e0 E (n + 1)).continuous,
    (UnitaryTraceFormula.e0 E (n + 1)).toHomeomorph.isCompact_preimage.2 cp3, fun x hx => m31 _ hx, fun x hx => hk ⟨_, m31 _ hx⟩ (m32 _ hx)⟩,
    (UnitaryTraceFormula.e0 E (n + 1)).toHomeomorph.isCompact_preimage.2 cp1, fun x hx => ?_⟩
  · obtain ⟨m, hm, hx⟩ := fin_ord L.K (prodGL J3) cp1 op3 (eN E n x.1) x.2
    have e1 : (pulledBackGeneralLinearLevel L).χ x ^ m = 1 := by
      rw [← map_pow]
      exact hk ⟨_, m31 _ (by simpa using hx)⟩ (m32 _ (by simpa using hx))
    have e2 : ‖(((pulledBackGeneralLinearLevel L).χ x : ℂˣ) : ℂ)‖ ^ m = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, e1]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 e2
  · have hx' : eN E n x ∈ prodGL J1 := hK ▸ hx
    exact Subgroup.mem_iInf.2 fun w => (h1.1 w).2 (Subgroup.mem_iInf.1 hx' w)
end ArtinGaloisProofs.cohn
namespace ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] loI
open ArtinGaloisProofs.cohn
theorem cohN_holds : CohomologyStatementTotallyComplex := by
  intro hI hZ hT E _ _ n _ _ l u L S hL
  obtain ⟨o1, o2, o3⟩ := lev_facts u L S hL
  refine ⟨o1, o2, o3, fun T _ _ a => ?_⟩
  obtain ⟨J1, h1, hK, -⟩ := hL.prod
  have hν : ∀ x ∈ L.K, nu E (n + 1) (l.ex / 2) x = 1 := fun x hx => Units.ext (by
    rw [nu_val, absDet_eq_one_of_integral (fun w => (h1.1 w).2) (hK ▸ hx)]; simp)
  obtain ⟨a1, ha1, -⟩ := hT ℂ T (GLa E (n + 1)) Unit PUnit L a (nu E (n + 1) (l.ex / 2)) hν
  refine ⟨pullbackLevelAction (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv a1, fun t g => ?_, fun σ Δ W hW hΔ => ?_⟩
  · rw [pullbackLevelAction_coeff, ha1, nu_inv_val, mul_comm, neg_div]
    rfl
  obtain ⟨p, hp⟩ := ex_p u σ Δ hΔ
  obtain ⟨a2, ha2, hco⟩ := hT ℂ T (GLa E (n + 1)) (standardParabolic E (n + 1) σ) (l.δ → ℂ) L a (nu E (n + 1) (l.ex / 2)) hν
  obtain rfl : a2 = a1 := act_ext fun t g => by rw [ha2, ha1]
  let ιP : standardParabolic E (n + 1) σ →* GLa E (n + 1) := (rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype
  let Wt : standardParabolic E (n + 1) σ →* Matrix l.δ l.δ ℂ := twM ((nu E (n + 1) (l.ex / 2)).comp ιP) (W.comp (standardParabolic E _ σ).subtype)
  have hρ : ∀ γ x, matRep Wt γ x = ((nu E (n + 1) (l.ex / 2) (ιP γ) : ℂˣ) : ℂ) • matRep (W.comp (standardParabolic E _ σ).subtype) γ x := fun γ x => by
    rw [matRep_apply, matRep_apply]
    exact Matrix.smul_mulVec _ _ _
  have hc := hco (matRep (W.comp (standardParabolic E _ σ).subtype)) (matRep Wt) ιP hρ
  have hW' : ∀ x : Δ, u.w.W x.1.1 = Wt (p x).1 := fun x => by
    rw [hp x]
    exact W_xA u W hW _ _
  have hg : ∀ k, Nonempty (latticeCoefficientCohomology u.w Δ (pullbackLevelAction (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv a2) k ≃ₗ[T]
      groupCohomology (Rep.res (MonoidHom.fst (standardParabolic E (n + 1) σ) (Multiplicative ℤ)) (coefficientModule a2 (matRep Wt) ιP)) k) := fun k =>
    coh_pull hI (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv a2 _ _ (matRep Wt) ιP p
      (fun x => (congrArg (fun y : GiN E n × GfN E n => UnitaryTraceFormula.e0 E (n + 1) y.2) (hp x)).trans (e0_xA _ _))
      (fun x v => by
        show u.w.W x.1.1 *ᵥ v = Wt (p x).1 *ᵥ v
        rw [hW' x]
        rfl) k
  have hz := hZ T (standardParabolic E (n + 1) σ) (coefficientModule a2 (matRep Wt) ιP)
  refine ⟨fun Q hQ => (LocallySymmetricDeRham.ReindexWeightContinuity.latticeImage_discrete u.d.g Q hQ).subset fun x hx => ⟨hx.1, ((hΔ x).1 hx.2).1⟩, ?_, fun k => ?_⟩
  · obtain ⟨e1⟩ := hg 0
    obtain ⟨e2⟩ := hz.1
    obtain ⟨e3⟩ := hc 0
    exact ⟨e1 ≪≫ₗ e2 ≪≫ₗ e3.symm⟩
  · obtain ⟨e1⟩ := hg (k + 1)
    obtain ⟨e2⟩ := hz.2 k
    obtain ⟨e3⟩ := hc (k + 1)
    obtain ⟨e4⟩ := hc k
    exact ⟨e1 ≪≫ₗ e2 ≪≫ₗ e3.symm.prodCongr e4.symm⟩
end ArtinGalois.ArchimedeanStandardDatum
