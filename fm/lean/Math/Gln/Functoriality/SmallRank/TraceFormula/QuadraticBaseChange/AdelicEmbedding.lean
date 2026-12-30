import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.ArchimedeanStatements
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.AdelicEmbedding
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
theorem θS_val (g : FiniteAdelicGLAwayFrom₂ n b.SL) : (b.θS g).1 = GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH σ.toRingEquiv) g.1 :=
  (congrArg Prod.snd (b.θ_S g)).trans (congrArg Prod.snd (AutomorphicRepresentationsGL.adelicTransport_finite σ.toRingEquiv g.1))
theorem twist_jS (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hext : ∀ g g' : GF L n, (∀ v, cp v g = cp v g') → g = g') (g : FiniteAdelicGLAwayFrom₂ n (T ∪ N)) : b.θS (b.jS g) = b.jS g := by
  refine Subtype.ext (hext _ _ fun y => ?_)
  obtain ⟨u, ι, hι⟩ := hx (AutomorphicRepresentationsGL.plE σ.toRingEquiv y)
  have e1 : IsExt ((AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv y).toRingHom.comp ι) := ⟨(AutomorphicRepresentationsGL.continuous_completionTransportEquiv y).comp hι.1, fun a => by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hι.2]
    exact (AutomorphicRepresentationsGL.completionTransportEquiv_toV y _).trans (congrArg _ (σ.commutes a))⟩
  rw [θS_val, cp_generalLinearGroup_map, b.j_S g u y _ e1, show (AutomorphicRepresentationsGL.ev y).comp (AutomorphicRepresentationsGL.afH σ.toRingEquiv) =
    (AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv y).toRingHom.comp (AutomorphicRepresentationsGL.ev (AutomorphicRepresentationsGL.plE σ.toRingEquiv y)) from rfl, ← generalLinearGroup_map_map]
  change GeneralLinearGroup.map _ (cp _ (b.jS g).1) = _
  rw [b.j_S g u _ ι hι, generalLinearGroup_map_map]
def pL : (QuadraticLocalGLProduct n T × ∀ u : N, GLv (Fin n) u.1) × (FiniteAdelicGLAwayFrom₂ n (T ∪ N) × ArchimedeanGL₄ F n) →*
    ((Fin (m + 1) → QuadraticLocalGLProduct n T) × ∀ u : N, GLv (Fin n) (b.w u)) × (FiniteAdelicGLAwayFrom₂ n b.SL × ArchimedeanGL₄ L n) :=
  ((MonoidHom.pi fun _ => (MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).prod
    (MonoidHom.pi fun u => ((b.le u).j n).comp ((Pi.evalMonoidHom _ u).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))))).prod
    ((b.jS.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))).prod
      (wI.comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))))
theorem componentEmbedding_apply₃ (y) : pL b y = ((fun _ => y.1.1, fun u => (b.le u).j n (y.1.2 u)), (b.jS y.2.1, wI y.2.2)) := rfl
def iota : GA F (Fin n) →* GA L (Fin n) := b.eL.symm.toMulEquiv.toMonoidHom.comp ((pL b).comp b.eF.toMulEquiv.toMonoidHom)
theorem extensionDecomposition_iota (g : GA F (Fin n)) : b.eL (iota b g) = pL b (b.eF g) := b.eL.apply_symm_apply _
theorem iota_rat (γ : GL (Fin n) F) : iota b (rationalToAdelicGL₄ F _ γ) = rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ) :=
  b.eL.injective (by rw [extensionDecomposition_iota, b.rat, componentEmbedding_apply₃, b.F_inf])
theorem eF_scA_aI_fst_fst (t : ℝ) : (b.eF (scA (aI t))).1.1 = 1 :=
  funext fun u => by rw [b.F_T, scalarIdele_archimedean_snd]; exact map_one _
theorem eF_scA_aI_fst_snd (t : ℝ) : (b.eF (scA (aI t))).1.2 = 1 :=
  funext fun u => by rw [b.F_N, scalarIdele_archimedean_snd]; exact map_one _
theorem eF_scA_aI_snd_fst (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (t : ℝ) : (b.eF (scA (aI t))).2.1 = 1 := by
  refine Subtype.ext (hext _ _ fun w => ?_)
  by_cases hw : w ∈ T ∪ N
  · rw [component_eq_one_of_mem _ hw]; exact (component_eq_one_of_mem 1 hw).symm
  · rw [b.F_S _ w hw, scalarIdele_archimedean_snd]; rfl
theorem iota_a (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (t : ℝ) :
    iota b (scA (aI t)) = scA (aI t) :=
  b.eL.injective (by
    rw [extensionDecomposition_iota, b.cen, componentEmbedding_apply₃, eF_scA_aI_fst_fst, eF_scA_aI_fst_snd, eF_scA_aI_snd_fst b hext, b.F_inf]
    exact Prod.ext (Prod.ext rfl (funext fun u => map_one _)) (Prod.ext (map_one _) rfl))
theorem iota_emb [T2Space (QuadraticLocalGLProduct n T)] (hj : ∀ u, Topology.IsClosedEmbedding ((b.le u).j n))
    (hjS : Topology.IsClosedEmbedding b.jS) (hjR : Topology.IsClosedEmbedding wI) :
    Topology.IsClosedEmbedding (iota b) := by
  have hd : Topology.IsClosedEmbedding (fun y : QuadraticLocalGLProduct n T => fun _ : Fin (m + 1) => y) :=
    Function.LeftInverse.isClosedEmbedding (f := fun x => x 0) (fun _ => rfl) (continuous_apply 0) (by fun_prop)
  have hp : Topology.IsClosedEmbedding (pL b) :=
    (hd.prodMap (Topology.IsClosedEmbedding.piMap fun u => hj u)).prodMap (hjS.prodMap hjR)
  exact b.eL.symm.toHomeomorph.isClosedEmbedding.comp (hp.comp b.eF.toHomeomorph.isClosedEmbedding)
theorem eL_nrm_components (d : ℕ) (x : GA L (Fin n)) : b.eL (nrm (th σ n) d x) =
    ((nrm (GeometricComparison.shift (QuadraticLocalGLProduct n T) m) d (b.eL x).1.1, fun u => nrm ((b.le u).θ n) d ((b.eL x).1.2 u)),
      (nrm b.θS d (b.eL x).2.1, nrm (θM σ n) d (b.eL x).2.2)) := by
  have h1 := nrm_map (th σ n) (GeometricComparison.shift (QuadraticLocalGLProduct n T) m) (((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).comp
    b.eL.toMulEquiv.toMonoidHom) (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h2 := fun u : N => nrm_map (th σ n) ((b.le u).θ n) (((Pi.evalMonoidHom _ u).comp ((MonoidHom.snd _ _).comp
    (MonoidHom.fst _ _))).comp b.eL.toMulEquiv.toMonoidHom) (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h3 := nrm_map (th σ n) b.θS (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp b.eL.toMulEquiv.toMonoidHom)
    (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; rfl) d x
  have h4 := nrm_map (th σ n) (θM σ n) (((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)).comp b.eL.toMulEquiv.toMonoidHom)
    (fun x => by simp only [MonoidHom.comp_apply]; erw [th_apply, b.cj]; exact congrArg (θM σ n) (b.L_inf x).symm) d x
  exact Prod.ext (Prod.ext h1 (funext h2)) (Prod.ext h3 h4)
theorem nrm_δL (hσ : orderOf σ = m + 1) (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g')
    (γ : GL (Fin n) F) (δ : GL (Fin n) L)
    (hδ : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ) (c : ℝ) (k : ℤ) :
    nrm (th σ n) (m + 1) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) = iota b (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) := by
  rw [nrm_mul_cen _ _ _ _ (by rw [map_zpow, th_a]) (a_cen c k), map_mul, map_zpow, iota_rat,
    show ((m : ℝ) + 1) * c = ((m + 1 : ℕ) : ℝ) * c by push_cast; ring, scalarIdele_natCast_mul, map_pow, iota_a b hext,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm k]
  congr 1
  rw [← nrm_map (GeneralLinearGroup.map σ.toRingHom) (th σ n) (rationalToAdelicGL₄ L (Fin n)) (fun x => (th_rat x).symm), hδ]
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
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
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
theorem a_inf' {K : Type} [Field K] [NumberField K] {n : ℕ} (t : ℝ) (k : ℤ) (w : CP K) :
    ((scA (aI t) : GA K (Fin n)) ^ k).1.2 w =
      GeneralLinearGroup.scalar (Fin n) ((Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t)) ^ k) := by
  let ψ : GA K (Fin n) →* GL (Fin n) ℂ := (Pi.evalMonoidHom _ w).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))
  exact (map_zpow ψ _ k).trans (map_zpow (GeneralLinearGroup.scalar (Fin n)) _ k).symm
theorem reg {K : Type} [Field K] [NumberField K] {n : ℕ} (γ : GL (Fin n) K) (hγ : γ.val.charpoly.Separable) (t : ℝ) (k : ℤ) :
    IsRegularSemisimpleArchimedean (rationalToAdelicGL₄ K _ γ * (scA (aI t) : GA K (Fin n)) ^ k).1 := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rw [show (rationalToAdelicGL₄ K _ γ * (scA (aI t) : GA K (Fin n)) ^ k).1.1 w =
      GeneralLinearGroup.map (AutomorphicRepresentationsGL.reE w) γ * ((scA (aI t) : GA K (Fin n)) ^ k).1.1 w from rfl, a_inf]
    exact sep_scal _ _ (sep_map _ γ hγ)
  · rw [show (rationalToAdelicGL₄ K _ γ * (scA (aI t) : GA K (Fin n)) ^ k).1.2 w =
      GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE w) γ * ((scA (aI t) : GA K (Fin n)) ^ k).1.2 w from rfl, a_inf']
    exact sep_scal _ _ (sep_map _ γ hγ)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
theorem unimodular_haar_localProduct (m₀ : Measure (QuadraticLocalGLProduct n T)) [m₀.IsHaarMeasure] : IsTwoSidedHaarMeasure m₀ :=
  of_haar (Measure.pi fun v : T => mv n v.1) m₀
section comp
variable (hAP : AdelicToriProperties) (hn : 0 < n) {γ : GL (Fin n) F} (hγ : γ.val.charpoly.Separable)
include hAP hn hγ
theorem proper_and_comm_centralizer_fst_fst : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1, x * y = y * x := by
  have h2 : ∀ u : T, (((b.eF (rationalToAdelicGL₄ F _ γ)).1.1 u).val.charpoly.Separable) := fun u => by
    rw [b.F_T, component_rational_eq_map]; exact sep_map _ γ hγ
  exact ⟨ProperConjugation.prp_centralizer_pi fun u => ProperConjugation.isTwistedConjProperMod_of_separable hn (h2 u), ProperConjugation.comm_pi fun u => ProperConjugation.elementCentralizer_comm_of_separable hn (h2 u)⟩
theorem B_sep (u : N) : ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u).val.charpoly.Separable := by
  rw [b.F_N, component_rational_eq_map]; exact sep_map _ γ hγ
theorem hasCP_eF_ratG : HasCharpolyAwayFrom (T ∪ N) (b.eF (rationalToAdelicGL₄ F _ γ)).2.1.1 γ.val.charpoly := fun w hw => by
  rw [b.F_S _ w hw, component_rational_eq_map, charpoly_generalLinearGroup_map]
theorem proper_and_comm_centralizer_snd_fst : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1, x * y = y * x := by
  have := (hAP F n hn).1 (T ∪ N) _ _ hγ (C_eval hAP hn hγ) (hasCP_eF_ratG b hAP hn hγ)
  exact ⟨this.1, this.2.2.1⟩
theorem proper_and_comm_centralizer_snd_snd : IsTwistedConjProperMod (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype id (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 ∧
    ∀ x ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2, ∀ y ∈ ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2, x * y = y * x := by
  have h1 := (hAP F n hn).2.1 (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 (fun w => by rw [b.F_inf]; exact sep_map _ γ hγ)
    (fun w => by rw [b.F_inf]; exact sep_map _ γ hγ)
  exact ⟨h1.1, h1.2.1⟩
end comp
theorem eF_ratG_mul_central_zpow (hext : ∀ g g' : GF F n, (∀ v, cp v g = cp v g') → g = g') (γ : GL (Fin n) F) (t : ℝ) (k : ℤ) :
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).1.1 = (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 ∧
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).1.2 = (b.eF (rationalToAdelicGL₄ F _ γ)).1.2 ∧
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).2.1 = (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 ∧
    (b.eF (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k)).2.2 = (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 * ((scA (aI t) : GA F (Fin n)) ^ k).1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_zpow, Prod.fst_mul, Prod.fst_mul, fst_zpow', fst_zpow', eF_scA_aI_fst_fst, _root_.one_zpow, mul_one]
  · rw [map_mul, map_zpow, Prod.fst_mul, Prod.snd_mul, fst_zpow', snd_zpow', eF_scA_aI_fst_snd, _root_.one_zpow, mul_one]
  · rw [map_mul, map_zpow, Prod.snd_mul, Prod.fst_mul, snd_zpow', fst_zpow', eF_scA_aI_snd_fst b hext, _root_.one_zpow, mul_one]
  · rw [b.F_inf, b.F_inf]; rfl
def Psi (m₀ : Measure (QuadraticLocalGLProduct n T)) (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (B : ArchimedeanGL₄ F n → ℂ)
    (y : GA F (Fin n)) : ℂ :=
  cvF m₀ m φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * (one (T ∪ N) (b.eF y).2.1 * B (b.eF y).2.2)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem clsF (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hAP : AdelicToriProperties) (hn : 0 < n) (hsF : Soft F n) (γ : GL (Fin n) F)
    (hγ : Irreducible γ.val.charpoly) (c : ℝ) (k : ℤ) (μF : Measure (GA F (Fin n))) (m₀ : Measure (QuadraticLocalGLProduct n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [sF.IsHaarMeasure]
    (hμF : μF.map b.eF = (m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n)))
    (νA : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1)) (νB : ∀ u : N, Measure (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)))
    (νS : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)) (νI : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2))
    [νA.IsHaarMeasure] [∀ u, (νB u).IsHaarMeasure] [νS.IsHaarMeasure] [νI.IsHaarMeasure]
    (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (hf : ∀ u, IsLocallyConstantCompactSupport₂ (f u)) (B : ArchimedeanGL₄ F n → ℂ)
    (hB : Continuous B ∧ HasCompactSupport B) :
    Integrable (fun x => Psi b m₀ φ₀ f B ((MonoidHom.id _ x)⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) * x))
      (qm (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) μF) ∧
    TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) μF
      (MonoidHom.id _) (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k) (Psi b m₀ φ₀ f B) =
    TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype νA m₀ id (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 (cvF m₀ m φ₀) *
      (∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype (νB u) (mF u) id ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (f u)) *
      (TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype νS sF id (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 (one (T ∪ N)) *
       TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype νI (mI F n) id
         (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 B) := by
  haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := hsF.lgS (T ∪ N)
  have hsep : γ.val.charpoly.Separable := hγ.separable
  obtain ⟨pA0, cA0⟩ := proper_and_comm_centralizer_fst_fst b hAP hn hsep
  obtain ⟨pS0, cS0⟩ := proper_and_comm_centralizer_snd_fst b hAP hn hsep
  obtain ⟨pI0, cI0⟩ := proper_and_comm_centralizer_snd_snd b hAP hn hsep
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) := fun u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : IsTwoSidedHaarMeasure νA := IsTwoSidedHaarMeasure.of_comm' νA (fun x y => Subtype.ext (cA0 x x.2 y y.2))
  haveI : ∀ u, IsTwoSidedHaarMeasure (νB u) := fun u => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn hsep u) x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νS := IsTwoSidedHaarMeasure.of_comm' νS (fun x y => Subtype.ext (cS0 x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νI := IsTwoSidedHaarMeasure.of_comm' νI (fun x y => Subtype.ext (cI0 x x.2 y y.2))
  haveI := hsF.lgA
  haveI := unimodular_haar_localProduct m₀; haveI := fun u : N => hsF.localHaarTwoSided u.1 (mF u) inferInstance
  haveI := hsF.uhS _ sF inferInstance
  haveI : IsTwoSidedHaarMeasure ((m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n))) := inferInstance
  haveI : μF.IsHaarMeasure := haar_of_map b.eF μF _ hμF
  haveI := hsF.uhA μF inferInstance
  haveI : LG (ElementCentralizer (rationalToAdelicGL₄ F _ γ)) := LG.sub _ (Set.isClosed_centralizer _)
  have cT := ((hAP F n hn).2.2.2 1 one_pos γ hγ).2.1
  haveI : IsTwoSidedHaarMeasure ((νA.prod (Measure.pi νB)).prod (νS.prod νI)) := inferInstance
  haveI : (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm).IsHaarMeasure :=
    (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm.isHaarMeasure_map _
  haveI : IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) :=
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (cT x x.2 y y.2))
  obtain ⟨e0, e1, e2, e3⟩ := eF_ratG_mul_central_zpow b hsF.ext γ ((m + 1) * c) k
  have hz := central_zpow_archimedean_commute (K := F) (n := n) ((m + 1) * c) k
  obtain ⟨h1, h2⟩ := twistedOrbitalIntegral_four_factors qt qp qm' μF m₀ mF sF (mI F n) b.eF hμF (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype (isClosedEmbedding_elementCentralizer_subtype (rationalToAdelicGL₄ F _ γ))
    (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) (fun u => (ElementCentralizer _).subtype) (fun u => isClosedEmbedding_elementCentralizer_subtype _) (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _)
    (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)) (fun t => rfl) νA νB νS νI
    (MonoidHom.id _) (MonoidHom.id _) (fun u => MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) continuous_id
    (fun u => continuous_id) continuous_id continuous_id (fun x => rfl) ((rationalToAdelicGL₄ F _ γ) * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)
    (fun t => by rw [e0]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun u t => by rw [e1]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun t => by rw [e2]; exact fix0 (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (fun t => by rw [e3]; exact fix_cen _ _ _ hz (Subgroup.mem_centralizer_singleton_iff.1 t.2))
    (by rw [e0]; exact pA0) (fun u => by rw [e1]; exact ProperConjugation.isTwistedConjProperMod_of_separable hn (B_sep b hAP hn hsep u))
    (by rw [e2]; exact pS0) (by rw [e3]; exact isTwistedConjProperMod_mul_of_commute _ _ _ hz pI0) (cvF m₀ m φ₀) f (one (T ∪ N)) B (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution m φ₀ hφ₀)
    (fun u => ⟨(hf u).1.continuous, (hf u).2⟩) ⟨(hsF.one_locConstCompact _).1.continuous, (hsF.one_locConstCompact _).2⟩ hB
  rw [e0, e1, e2] at h2
  exact ⟨h1, h2⟩
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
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
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
theorem le_fix' (u : N) (y : GLv (Fin n) u.1) : (b.le u).θ n ((b.le u).j n y) = (b.le u).j n y :=
  Units.ext (Matrix.ext fun i j => ((b.le u).fix _).2 ⟨_, rfl⟩)
def Phi (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (A : ArchimedeanGL₄ L n → ℂ) (y : GA L (Fin n)) : ℂ :=
  (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * (one b.SL (b.eL y).2.1 * A (b.eL y).2.2)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem clsL (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (hQS : OrbitalIntegralCyclicShift) (hAP : AdelicToriProperties) (hn : 0 < n) (hσ : orderOf σ = m + 1) (hsF : Soft F n) (hsL : Soft L n)
    (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hTPL : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep) (hTPS : TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _))
    (hTPI : TwistedCentraliserProperties wI (θM σ n) (m + 1) IsRegularSemisimpleArchimedean) (hθj : ∀ x, θM σ n (wI x) = wI x)
    (γ : GL (Fin n) F) (hγ : Irreducible γ.val.charpoly) (δ : GL (Fin n) L)
    (hδc : Commute δ (GeneralLinearGroup.map (algebraMap F L) γ))
    (hδn : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ)
    (c : ℝ) (k : ℤ) (μL : Measure (GA L (Fin n))) (m₀ : Measure (QuadraticLocalGLProduct n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u)))
    (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL)) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [∀ u, (mL u).IsHaarMeasure] [sF.IsHaarMeasure] [sL.IsHaarMeasure]
    (hμL : μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n)))
    (νA : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1)) (νB : ∀ u : N, Measure (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)))
    (νS : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)) (νI : Measure (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2))
    [νA.IsHaarMeasure] [∀ u, (νB u).IsHaarMeasure] [νS.IsHaarMeasure] [νI.IsHaarMeasure]
    (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ) (cU : ℝ)
    (hφ : ∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u))
    (hOMS : OrbitalIntegralsMatch b.jS b.θS (m + 1) sF sL (HasRegularRationalCharpoly _) cU (one b.SL) (one (T ∪ N)))
    (A : ArchimedeanGL₄ L n → ℂ) (Bf : ArchimedeanGL₄ F n → ℂ) (hA : Continuous A ∧ HasCompactSupport A)
    (hOMI : OrbitalIntegralsMatch wI (θM σ n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleArchimedean 1 A Bf) :
    Integrable (fun x => Phi b φ₀ φ A ((th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * x))
      (qm ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype)
        (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) μL) ∧
    (∀ t : ElementCentralizer (rationalToAdelicGL₄ F _ γ), (th σ n (iota b t))⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) * iota b t =
      rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) ∧
    TwistedOrbitalIntegral₂ ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm)
      μL (th σ n) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) (Phi b φ₀ φ A) = cU * (∏ u, a u) *
    (TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype νA m₀ id (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 (cvF m₀ m φ₀) *
      (∏ u, TwistedOrbitalIntegral₂ (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype (νB u) (mF u) id ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (f u)) *
      (TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype νS sF id (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 (one (T ∪ N)) *
       TwistedOrbitalIntegral₂ (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype νI (mI F n) id
         (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 Bf)) := by
  haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := fun v : Pl L => hsL.hasCompactOpenSubgroupBasis_local v
  haveI := hsF.lgS (T ∪ N); haveI := hsL.lgS b.SL
  have hsep : γ.val.charpoly.Separable := hγ.separable
  obtain ⟨pA0, cA0⟩ := proper_and_comm_centralizer_fst_fst b hAP hn hsep
  obtain ⟨pS0, cS0⟩ := proper_and_comm_centralizer_snd_fst b hAP hn hsep
  obtain ⟨pI0, cI0⟩ := proper_and_comm_centralizer_snd_snd b hAP hn hsep
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : ∀ u, LG (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) := fun u => LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : LG (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2) := LG.sub _ (Set.isClosed_centralizer _)
  haveI : IsTwoSidedHaarMeasure νA := IsTwoSidedHaarMeasure.of_comm' νA (fun x y => Subtype.ext (cA0 x x.2 y y.2))
  haveI : ∀ u, IsTwoSidedHaarMeasure (νB u) := fun u => IsTwoSidedHaarMeasure.of_comm' _ (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn hsep u) x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νS := IsTwoSidedHaarMeasure.of_comm' νS (fun x y => Subtype.ext (cS0 x x.2 y y.2))
  haveI : IsTwoSidedHaarMeasure νI := IsTwoSidedHaarMeasure.of_comm' νI (fun x y => Subtype.ext (cI0 x x.2 y y.2))
  haveI := hsF.lgA; haveI := hsL.lgA
  haveI := unimodular_haar_localProduct m₀; haveI := fun u : N => hsL.localHaarTwoSided _ (mL u) inferInstance
  haveI := hsL.uhS _ sL inferInstance
  haveI : IsTwoSidedHaarMeasure (((Measure.pi fun _ : Fin (m + 1) => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n))) := inferInstance
  haveI : μL.IsHaarMeasure := haar_of_map b.eL μL _ hμL
  haveI := hsL.uhA μL inferInstance
  haveI : LG (ElementCentralizer (rationalToAdelicGL₄ F _ γ)) := LG.sub _ (Set.isClosed_centralizer _)
  have cT := ((hAP F n hn).2.2.2 1 one_pos γ hγ).2.1
  haveI : IsTwoSidedHaarMeasure ((νA.prod (Measure.pi νB)).prod (νS.prod νI)) := inferInstance
  haveI : (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm).IsHaarMeasure :=
    (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm.isHaarMeasure_map _
  haveI : IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod (νS.prod νI)).map (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).symm) :=
    IsTwoSidedHaarMeasure.of_comm' _ (fun x y => Subtype.ext (cT x x.2 y y.2))
  have hN := nrm_δL b hσ hsF.ext γ δ hδn c k
  have hNe := eL_nrm_components b (m + 1) (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)
  rw [hN, extensionDecomposition_iota, componentEmbedding_apply₃] at hNe
  obtain ⟨e0, e1, e2, e3⟩ := eF_ratG_mul_central_zpow b hsF.ext γ ((m + 1) * c) k
  have hz := central_zpow_archimedean_commute (K := F) (n := n) ((m + 1) * c) k
  have nA := (congrArg (fun p => p.1.1) hNe).symm
  dsimp only at nA
  have nB := fun u => (congrFun (congrArg (fun p => p.1.2) hNe) u).symm
  have nS := (congrArg (fun p => p.2.1) hNe).symm
  have nI := (congrArg (fun p => p.2.2) hNe).symm
  dsimp only at nB nS nI
  simp only [e0] at nA
  simp only [e1] at nB
  simp only [e2] at nS
  have hcL : Commute (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k) (iota b (rationalToAdelicGL₄ F _ γ * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k)) := by
    rw [map_mul, iota_rat, map_zpow, iota_a b hsF.ext]
    exact ((hδc.map (rationalToAdelicGL₄ L (Fin n))).mul_right (a_cen _ _ _).symm).mul_left (a_cen c k _)
  have hcE := hcL.map b.eL.toMulEquiv.toMonoidHom
  change Commute (b.eL _) (b.eL _) at hcE
  rw [extensionDecomposition_iota, componentEmbedding_apply₃] at hcE
  have hdA : ∀ j, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 j) (b.eF (rationalToAdelicGL₄ F _ γ)).1.1 := fun j => by
    rw [← e0]; have h := congrArg (fun p => p.1.1 j) hcE.eq; exact h
  have cB : ∀ u, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u) ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) :=
    fun u => by rw [← e1]; have h := congrArg (fun p => p.1.2 u) hcE.eq; exact h
  have cS : Commute (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.1 (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) := by
    rw [← e2]; have h := congrArg (fun p => p.2.1) hcE.eq; exact h
  have cI : Commute (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2
      (wI (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2) := by
    have h := congrArg (fun p => p.2.2) hcE.eq; exact h
  have hct : ∀ (t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) j, Commute ((b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 j) (t : QuadraticLocalGLProduct n T) :=
    fun t j => cA0 _ (Subgroup.mem_centralizer_singleton_iff.2 (hdA j).eq) t t.2
  have qs := hQS (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1) (QuadraticLocalGLProduct n T) νA m₀ (ElementCentralizer _).subtype (isClosedEmbedding_elementCentralizer_subtype _) m
    (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 (b.eF (rationalToAdelicGL₄ F _ γ)).1.1
    ((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) (fun t j => rfl) hct
    (by rw [← nrm_shift, nA]) pA0
  have tB := fun u => (hTPL u).2 ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u) (B_sep b hAP hn hsep u) _ (cB u) (nB u)
  have hR : HasRegularRationalCharpoly _ (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 := ⟨_, hsep, C_eval hAP hn hsep, hasCP_eF_ratG b hAP hn hsep⟩
  have tS := hTPS.2 (b.eF (rationalToAdelicGL₄ F _ γ)).2.1 hR _ cS nS
  have hRI : IsRegularSemisimpleArchimedean (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 := by
    rw [b.F_inf]; exact reg γ hsep _ k
  have tI := hTPI.2 _ hRI _ cI nI
  have hCz : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 = ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2 := by
    rw [e3]; exact centralizer_mul_central₂ _ _ hz
  have pI := subgroup_pred_of_eq hCz (fun S => IsTwistedConjProperMod (wI.comp S.subtype) (θM σ n) (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2) tI.1
  have kI := subgroup_pred_of_eq hCz (fun S => ∀ t ∈ S, Commute (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 (wI t)) tI.2.1
  have oI := subgroup_pred_of_eq hCz (fun S => ∀ ν : Measure S, ν.IsHaarMeasure → TwistedOrbitalIntegral₂ (wI.comp S.subtype) ν (mI L n) (θM σ n)
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 A =
      1 * TwistedOrbitalIntegral₂ S.subtype ν (mI F n) id (b.eF (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ k)).2.2 Bf)
    (fun ν hν => (hOMI _ hRI).1 _ cI nI ν hν) νI inferInstance
  have fA : ∀ t, (shift (QuadraticLocalGLProduct n T) m (((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 * ((MonoidHom.pi fun _ => MonoidHom.id _).comp (ElementCentralizer _).subtype) t =
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.1 := fun t => funext fun j => fix0 (hct t j).eq.symm
  have fB : ∀ u (t : ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)), ((b.le u).θ n (((b.le u).j n).comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u * ((b.le u).j n).comp (ElementCentralizer _).subtype t =
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).1.2 u := fun u t => by
    rw [MonoidHom.comp_apply, le_fix']; exact fix0 ((tB u).2.1 t t.2).eq.symm
  have fS : ∀ t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1, (b.θS.toMulEquiv.toMonoidHom (b.jS.comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.1 * b.jS.comp (ElementCentralizer _).subtype t = (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.1 :=
    fun t => by
      change (b.θS (b.jS t))⁻¹ * _ * _ = _; rw [twist_jS b hx hsL.ext]; exact fix0 (tS.2.1 t t.2).eq.symm
  have fI : ∀ t : ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2, (θM σ n (wI.comp (ElementCentralizer _).subtype t))⁻¹ *
      (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 * wI.comp (ElementCentralizer _).subtype t = (b.eL (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ k)).2.2 :=
    fun t => by
      rw [MonoidHom.comp_apply, hθj]; exact fix0 (kI t t.2).eq.symm
  have hs : ∀ t, b.eL ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype t) = prodPiProdMonoidHom ((MonoidHom.pi fun _ => MonoidHom.id _).comp
      (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype) (fun u => ((b.le u).j n).comp (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype)
      ((b.jS.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype).prodMap (wI.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype))
      (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ) t) := fun t => by
    rw [MonoidHom.comp_apply, extensionDecomposition_iota]; rfl
  have hθ : ∀ x, b.eL (th σ n x) = ((shift (QuadraticLocalGLProduct n T) m (b.eL x).1.1, fun u => (b.le u).θ n ((b.eL x).1.2 u)),
      (b.θS.toMulEquiv.toMonoidHom (b.eL x).2.1, θM σ n (b.eL x).2.2)) := fun x => by
    rw [th_apply, b.cj, b.L_inf]; rfl
  obtain ⟨h1, h2⟩ := twistedOrbitalIntegral_four_factors hQT hQP hQM μL (Measure.pi fun _ => m₀) mL sL (mI L n) b.eL hμL
    ((iota b).comp (ElementCentralizer (rationalToAdelicGL₄ F _ γ)).subtype) ((iota_emb b (fun u => (hTPL u).1) hTPS.1 hTPI.1).comp (isClosedEmbedding_elementCentralizer_subtype _))
    ((MonoidHom.pi fun _ => MonoidHom.id (QuadraticLocalGLProduct n T)).comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).1.1).subtype)
    ((diag_emb _ m).comp (isClosedEmbedding_elementCentralizer_subtype _))
    (fun u => ((b.le u).j n).comp (ElementCentralizer ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)).subtype) (fun u => ((hTPL u).1).comp (isClosedEmbedding_elementCentralizer_subtype _))
    (b.jS.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.1).subtype) (hTPS.1.comp (isClosedEmbedding_elementCentralizer_subtype _))
    (wI.comp (ElementCentralizer (b.eF (rationalToAdelicGL₄ F _ γ)).2.2).subtype) (hTPI.1.comp (isClosedEmbedding_elementCentralizer_subtype _)) (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)) hs νA νB νS νI
    (th σ n) (shift _ m) (fun u => (b.le u).θ n) b.θS.toMulEquiv.toMonoidHom (θM σ n) (shift_cont _ m) (fun u => le_cont _)
    b.θS.continuous (θM_cont σ n) hθ _ fA fB fS fI qs.1 (fun u => (tB u).1) tS.1 pI (fun x => ∏ j, φ₀ j (x j)) φ (one b.SL) A
    (continuous_and_hasCompactSupport_prod φ₀ hφ₀) (fun u => ⟨(hφ u).1.1.continuous, (hφ u).1.2⟩) ⟨(hsL.one_locConstCompact _).1.continuous, (hsL.one_locConstCompact _).2⟩ hA
  refine ⟨h1, ?_, ?_⟩
  · exact twisted_fixed_of_four_components b.eL _ _ _ _ _ (centralizerProductEquiv b.eF (rationalToAdelicGL₄ F _ γ)).toMulEquiv hs _ _ _ _ _ hθ _ fA fB fS fI
  have qA := (qs.2 φ₀ hφ₀).2.2
  have oB := fun u => ((hφ u).2 _ (B_sep b hAP hn hsep u)).1 _ (cB u) (nB u) (νB u) inferInstance
  have oS := (hOMS _ hR).1 _ cS nS νS inferInstance
  change TwistedOrbitalIntegral₂ _ _ _ _ _ (fun y => (fun x => ∏ j, φ₀ j (x j)) (b.eL y).1.1 * (∏ u, φ u ((b.eL y).1.2 u)) *
    (one b.SL (b.eL y).2.1 * A (b.eL y).2.2)) = _
  rw [h2]
  erw [qA, oS, oI]
  rw [Finset.prod_congr rfl (fun u _ => oB u), Finset.prod_mul_distrib]
  ring
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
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
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison SimpleTraceFormula.BaseChangeClassIndex
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem geoL (hAP : AdelicToriProperties) (hn : 0 < n) (hsF : Soft F n) (hsL : Soft L n) (ι₀ : GA F (Fin n) →* GA L (Fin n))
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
    (hS : AdelicGroupProperties) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (γ : GL (Fin n) F) (hirr : Irreducible γ.val.charpoly) (δ : GL (Fin n) L)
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
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
end
end
section
open scoped TensorProduct
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison SimpleTraceFormula.CyclicCentraliserAlgebra DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
theorem sl_N (hn : 0 < n) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (u : N) (l : L) :
    (b.le u).s (algebraMap L _ l) = algebraMap L _ (σ l) := by
  by_cases l0 : l = 0
  · simp [l0]
  let c : Lˣ := Units.mk0 l l0
  let gl : GL (Fin n) L := GeneralLinearGroup.scalar (Fin n) c
  have h1 := congrArg (fun z => z.1.2 u) (b.cj (rationalToAdelicGL₄ L _ gl))
  simp only at h1
  rw [b.L_N, b.L_N, galoisConj_rationalPoint, component_rational_eq_map, component_rational_eq_map] at h1
  have := congrArg (fun z : GL (Fin n) _ => z.val ⟨0, hn⟩ ⟨0, hn⟩) h1
  simpa [gl, c, GeneralLinearGroup.scalar] using this.symm
variable [FiniteDimensional F L] [IsGalois F L]
theorem local_all (hd : Module.finrank F L = m + 1) (hm : 0 < m) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (h1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (h2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (h3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (h6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (QuadraticBaseChangeDatum₂ σ m n T N wI))
    (b : QuadraticBaseChangeDatum₂ σ m n T N wI) {γ : GL (Fin n) F} (hs : γ.val.charpoly.Separable)
    (hNl : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u))
    (hSl : ∃ δ, Commute δ (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) ∧ nrm b.θS (m + 1) δ = b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)
    {E : Type} [Field E] [Algebra F E] (hE : IsField (E ⊗[F] L)) (u : Pl F) (φ : Fv F u →ₐ[F] E)
    {a : E} (ha : aeval a γ.val.charpoly = 0) : ∃ y : E ⊗[F] L, Algebra.norm E y = a := by
  have hσ := gen hd ho
  have hns := noSplit (by omega) hE φ
  have huT : u ∉ T := fun h => hns ⟨b.wT ⟨u, h⟩ ⟨0, by omega⟩, (b.ιT ⟨u, h⟩ _).toRingHom, (b.ιT_ext _ _).1,
    (b.ιT ⟨u, h⟩ _).surjective⟩
  by_cases huN : u ∈ N
  · let u' : N := ⟨u, huN⟩
    obtain ⟨δ, hc, hN⟩ := hNl u'
    have e : (b.le u').j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u') =
        GeneralLinearGroup.map (b.le u').ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ) := by
      rw [b.F_N]; exact congrArg _ (component_rational_eq_map u γ)
    rw [e] at hc hN
    exact loc_core hd hσ hn hE u φ (b.le_ext u') (b.le u').s.toRingHom (fun c => ((b.le u').fix _).2 ⟨c, rfl⟩)
      (sl_N hn b u') hs ha δ hc hN
  · have huS : u ∉ T ∪ N := by simp [huT, huN]
    obtain ⟨δ, hc, hN⟩ := hSl
    obtain ⟨b'⟩ := h6 ∅ {u} (by simp) (by simpa using hns)
    let u' : ({u} : Finset (Pl F)) := ⟨u, Finset.mem_singleton_self u⟩
    let x := b'.w u'
    let ι := (b'.le u').ι
    have hι : IsExt ι := b'.le_ext u'
    have hy : AutomorphicRepresentationsGL.plE σ.toRingEquiv x = x := by
      obtain ⟨u2, ι2, hi2⟩ := h1 (AutomorphicRepresentationsGL.plE σ.toRingEquiv x)
      have e1 : IsExt ((AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv x).toRingHom.comp ι2) := ⟨(AutomorphicRepresentationsGL.continuous_completionTransportEquiv x).comp hi2.1, fun a => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hi2.2]
        exact (AutomorphicRepresentationsGL.completionTransportEquiv_toV x _).trans (congrArg _ (σ.commutes a))⟩
      obtain rfl := h2 x u2 u _ ι e1 hι
      exact b'.w_uniq u' _ ι2 hi2
    obtain ⟨s, sc, sl, sg⟩ := sData (n := n) x hy
    have sι : ∀ c, s (ι c) = ι c := fun c => by
      have e2 : IsExt (s.toRingHom.comp ι) := ⟨sc.comp hι.1, fun a => by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hι.2]
        exact (sl _).trans (congrArg _ (σ.commutes a))⟩
      exact congrArg (fun f : Fv F u →+* Fv L x => f c) (h3 x u _ ι e2 hι)
    let π : FiniteAdelicGLAwayFrom₂ n b.SL →* GL (Fin n) (Fv L x) := (cp x).comp (FiniteAdelicGLAwayFrom₂ n b.SL).subtype
    have hπ : ∀ g, π (b.θS g) = GeneralLinearGroup.map s.toRingHom (π g) := fun g => by
      change cp x (b.θS g).1 = _
      rw [θS_val b]; exact sg _
    have eJ : π (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) =
        GeneralLinearGroup.map ι (GeneralLinearGroup.map (algebraMap F (Fv F u)) γ) := by
      change cp x (b.jS _).1 = _
      rw [b.j_S _ u x ι hι, b.F_S _ u huS, component_rational_eq_map]
    refine loc_core hd hσ hn hE u φ hι s.toRingHom sι sl hs ha (π δ) ?_ ?_
    · rw [← eJ]; exact hc.map π
    · rw [← eJ, ← hN]; exact (nrm_map _ _ π hπ _ _).symm
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
end
end
section
open scoped TensorProduct
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison SimpleTraceFormula.CyclicCentraliserAlgebra DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
theorem pos_root (hm : m = 1) (hn : 0 < n) (hre : ReP σ wI) (γ : GL (Fin n) F) (hsep : γ.val.charpoly.Separable) (t : ℝ) (k : ℤ)
    (hδ : ∃ δ, Commute δ (wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) ∧
      nrm (θM σ n) (m + 1) δ = wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1)
    {K : Type} [Field K] [Algebra F K] (a : K) (ha0 : a ≠ 0) (ha : aeval a γ.val.charpoly = 0) (φ : K →+* ℝ) : 0 < φ a := by
  subst hm
  obtain ⟨δ, hc, hN⟩ := hδ
  let ψ : F →+* ℝ := φ.comp (algebraMap F K)
  obtain ⟨p, hp⟩ := ex_place ψ
  let s : ℝˣ := (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) ^ k
  have hs : 0 < (s : ℝ) := by
    rw [Units.val_zpow_eq_zpow_val]; exact zpow_pos (Real.exp_pos t) k
  let R : GL (Fin n) ℝ := GeneralLinearGroup.map ψ γ * GeneralLinearGroup.scalar (Fin n) s
  obtain ⟨π, hπ1, hπ2⟩ := hre p
  have hg : π (wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) = GeneralLinearGroup.map Complex.ofRealHom R := by
    rw [hπ1]
    change GeneralLinearGroup.map Complex.ofRealHom
      (GeneralLinearGroup.map (AutomorphicRepresentationsGL.reE p) γ * ((scA (aI t) : GA F (Fin n)) ^ k).1.1 p) = _
    rw [a_inf, hp]
  have hc' : Commute (π δ) (GeneralLinearGroup.map Complex.ofRealHom R) := hg ▸ hc.map π
  have hN' : nrm (GeneralLinearGroup.map (starRingEnd ℂ)) 2 (π δ) = GeneralLinearGroup.map Complex.ofRealHom R := by
    rw [← hg, ← hN]
    exact (nrm_map (θM σ n) _ π hπ2 _ _).symm
  have hr : (γ.val.map ψ).charpoly.eval (φ a) = 0 := by
    rw [Matrix.charpoly_map, eval_map]
    have := congrArg φ ha
    rw [aeval_def, hom_eval₂, map_zero] at this
    exact this
  rw [Matrix.eval_charpoly] at hr
  obtain ⟨v0, hv0, hv1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hr
  have hv2 : γ.val.map ψ *ᵥ v0 = φ a • v0 := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv1
    rw [← hv1]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hv3 : R.val *ᵥ v0 = ((s : ℝ) * φ a) • v0 := by
    rw [scal_val, Matrix.smul_mulVec, show (GeneralLinearGroup.map ψ γ).val = γ.val.map ψ from rfl, hv2, smul_smul]
  have hv : (GeneralLinearGroup.map Complex.ofRealHom R).val *ᵥ (Complex.ofRealHom ∘ v0) =
      (((s : ℝ) * φ a : ℝ) : ℂ) • (Complex.ofRealHom ∘ v0) := by
    ext i
    have := Complex.ofRealHom.map_mulVec R.val v0 i
    rw [hv3] at this
    rw [show (GeneralLinearGroup.map Complex.ofRealHom R).val = R.val.map Complex.ofRealHom from rfl]
    simpa using this.symm
  have hv4 : Complex.ofRealHom ∘ v0 ≠ 0 := fun e => hv0 (funext fun i => Complex.ofReal_injective (by
    simpa using congrFun e i))
  have hsR : (GeneralLinearGroup.map Complex.ofRealHom R).val.charpoly.Separable :=
    sep_map _ _ (sep_scal _ _ (sep_map _ γ hsep))
  obtain ⟨y, hy⟩ := eig_norm (Field.toIsField ℂ) hn (starRingEnd ℂ) 2 hsR hv hv4 (fun i => Complex.conj_ofReal _) hc' hN'
  have hφ0 : φ a ≠ 0 := fun e => ha0 (φ.injective (by rw [e, map_zero]))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Function.iterate_zero, id, Function.iterate_one,
    Complex.mul_conj] at hy
  have hy' : Complex.normSq y = (s : ℝ) * φ a := Complex.ofReal_injective hy
  have h0 : 0 ≤ (s : ℝ) * φ a := hy' ▸ Complex.normSq_nonneg y
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h0 hs) hφ0.symm
theorem gcHN [FiniteDimensional F L] [IsGalois F L] (hm : m = 1) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n) (hre : ReP σ wI)
    (h1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (h2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (h3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (h6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (QuadraticBaseChangeDatum₂ σ m n T N wI))
    (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (γ : GL (Fin n) F) (hirr : Irreducible γ.val.charpoly)
    (hNl : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ)).1.2 u))
    (hSl : ∃ δ, Commute δ (b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1) ∧ nrm b.θS (m + 1) δ = b.jS (b.eF (rationalToAdelicGL₄ F _ γ)).2.1)
    (t : ℝ) (k : ℤ) (hδ : ∃ δ, Commute δ (wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) ∧
      nrm (θM σ n) (m + 1) δ = wI (rationalToAdelicGL₄ F _ γ * (scA (aI t) : GA F (Fin n)) ^ k).1) :
    ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ := by
  have hσ := gen hd ho
  have hp' : (Module.finrank F L).Prime := by rw [hd, hm]; exact Nat.prime_two
  have hm0 : 0 < m := by omega
  set P := γ.val.charpoly with hP
  have : Fact (Irreducible P) := ⟨hirr⟩
  have : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField (AdjoinRoot P) := NumberField.of_module_finite F (AdjoinRoot P)
  have hr : aeval (AdjoinRoot.root P) P = 0 := by
    simp [aeval_def]
  have a0 : AdjoinRoot.root P ≠ 0 := fun e => by
    have h0 : P.coeff 0 ≠ 0 := fun c => (Matrix.isUnits_det_units γ).ne_zero (by
      rw [Matrix.det_eq_sign_charpoly_coeff, ← hP, c, mul_zero])
    rw [e, aeval_def, eval₂_at_zero] at hr
    exact h0 ((algebraMap F (AdjoinRoot P)).injective (by rw [hr, map_zero]))
  obtain ⟨y, hy⟩ : ∃ y : AdjoinRoot P ⊗[F] L, Algebra.norm (AdjoinRoot P) y = AdjoinRoot.root P := by
    rcases isField_tensor_or_norm_surjective (K := AdjoinRoot P) hp' with hF | hall
    · refine hasse' hp' (by rw [hd, hm]) hF _ a0 (fun w => ?_)
        (fun φ => pos_root hm hn hre γ hirr.separable t k hδ _ a0 hr φ)
      rcases isField_tensor_or_norm_surjective (E := F) (L := L) (K := Fv (AdjoinRoot P) w) hp' with hE | hall
      · obtain ⟨u, ⟨φ⟩⟩ := ex_phi F w
        exact local_all hd hm0 ho hn h1 h2 h3 h6 b hirr.separable hNl hSl hE u φ
          (by rw [aeval_algebraMap_apply, hr, map_zero])
      · exact hall _
    · exact hall _
  set g := GeneralLinearGroup.map (algebraMap F L) γ with hg
  have hA : aeval g.val P = 0 := by
    rw [← aeval_map_algebraMap L, hP, ← Matrix.charpoly_map]
    exact Matrix.aeval_self_charpoly _
  have hgs : sm σ n g.val = g.val := sm_mF_eq_mF _
  obtain ⟨kf, hkf⟩ := ex_kf hA
  refine glob hd hσ kf (fun k => ?_) (fun k => ?_) a0 ?_ y hy g rfl
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective k
    rw [hkf]; exact comm_ae _ _
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective k
    rw [hkf]; exact sm_aeval_eq_self_of_fixed hgs p
  · rw [AdjoinRoot.root, hkf, aeval_X]
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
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
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison SimpleTraceFormula.ConjugacyIndexComparison SimpleTraceFormula.TwistedClassCompleteness
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
set_option maxHeartbeats 1000000 in
theorem gcCompF [FiniteDimensional F L] [IsGalois F L] (hm : m = 1) (hf : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (hS : AdelicGroupProperties) (hAP : AdelicToriProperties) (hre : ReP σ wI)
    (h1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (h2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (h3' : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (h6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (QuadraticBaseChangeDatum₂ σ m n T N wI))
    (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (c : ℝ) (hc : 0 < c) (m₀ : Measure (QuadraticLocalGLProduct n T)) (v : T)
    (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (B : ArchimedeanGL₄ F n → ℂ)
    (hE : ∀ y : Fin (m + 1) → QuadraticLocalGLProduct n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod v))
    (hNl : ∀ (u : N) (γ : GLv (Fin n) u.1), Sep γ → (∃ g : GLv (Fin n) u.1, f u (g⁻¹ * γ * g) ≠ 0) →
      ∃ δ, Commute δ ((b.le u).j n γ) ∧ nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n γ)
    (hSl : ∀ γ : FiniteAdelicGLAwayFrom₂ n (T ∪ N), HasRegularRationalCharpoly _ γ → (∃ g : FiniteAdelicGLAwayFrom₂ n (T ∪ N), one (T ∪ N) (g⁻¹ * γ * g) ≠ 0) →
      ∃ δ, Commute δ (b.jS γ) ∧ nrm b.θS (m + 1) δ = b.jS γ)
    (hIl : ∀ γ : ArchimedeanGL₄ F n, IsRegularSemisimpleArchimedean γ → (∃ g : ArchimedeanGL₄ F n, B (g⁻¹ * γ * g) ≠ 0) →
      ∃ δ, Commute δ (wI γ) ∧ nrm (θM σ n) (m + 1) δ = wI γ)
    (γ'' : GA F (Fin n)) (hγ'' : γ'' ∈ Gam F n ((m + 1) * c)) (x : GA F (Fin n))
    (hx : Psi b m₀ φ₀ f B (x⁻¹ * γ'' * x) ≠ 0) :
    ∃ (γ' : GL (Fin n) F) (k : ℤ), γ'' = rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k ∧ Irreducible γ'.val.charpoly ∧
      ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ') ∧
        nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ' := by
  obtain ⟨⟨γ', k⟩, rfl⟩ := Soft.mem_Gam.1 hγ''
  have hext := (hS F n).ext
  dsimp only at hx ⊢
  unfold Psi at hx
  have g1 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have g2 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have g3 := left_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have g4 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have hcj : ∀ w : Pl F, cp w (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x).2 =
      (cp w x.2)⁻¹ * cp w (rationalToAdelicGL₄ F _ γ').2 * cp w x.2 := fun w => by
    rw [conj_fin, map_mul, map_mul, map_inv]
  have hirr : Irreducible γ'.val.charpoly := by
    obtain ⟨y, hy, e⟩ := chain m₀ m φ₀ _ g1
    have hell : Irreducible ((List.ofFn y).reverse.prod v).val.charpoly := hE y hy
    rw [e, b.F_T, hcj, GeometricComparison.component_rational_eq_map] at hell
    have e3 : ((cp v.1 x.2)⁻¹ * GeneralLinearGroup.map (algebraMap F (Fv F v.1)) γ' * cp v.1 x.2).val.charpoly =
        (GeneralLinearGroup.map (algebraMap F (Fv F v.1)) γ').val.charpoly := by
      simp
    rw [e3, GeometricComparison.charpoly_generalLinearGroup_map] at hell
    exact Polynomial.Monic.irreducible_of_irreducible_map _ _ (Matrix.charpoly_monic _) hell
  have hsep : γ'.val.charpoly.Separable := hirr.separable
  have hN : ∀ u : N, ∃ δ, Commute δ ((b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ')).1.2 u)) ∧
      nrm ((b.le u).θ n) (m + 1) δ = (b.le u).j n ((b.eF (rationalToAdelicGL₄ F _ γ')).1.2 u) := fun u =>
    hNl u _ (B_sep b hAP hn hsep u) ⟨(b.eF x).1.2 u, by
      have := Finset.prod_ne_zero_iff.1 g2 u (Finset.mem_univ u)
      rwa [b.F_N, hcj, ← b.F_N, ← b.F_N] at this⟩
  obtain ⟨-, -, c2, -⟩ := eF_ratG_mul_central_zpow b hext γ' ((m + 1) * c) k
  have e2 : (b.eF (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x)).2.1 =
      ((b.eF x).2.1)⁻¹ * (b.eF (rationalToAdelicGL₄ F _ γ')).2.1 * (b.eF x).2.1 := by
    rw [← c2]; simp only [map_mul, map_inv, Prod.snd_mul, Prod.fst_mul, Prod.snd_inv, Prod.fst_inv]
  have hO := hSl (b.eF (rationalToAdelicGL₄ F _ γ')).2.1 ⟨_, hsep, C_eval hAP hn hsep, hasCP_eF_ratG b hAP hn hsep⟩
    ⟨(b.eF x).2.1, by rw [← e2]; exact g3⟩
  have e4 : (b.eF (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI ((m + 1) * c)) ^ k) * x)).2.2 =
      x.1⁻¹ * (rationalToAdelicGL₄ F (Fin n) γ' * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k).1 * x.1 := by
    rw [b.F_inf]; simp only [Prod.fst_mul, Prod.fst_inv]
  have hI := hIl (rationalToAdelicGL₄ F (Fin n) γ' * (scA (aI ((m + 1) * c)) : GA F (Fin n)) ^ k).1 (reg γ' hsep ((m + 1) * c) k)
    ⟨x.1, e4 ▸ g4⟩
  exact ⟨γ', k, rfl, hirr, gcHN hm hf ho hn hre h1 h2 h3' h6 b γ' hirr hN hO ((m + 1) * c) k hI⟩
open SimpleTraceFormula.TwistedClassCompleteness in
theorem charpoly_component_norm_twistedConj (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (ho : orderOf σ = m + 1) (v : T) (x : GA L (Fin n)) (β : GL (Fin n) L) (c : ℝ) (j : ℤ) :
    (GeneralLinearGroup.map (b.ιT v 0).toRingHom ((List.ofFn (b.eL ((GeometricComparison.th σ n x)⁻¹ *
      (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1).reverse.prod v)).val.charpoly =
    (GeneralLinearGroup.map (algebraMap L (Fv L (b.wT v 0)))
      (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β)).val.charpoly := by
  set y := (GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x with hy
  have hZ : nrm (GeometricComparison.th σ n) (m + 1) y = x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β) *
      (scA (aI c) ^ j) ^ (m + 1)) * x := by
    rw [hy, GeometricComparison.nrm_conj' _ _ _ _ (GeometricComparison.th_iter ho x), GeometricComparison.nrm_mul_cen _ _ _ _ (by rw [map_zpow, GeometricComparison.th_a]) (GeometricComparison.a_cen c j),
      ← GeometricComparison.nrm_map (GeneralLinearGroup.map σ.toRingHom) (GeometricComparison.th σ n) (rationalToAdelicGL₄ L (Fin n)) (fun x => (GeometricComparison.th_rat x).symm)]
  have hL := b.L_T (nrm (GeometricComparison.th σ n) (m + 1) y) v 0
  have hE : (b.eL (nrm (GeometricComparison.th σ n) (m + 1) y)).1.1 0 = (List.ofFn (b.eL y).1.1).reverse.prod := by
    rw [eL_nrm_components]; exact GeometricComparison.nrm_shift m _
  rw [hE] at hL
  rw [← hL, hZ]
  have ha : (((scA (aI c) : GA L (Fin n)) ^ j) ^ (m + 1)).2 = 1 := by
    rw [Prod.pow_snd, GeometricComparison.snd_zpow', GeometricComparison.scalarIdele_archimedean_snd, _root_.one_zpow, one_pow]
  have e : (x⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β) * (scA (aI c) ^ j) ^ (m + 1)) * x).2 =
      x.2⁻¹ * (rationalToAdelicGL₄ L _ (nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β)).2 * x.2 := by
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, ha, mul_one]
  rw [e, map_mul, map_mul, map_inv, GeometricComparison.component_rational_eq_map, charpoly_units_conj_inv]
theorem gcCompL [IsGalois F L] (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (hS : AdelicGroupProperties) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (c : ℝ) (hc : 0 < c) (v : T) (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ)
    (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (A : ArchimedeanGL₄ L n → ℂ)
    (hE : ∀ y : Fin (m + 1) → QuadraticLocalGLProduct n T, (∀ k, φ₀ k (y k) ≠ 0) → Ell ((List.ofFn y).reverse.prod v))
    (δ' : GA L (Fin n)) (hδ' : δ' ∈ Gam L n c) (x : GA L (Fin n)) (hx : Phi b φ₀ φ A ((GeometricComparison.th σ n x)⁻¹ * δ' * x) ≠ 0) :
    ∃ (γ : GL (Fin n) F) (δ : GL (Fin n) L) (j : ℤ) (g : GA L (Fin n)), g ∈ Gam L n c ∧
      Irreducible γ.val.charpoly ∧ Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ ∧
      δ' = (GeometricComparison.th σ n g)⁻¹ * (rationalToAdelicGL₄ L _ δ * scA (aI c) ^ j) * g := by
  obtain ⟨⟨β, j⟩, rfl, -⟩ := ((hS L n).mem hn c hc δ').1 hδ'
  dsimp only at hx ⊢
  have hy : ∀ k, φ₀ k ((b.eL ((GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1 k) ≠ 0 := by
    intro k h
    apply hx
    simp only [Phi]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h]
    simp
  have hell := hE _ hy
  obtain ⟨hdesc, hrest⟩ := cyclicGlobalAlgebra_holds F L σ m n hp hd ho hn
  obtain ⟨Q, hQ⟩ := hdesc β
  set Nβ := nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) β with hNβ
  have hext := b.ιT_ext v 0
  have hvcp : ((List.ofFn (b.eL ((GeometricComparison.th σ n x)⁻¹ * (rationalToAdelicGL₄ L _ β * scA (aI c) ^ j) * x)).1.1).reverse.prod v).val.charpoly =
      Q.map (algebraMap F (Fv F v.1)) := by
    apply Polynomial.map_injective (b.ιT v 0).toRingHom (b.ιT v 0).toRingHom.injective
    rw [← GeometricComparison.charpoly_generalLinearGroup_map, charpoly_component_norm_twistedConj b ho, GeometricComparison.charpoly_generalLinearGroup_map, hQ, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => (hext.1.2 a).symm ▸ rfl
  have hQm : Q.Monic := Polynomial.monic_of_injective (algebraMap F L).injective (by rw [← hQ]; exact charpoly_monic _)
  have hdeg : Q.natDegree = n := by
    rw [← natDegree_map_eq_of_injective (algebraMap F L).injective, ← hQ, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hirr : Irreducible Q := hQm.irreducible_of_irreducible_map (algebraMap F (Fv F v.1)) Q (by rw [← hvcp]; exact hell)
  obtain ⟨M, hM⟩ := MonicCharpolyExistence.ex_charpoly hQm hdeg
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (M.map (algebraMap F L)).det = Nβ.val.det := by
      rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, Matrix.charpoly_map, hM, hQ]
    have h2 : (M.map (algebraMap F L)).det = algebraMap F L M.det := ((algebraMap F L).map_det M).symm
    rw [h2, h0, map_zero] at h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 Nβ.isUnit).ne_zero h1.symm
  let γ : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero M hdet
  have hγ : γ.val.charpoly = Q := hM
  have hγi : Irreducible γ.val.charpoly := hγ ▸ hirr
  obtain ⟨h, hh⟩ := isConj_iff.1 (((hrest γ hγi).2.2) Nβ (by rw [hQ, GeometricComparison.charpoly_generalLinearGroup_map, hγ]))
  have hNδ : nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) ((GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹) =
      GeneralLinearGroup.map (algebraMap F L) γ := by
    rw [GeometricComparison.nrm_conj' _ _ _ _ (CyclicCentraliserAlgebra.th_order ho _), inv_inv, ← hNβ, hh]
  have hfix : GeneralLinearGroup.map σ.toRingHom (GeneralLinearGroup.map (algebraMap F L) γ) =
      GeneralLinearGroup.map (algebraMap F L) γ := Units.ext (CyclicCentraliserAlgebra.sm_mF_eq_mF _)
  refine ⟨γ, (GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹, j, rationalToAdelicGL₄ L _ h, Subgroup.mem_sup_left ⟨h, rfl⟩, hγi,
    comm_nrm _ m (CyclicCentraliserAlgebra.th_order ho) _ _ hNδ hfix, hNδ, ?_⟩
  have e : β = (GeneralLinearGroup.map σ.toRingHom h)⁻¹ *
      ((GeneralLinearGroup.map σ.toRingHom h⁻¹)⁻¹ * β * h⁻¹) * h := by
    rw [map_inv]; group
  rw [GeometricComparison.th_rat, cz' _ _ _ _ (GeometricComparison.a_cen c j (rationalToAdelicGL₄ L _ h)), ← map_inv, ← map_mul, ← map_mul, ← e]
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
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
namespace UnitaryWhittaker.M.QuadraticAdelicEmbedding
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem gc_fin (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (hσ : orderOf σ = m + 1) (hn : 0 < n)
    (hsoft : AdelicGroupProperties) (hAP : AdelicToriProperties) (hx : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hTPLu : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep) (hTPS : TwistedCentraliserProperties b.jS b.θS (m + 1) (HasRegularRationalCharpoly _))
    (hTPI : TwistedCentraliserProperties wI (θM σ n) (m + 1) IsRegularSemisimpleArchimedean) (hθj : ∀ x, θM σ n (wI x) = wI x)
    (cU : ℝ) (sF : Measure (FiniteAdelicGLAwayFrom₂ n (T ∪ N))) (sL : Measure (FiniteAdelicGLAwayFrom₂ n b.SL))
    (hOMS : OrbitalIntegralsMatch b.jS b.θS (m + 1) sF sL (HasRegularRationalCharpoly _) cU (one b.SL) (one (T ∪ N))) (c : ℝ) (hc : 0 < c)
    (μF : Measure (GA F (Fin n))) (μL : Measure (GA L (Fin n))) (DF DL : Set _) (m₀ : Measure (QuadraticLocalGLProduct n T))
    (mF : ∀ u : N, Measure (GLv (Fin n) u.1)) (mL : ∀ u : N, Measure (GLv (Fin n) (b.w u))) [m₀.IsHaarMeasure]
    [∀ u, (mF u).IsHaarMeasure] [∀ u, (mL u).IsHaarMeasure] [sF.IsHaarMeasure] [sL.IsHaarMeasure]
    (hμF : μF.map b.eF = (m₀.prod (Measure.pi mF)).prod (sF.prod (mI F n)))
    (hμL : μL.map b.eL = ((Measure.pi fun _ => m₀).prod (Measure.pi mL)).prod (sL.prod (mI L n)))
    (hDF : IsFundamentalDomain (Gam F n ((m + 1) * c)) DF μF) (hDL : IsFundamentalDomain (Gam L n c) DL μL)
    (φ₀ : Fin (m + 1) → QuadraticLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ)
    (a : N → ℂ) (hφ₀ : ∀ k, Continuous (φ₀ k) ∧ HasCompactSupport (φ₀ k))
    (hloc : ∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mF u) (mL u) Sep (a u) (φ u) (f u))
    (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ) (hA : Continuous A ∧ HasCompactSupport A) (hB : Continuous B ∧ HasCompactSupport B)
    (hOMI : OrbitalIntegralsMatch wI (θM σ n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleArchimedean 1 A B)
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
    (fun x y => Subtype.ext ((proper_and_comm_centralizer_fst_fst b hAP hn (hsep p)).2 x x.2 y y.2))
  haveI : ∀ p u, IsTwoSidedHaarMeasure (νB p u) := fun p u => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νB p u) (hνB p u) (fun x y =>
    Subtype.ext (ProperConjugation.elementCentralizer_comm_of_separable hn (B_sep b hAP hn (hsep p) u) x x.2 y y.2))
  haveI : ∀ p, IsTwoSidedHaarMeasure (νS p) := fun p => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νS p) (hνS p)
    (fun x y => Subtype.ext ((proper_and_comm_centralizer_snd_fst b hAP hn (hsep p)).2 x x.2 y y.2))
  haveI : ∀ p, IsTwoSidedHaarMeasure (νI p) := fun p => @IsTwoSidedHaarMeasure.of_comm' _ _ _ _ _ (νI p) (hνI p)
    (fun x y => Subtype.ext ((proper_and_comm_centralizer_snd_snd b hAP hn (hsep p)).2 x x.2 y y.2))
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
  have hF := fun p => clsF b qt qp qm' hAP hn hsF (γ p) (hγ p) c (k p) μF m₀ mF sF hμF (νA p) (νB p) (νS p) (νI p) φ₀ hφ₀ f
    (fun u => (hloc u).2.1) B hB
  have hL := fun p => clsL b qt qp qm' qs hAP hn hσ hsF hsL hx hTPLu hTPS hTPI hθj (γ p) (hγ p) (δ p) (hδc p) (hδn p) c (k p) μL
    m₀ mF mL sF sL hμL (νA p) (νB p) (νS p) (νI p) φ₀ hφ₀ φ f a cU (fun u => ⟨(hloc u).1, (hloc u).2.2⟩) hOMS A B hA hOMI
  have mPsi : Measurable (Psi b m₀ φ₀ f B) := (continuous_compactSupport_triple_prod b.eF.toHomeomorph _ _ _ (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution m φ₀ hφ₀)
    (fun u => ⟨(hloc u).2.1.1.continuous, (hloc u).2.1.2⟩)
    (continuous_hasCompactSupport_prod_mul ⟨(hsF.one_locConstCompact _).1.continuous, (hsF.one_locConstCompact _).2⟩ hB)).1.measurable
  have mPhi : Measurable (Phi b φ₀ φ A) := (continuous_compactSupport_triple_prod b.eL.toHomeomorph _ _ _ (continuous_and_hasCompactSupport_prod φ₀ hφ₀)
    (fun u => ⟨(hloc u).1.1.continuous, (hloc u).1.2⟩)
    (continuous_hasCompactSupport_prod_mul ⟨(hsL.one_locConstCompact _).1.continuous, (hsL.one_locConstCompact _).2⟩ hA)).1.measurable
  obtain ⟨EF, hEF, -, hRHS⟩ := geometric_side_expansion hAP hn hsF ((m + 1) * c) (by positivity) μF DF hDF (Psi b m₀ φ₀ f B) mPsi γ k hγ _
    (fun p => (hF p).1) hdF hcF
  obtain ⟨EL, hEL, hELf, hLHS⟩ := geoL (σ := σ) hAP hn hsF hsL (iota b) (iota_emb b (fun u => (hTPLu u).1) hTPS.1 hTPI.1)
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
end UnitaryWhittaker.M.QuadraticAdelicEmbedding
end
end
