import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.AdelicEmbedding
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.M
open UnitaryWhittaker.R.CMAdelicEmbedding (centralizerProductEquiv proper_prodMap continuous_hasCompactSupport_prod_mul oi2 twistedOrbitalIntegral_four_factors sep_scal central_zpow_archimedean_commute a_inf centralizer_mul_central₂ subgroup_pred_of_eq twisted_fixed_of_four_components ex_place scal_val hasse')
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison UnitaryWhittaker.M.QuadraticAdelicEmbedding
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem gc : LF → QuadraticUnitFundamentalLemma → QuadraticDescentAtOne → QuadraticGeometricComparison := by
  intro hLF hUNIT hyp127 F L _ _ _ _ _ _ _ σ m n wI hm hd hσ hn hW
  have hsoft := soft
  have hσ1 : σ ≠ 1 := fun e => by rw [e, orderOf_one] at hσ; omega
  have hre := QuadraticAdelicEmbedding.reP_of_isArchimedeanInclusion hσ1 hW
  have hAP := AP_holds
  have hp : (m + 1).Prime := by rw [hm]; exact Nat.prime_two
  have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  refine ⟨((1 / (m + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (by positivity), ?_⟩
  intro T N b hU c μF μL DF DL m₀ mF mL sF sL hc hm₀ hmF hmL hsF' hsL' hμF hμL hDF hDL v φ₀ φ f a A B hφ₀ hell hloc hA hB hOMI
  have hsF := hsoft F n; have hsL := hsoft L n
  obtain ⟨-, -, hOMS⟩ := (hUNIT F L σ m n wI hm hd hσ hn hW T N b hU).2 sF sL hsF' hsL'
  have hTPS := (hUNIT F L σ m n wI hm hd hσ hn hW T N b hU).1
  have hTPI := (hyp127 F L σ m n wI hm hd hσ hn hW).1
  have hTPLu : ∀ u : N, TwistedCentraliserProperties ((b.le u).j n) ((b.le u).θ n) (m + 1) Sep := fun u =>
    localTwistedProperness_holds F L u.1 (b.w u) (m + 1) (b.le u) n (mF u) (mL u) hn (Nat.succ_pos m) (hmF u) (hmL u)
  obtain ⟨h1, h2, h3, -, -, h6⟩ := hLF F L σ m n wI hm hd hσ hn hW
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  haveI := hsF.lgA; haveI := hsL.lgA; haveI := hm₀; haveI := unimodular_haar_localProduct m₀
  haveI := fun v : Pl F => hsF.hasCompactOpenSubgroupBasis_local v; haveI := fun v : Pl L => hsL.hasCompactOpenSubgroupBasis_local v
  haveI := hsF.lgS (T ∪ N); haveI := hsL.lgS b.SL
  have hAc : Continuous A ∧ HasCompactSupport A := ⟨(hsL.smoothInverse A hA).1, hA.1⟩
  have hBc : Continuous B ∧ HasCompactSupport B := ⟨(hsF.smoothInverse B hB).1, hB.1⟩
  have eΦ : (fun y => (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * (one b.SL (b.eL y).2.1 * A y.1)) =
      QuadraticAdelicEmbedding.Phi b φ₀ φ A := funext fun y => by simp only [QuadraticAdelicEmbedding.Phi, b.L_inf]
  have eΨ : (fun y => cvF m₀ m φ₀ (b.eF y).1.1 * (∏ u, f u ((b.eF y).1.2 u)) * (one (T ∪ N) (b.eF y).2.1 * B y.1)) =
      QuadraticAdelicEmbedding.Psi b m₀ φ₀ f B := funext fun y => by simp only [QuadraticAdelicEmbedding.Psi, b.F_inf]
  rw [eΦ, eΨ]
  have cPsi := continuous_compactSupport_triple_prod b.eF.toHomeomorph _ _ _ (BruhatQuotientIntegral.continuous_hasCompactSupport_iterConvolution (μ := m₀) m φ₀ hφ₀)
    (fun u => ⟨(hloc u).2.1.1.continuous, (hloc u).2.1.2⟩)
    (continuous_hasCompactSupport_prod_mul ⟨(hsF.one_locConstCompact (T ∪ N)).1.continuous, (hsF.one_locConstCompact _).2⟩ hBc)
  have cPhi := continuous_compactSupport_triple_prod b.eL.toHomeomorph _ _ _ (continuous_and_hasCompactSupport_prod φ₀ hφ₀)
    (fun u => ⟨(hloc u).1.1.continuous, (hloc u).1.2⟩)
    (continuous_hasCompactSupport_prod_mul ⟨(hsL.one_locConstCompact b.SL).1.continuous, (hsL.one_locConstCompact _).2⟩ hAc)
  have hQF : IsCompact (tsupport (QuadraticAdelicEmbedding.Psi b m₀ φ₀ f B)) := cPsi.2
  have hQL : IsCompact (nrm (th σ n) (m + 1) '' tsupport (QuadraticAdelicEmbedding.Phi b φ₀ φ A)) :=
    cPhi.2.isCompact.image (nrm_cont _ th_cont _)
  have SF := (hAP F n hn).2.2.1 ((m + 1) * c) (by positivity) _ hQF
  have SL := (hAP L n hn).2.2.1 c hc _ hQL
  set I : Set (F[X] × ℤ) := {p | (∃ γ : GL (Fin n) F, γ.val.charpoly = p.1 ∧ Irreducible p.1 ∧
    ∃ δ : GL (Fin n) L, Commute δ (GeneralLinearGroup.map (algebraMap F L) γ) ∧
      nrm (GeneralLinearGroup.map σ.toRingHom) (m + 1) δ = GeneralLinearGroup.map (algebraMap F L) γ) ∧
    (p ∈ {p : F[X] × ℤ | ∃ γ : GL (Fin n) F, γ.val.charpoly = p.1 ∧ ∃ x : GA F (Fin n),
      x⁻¹ * (rationalToAdelicGL₄ F _ γ * scA (aI ((m + 1) * c)) ^ p.2) * x ∈ tsupport (QuadraticAdelicEmbedding.Psi b m₀ φ₀ f B)} ∨
      (p.1.map (algebraMap F L), ((m + 1 : ℕ) : ℤ) * p.2) ∈ {p : L[X] × ℤ | ∃ γ : GL (Fin n) L, γ.val.charpoly = p.1 ∧
        ∃ x : GA L (Fin n), x⁻¹ * (rationalToAdelicGL₄ L _ γ * scA (aI c) ^ p.2) * x ∈
          nrm (th σ n) (m + 1) '' tsupport (QuadraticAdelicEmbedding.Phi b φ₀ φ A)})} with hI
  have hIfin : I.Finite := by
    refine (SF.union (SL.preimage (f := fun p : F[X] × ℤ => (p.1.map (algebraMap F L), ((m + 1 : ℕ) : ℤ) * p.2))
      fun p _ q _ h => ?_)).subset fun p hp => ?_
    · exact Prod.ext (Polynomial.map_injective _ (algebraMap F L).injective (congrArg Prod.fst h))
        (mul_left_cancel₀ (by positivity) (congrArg Prod.snd h))
    · exact hp.2
  haveI := hIfin.fintype
  choose γ hγc hγi δ hδc hδn using fun p : I => p.2.1
  have hγi' : ∀ p, Irreducible (γ p).val.charpoly := fun p => by rw [hγc p]; exact hγi p
  haveI := hsF'; haveI := hsL'; haveI := hmF; haveI := hmL
  have key := QuadraticAdelicEmbedding.gc_fin b hp hd hσ hn hsoft hAP h1 hTPLu hTPS hTPI (QuadraticAdelicEmbedding.thetaM_apply_of_isArchimedeanInclusion hW) _ sF sL hOMS c hc μF μL DF DL m₀ mF mL hμF hμL hDF hDL
    φ₀ φ f a hφ₀ hloc A B hAc hBc hOMI γ δ (fun p => p.1.2) hγi' hδc hδn ?_ ?_ ?_ ?_
  · rw [key]; push_cast; ring
  · intro p p' g hg h
    obtain ⟨e1, e2⟩ := (QuadraticAdelicEmbedding.gcDist hσ hn hsoft c hc).1 (γ p) (γ p') _ _ g hg h
    exact Subtype.ext (Prod.ext (by rw [← hγc p, ← hγc p', e1]) e2)
  · intro γ'' hγ'' x hne
    obtain ⟨γ', k', rfl, hirr, δ', hc', hn'⟩ := QuadraticAdelicEmbedding.gcCompF hm hd hσ hn hsoft hAP hre h1 h2 h3 h6 b c hc m₀ v φ₀ f B hell
      (fun u γ hs hne => ((hloc u).2.2 γ hs).2 hne) (fun γ hr hne => (hOMS γ hr).2 hne)
      (fun γ hr hne => (hOMI γ hr).2 hne) _ hγ'' x hne
    let p : I := ⟨(γ'.val.charpoly, k'), ⟨γ', rfl, hirr, δ', hc', hn'⟩, Or.inl ⟨γ', rfl, x, subset_tsupport _ hne⟩⟩
    obtain ⟨h, hh⟩ := isConj_iff.1 (((hAP F n hn).2.2.2 1 one_pos (γ p) (hγi' p)).2.2.1 γ' (hγc p).symm)
    refine ⟨p, rationalToAdelicGL₄ F _ h⁻¹, Subgroup.mem_sup_left ⟨_, rfl⟩, ?_⟩
    have e := (a_cen ((m + 1) * c) k' (rationalToAdelicGL₄ F _ h)⁻¹).eq
    rw [← hh]; change _ = (rationalToAdelicGL₄ F _ h⁻¹)⁻¹ * (rationalToAdelicGL₄ F _ (γ p) * scA (aI ((m + 1) * c)) ^ k') * rationalToAdelicGL₄ F _ h⁻¹
    simp only [map_mul, map_inv, inv_inv, mul_assoc, e]
  · intro p p' g hg h
    obtain ⟨e1, e2⟩ := (QuadraticAdelicEmbedding.gcDist hσ hn hsoft c hc).2 (γ p) (γ p') (δ p) (δ p') _ _ (hδn p) (hδn p') g hg h
    exact Subtype.ext (Prod.ext (by rw [← hγc p, ← hγc p', e1]) e2)
  · intro δ' hδ' x hne
    obtain ⟨γ0, δ0, j, g, hg, hirr, hc0, hn0, rfl⟩ := QuadraticAdelicEmbedding.gcCompL hp hd hσ hn hsoft b c hc v φ₀ φ A hell _ hδ' x hne
    have e1 : nrm (th σ n) (m + 1) (rationalToAdelicGL₄ L _ δ0 * scA (aI c) ^ j) =
        rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap F L) γ0) * scA (aI c) ^ (((m + 1 : ℕ) : ℤ) * j) := by
      rw [QuadraticAdelicEmbedding.nrm_δL b hσ hsF.ext γ0 δ0 hn0 c j, map_mul, QuadraticAdelicEmbedding.iota_rat, map_zpow, QuadraticAdelicEmbedding.iota_a b hsF.ext,
        show ((m : ℝ) + 1) * c = ((m + 1 : ℕ) : ℝ) * c by push_cast; ring, scalarIdele_natCast_mul, ← zpow_natCast,
        ← _root_.zpow_mul]
    let p : I := ⟨(γ0.val.charpoly, j), ⟨γ0, rfl, hirr, δ0, hc0, hn0⟩, Or.inr ⟨GeneralLinearGroup.map (algebraMap F L) γ0,
      charpoly_generalLinearGroup_map _ _, g * x, _, subset_tsupport _ hne, by
        rw [nrm_conj' _ _ _ _ (th_iter hσ x), nrm_conj' _ _ _ _ (th_iter hσ g), e1]; group⟩⟩
    obtain ⟨g', hg', heq⟩ := QuadraticAdelicEmbedding.gcConjL hp hd hσ hn hsoft hAP (γ p) γ0 (δ p) δ0 (hγi' p) (hγc p) (hδc p) hc0
      (hδn p) hn0 c hc j
    refine ⟨p, g' * g, mul_mem hg' hg, ?_⟩
    rw [heq, map_mul]; group; rfl
end UnitaryWhittaker.M
