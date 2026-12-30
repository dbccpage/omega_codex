import Gln.Functoriality.Statements.Statements.CompletedLFunctions.DedekindConjectureStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.AdjointLift
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductFamilies
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PolePolynomials
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RootNumbers
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PoleOrders
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RegularFamily₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (IndFin IndInf)
open AutomorphicRepComparison (famC sumParameterFamily IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsTemperedFamily AutomorphicHypotheses AdmissibleModelClauses)
open SymmetricPowerDeduction.Loc (tenP dualP Unr sat parameterDim)

theorem reg : RegularFamilyReduction := fun kit kd xk D P Sm G I1 I2 f k _ _ F K _ _ _ _ _ h s σ hs hf hk => by
  have S := kit.sch
  obtain ⟨D1, D2, D3, o, oU, oT, oS⟩ := D S f
  obtain ⟨-, -, -, ok, okU, okT, okS⟩ := D S k
  have e1 : famC ok = famC (Hecke.one k).cusp := EulerProductFamilies.one_eq S okT
  have u1 : (Hecke.one k).cusp.Unitary := AutomorphicTensorProduct.one_unit
  have x0 : AutomorphicRepComparison.HasDeterminantExponent (Hecke.one k).cusp 0 := by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using u1
  have j1 := ((AutomorphicRepComparison.twJ S kit.df.dim f).2.2 k h).1 (kd.c1 f k h hf hk)
  obtain ⟨i, N, hS, hI, hII⟩ := j1 1 (Hecke.one k).cusp 0 one_pos x0
  have hN : N = Module.finrank F K := by
    obtain ⟨u, u', -⟩ := AutomorphicRepComparison.Tr.exOver h
    have e : parameterDim (i.fin u) = N := by
      obtain ⟨r, m, ρ, y, hN, -, rfl⟩ := hS
      rw [hN]
      exact AutomorphicRepComparison.FormalSumTransport.dim_sumParameterFamily_cusp S kit.df ρ u
    rw [hI u] at e
    have e' := (kit.df.dim.2.2 f k F K h s σ hs).1 (famC (Hecke.one k).cusp).fin 1 u
      fun u' => (kit.df.dim.1 S (WeilDeligneTheory.ptV k u') 1 _).1
    rw [← e, e', one_mul]
  subst hN
  have pT : HasFunctionalEquationWithPoles i {0} := by
    obtain ⟨r, m, ρ, y, hN, hρ, ei⟩ := id hS
    have hu : ∀ j, 0 < m j ∧ (ρ j).Unitary := fun j => by
      obtain ⟨h1, h2, h3⟩ := hρ j
      have e : y j = 0 := h3
      rw [e] at h2
      exact ⟨h1, by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using h2⟩
    obtain ⟨T, pT, -⟩ := Sm f r m ρ 1 (fun _ => 1) (fun _ => o) hu fun _ => ⟨one_pos, oU⟩
    rw [PoleMultisetUniqueness.tensorFamily_singleton_unit oT, ← ei] at pT
    obtain ⟨g, g', a, B, ⟨dg, pg, eg, ng⟩, -⟩ := EulerProductFamilies.one_pre S (P) (k := k)
    have hT : T = {0} := by
      obtain ⟨f₀, -, -, -, a₀, -⟩ := pT
      exact PoleMultisetUniqueness.fin_uniq a₀ ⟨dg, pg, EulerProductFamilies.eulerProduct_of_induced I1 h hI eg, ng⟩
    rwa [hT] at pT
  obtain ⟨r, m, ρ, a, ρ₀, hN, hu, hd, eX, pψ⟩ := PoleMultisetUniqueness.split Sm o oU oT hS pT
  obtain ⟨a1, eo⟩ := PoleMultisetUniqueness.eq_one_and_family_eq_dual_of_dual_rank_one (fun φ => (D1 φ φ).2) (fun n π => (D2 n π).1) hd
  subst a1
  have one : IsOne (famC ρ₀) := fun φ => by
    have e2 := congrArg dualF (oT (dualF φ))
    rw [(D1 (dualF φ) (famC o)).1, (D1 φ φ).2] at e2
    rw [eo]
    exact e2
  have tO : ∀ t, IsTemperedAtEmbedding (famC (Hecke.one k).cusp) t := ((G k (famC (Hecke.one k).cusp) 0).2.2.2.2 1 _ one_pos u1).2 rfl
  have tI : ∀ t, IsTemperedAtEmbedding i t := ((I2.1 f k h).1 _ _ hII).2.2.2 tO
  refine ⟨sumParameterFamily fun j => famC (ρ j), famC ρ₀, i, famC (Hecke.one k).cusp, one, Du.ten_one S, hI, hII, eX, ⟨r, m, ρ, fun _ => 0, by omega,
    fun j => ⟨(hu j).1, by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using (hu j).2, rfl⟩, rfl⟩, fun t p hp => ?_, pψ, ?_⟩
  · refine tI t p ?_
    rw [eX, PoleMultisetUniqueness.atEm_add]
    exact Multiset.mem_add.2 (Or.inl hp)
  · have h4 : IsSatakeFrobeniusEigenvalueFamily σ (famC (Hecke.one k).cusp) fun _ => {1} := by
      rw [← e1]
      exact Eventually.of_forall fun v =>
        ⟨(AutomorphicRepComparison.IsModerateCuspFunction.par_sph S ok _).1.1 (okS _).1, ((AutomorphicRepComparison.IsModerateCuspFunction.par_sph S ok _).2 (okS _).1).trans (okS _).2⟩
    have h2 : IsSatakeFrobeniusEigenvalueFamily s i (TransferCuspidality.zeta F K) := (AutomorphicRepComparison.satakeInductionBaseChange_holds f k F K h s σ hs).1 _ _ _ hI h4
    have h3 : IsSatakeFrobeniusEigenvalueFamily s (famC ρ₀) fun _ => {1} := by
      have h5 : IsSatakeFrobeniusEigenvalueFamily s (famC o) fun _ => {1} := Eventually.of_forall fun v =>
        ⟨(AutomorphicRepComparison.IsModerateCuspFunction.par_sph S o _).1.1 (oS _).1, ((AutomorphicRepComparison.IsModerateCuspFunction.par_sph S o _).2 (oS _).1).trans (oS _).2⟩
      have h6 := PoleMultisetUniqueness.sat_dual S s o (D2 1 o).1 h5
      rw [eo]
      simpa using h6
    rw [eX] at h2
    filter_upwards [h2, h3] with v g2 g3
    obtain ⟨u2, s2⟩ := g2
    obtain ⟨u3, s3⟩ := g3
    refine ⟨fun c hc => u2 c (Multiset.mem_add.2 (Or.inl hc)), ?_⟩
    rw [← s2]
    show _ = (sat ((sumParameterFamily fun j => famC (ρ j)).fin (plE s v) + (famC ρ₀).fin (plE s v))).erase 1
    rw [PoleMultisetUniqueness.sat_add, s3, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
end CompletedLFunctionTheory.RegularFamily₂
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RegularFamily₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm)
open AutomorphicRepComparison (famC sumParameterFamily IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsTemperedFamily AutomorphicHypotheses AdmissibleModelClauses)
open CompletedLFunctionResults
open CompletedLFunctionTheory.EntireFunctionGluing (pol_zero pol_cons pol_ne pol_diff)
open CompletedLFunctionTheory.PolePolynomials
section
variable {k : Fld} [NumberField k]

theorem ent (hD : Decay) (hGl : Glue) (hGX : InfiniteLFactorGammaRealProduct) {W : TotallyRealAndCMFunctoriality.Fam k} {T : Multiset ℝ} (hpre : HasFunctionalEquationWithPoles W T) (hE : HasBoundedInfiniteExponents W (1 / 2))
    (hne : ∃ t, atEm W t ≠ 0) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ Growth E 0 ∧ (∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → E s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      ∃ y, HasProd (fun v => (LF W v s)⁻¹) y ∧ E s * LI W s = pol (edge T) s * y := by
  obtain ⟨f, f', a0, B, ⟨hfd, hfp, hfE, hfn⟩, ⟨hfd', hfp', hfE', hfn'⟩, ha, hB, hc, hfe⟩ := hpre
  simp only [multiset_map_coe_ofReal] at hfE hfE' hfe
  obtain ⟨hG1, -⟩ := hGX k W (1 / 2)
  obtain ⟨hDu, h0, ⟨X, hX, hXr, hXn⟩, -⟩ := hG1 hE
  obtain ⟨hG2, -⟩ := hGX k (dualF W) (1 / 2)
  obtain ⟨-, h0', ⟨X', hX', hXr', -⟩, -⟩ := hG2 hDu
  have hXne : X ≠ 0 := hXn hne
  have hneF : ∀ s : ℂ, 1 ≤ s.re → pol (T.map fun t : ℝ => (t : ℂ) * I) s ≠ 0 := fun s hs =>
    pol_ne _ _ fun z hz e => by
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz
      have := congrArg Complex.re e
      simp at this
      linarith
  have hneF' : ∀ s : ℂ, 1 ≤ s.re → pol (T.map fun t : ℝ => -((t : ℂ) * I)) s ≠ 0 := fun s hs =>
    pol_ne _ _ fun z hz e => by
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz
      have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨r, E, E', hr, dE, dE', gE, gE', hEq, hE', hEE, hEn⟩ := hGl hD X X'
    (fun s => pol (T.map fun t : ℝ => (t : ℂ) * I) s * f s)
    (fun s => pol (T.map fun t : ℝ => -((t : ℂ) * I)) s * f' s) a0 B hXne
    (fun u hu => by have := hXr u hu; norm_num at this ⊢; linarith) (fun u hu => by have := hXr' u hu; norm_num at this ⊢; linarith)
    ((pol_diff _).mul hfd) ((pol_diff _).mul hfd') (CompletedLFunctionTheory.VerticalStripDecay.polyMul (pol_poly _) hfp) ha hB
    (fun s hs => ⟨mul_ne_zero (hneF s hs) (hfn s hs), mul_ne_zero (hneF' s hs) (hfn' s hs)⟩)
    (fun s => by
      have := hfe s
      rw [hX, hX'] at this
      simpa only [mul_assoc] using this)
  have hr0 : r = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun z hz => ?_
    obtain ⟨-, -, e1, e2⟩ := hr z hz
    have l1 := h0 z (by rw [hX]; exact e1)
    have l2 := h0' (1 - z) (by rw [hX']; exact e2)
    simp at l2
    linarith
  subst hr0
  refine ⟨E, dE, gE, hEn, fun s hs => ?_⟩
  obtain ⟨y, hy, ey⟩ := hfE s hs
  refine ⟨y, hy, ?_⟩
  have h := hEq s
  rw [← hX, ey, pol_zero, one_mul] at h
  rw [h, pol_edge]
  ring
end
end CompletedLFunctionTheory.RegularFamily₂
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RegularFamily₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm tenC IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsTemperedFamily AutomorphicHypotheses AdmissibleModelClauses)
open CompletedLFunctionResults
open SymmetricPowerDeduction.Loc (tenP ParameterLFactorInv)
section
variable {k : Fld} [NumberField k]

theorem tensorFamily_addFamily_left (φ ψ χ : TotallyRealAndCMFunctoriality.Fam k) : tenF (addFamily φ ψ) χ = addFamily (tenF φ χ) (tenF ψ χ) :=
  AutomorphicRepComparison.IsModerateCuspFunction.fam_ext (fun v => SymmetricPowerDeduction.Loc.add_tensorParameter _ _ _) (fun v => SymmetricPowerDeduction.Loc.add_tensorParameter _ _ _) fun v => Multiset.add_bind _ _ _

theorem one_tensor_family {o : TotallyRealAndCMFunctoriality.Fam k} (h : IsOne o) (φ : TotallyRealAndCMFunctoriality.Fam k) : tenF o φ = φ := by
  rw [LocalAdjointLifts.isOne_eq h]
  exact AutomorphicRepComparison.IsModerateCuspFunction.fam_ext (fun v => LocalAdjointLifts.one_tensorParameter₂ (LocalCorrespondence.PairEpsilonFactors.laws _) _) (fun v => LocalAdjointLifts.one_tensorParameter₂ WeilDeligneTheory.laws_real _)
    fun v => LocalAdjointLifts.tenC_singleton_zero_left _

theorem zeta_prod {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) {o : TotallyRealAndCMFunctoriality.Fam k} (h : IsOne o) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun u => (LF o u s)⁻¹) (dedekindZeta K s) := by
  rw [LocalAdjointLifts.isOne_eq h]
  refine ((plE σ).hasProd_iff (f := fun u => (LF (LocalAdjointLifts.oneF k) u s)⁻¹)).1 ?_
  have e : (fun u => (LF (LocalAdjointLifts.oneF k) u s)⁻¹) ∘ plE σ = fun v : RamanujanSelberg.Pl K => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ :=
    funext fun v => by
      simp only [Function.comp, LocalConductor.finiteLFactor_oneFamily, AutomorphicRepComparison.FormalSumUnramified.residueCard_modelPlace_eq]
      rfl
  rw [e]
  exact ArtinSatoTate.eulerZ K s hs

theorem exists_hasProd_eulerProduct_ne_zero_unitarySum (Sm : IsobaricSumPairProperties) (o : Cusp k (Fin 1)) (oU : o.Unitary) (oT : ∀ φ, tenF φ (famC o) = φ) {r : ℕ} {m : Fin r → ℕ}
    {ρ : ∀ i, Cusp k (Fin (m i))} (hu : ∀ i, 0 < m i ∧ (ρ i).Unitary) {s : ℂ} (hs : 1 < s.re) :
    ∃ y, HasProd (fun v => (LF (sumParameterFamily fun i => famC (ρ i)) v s)⁻¹) y ∧ y ≠ 0 := by
  obtain ⟨T, pT, -⟩ := Sm k r m ρ 1 (fun _ => 1) (fun _ => o) hu fun _ => ⟨one_pos, oU⟩
  rw [PoleMultisetUniqueness.tensorFamily_singleton_unit oT] at pT
  obtain ⟨f, -, -, -, ⟨-, -, e, n⟩, -⟩ := pT
  obtain ⟨y, hy, ey⟩ := e s hs
  refine ⟨y, hy, fun h => n s hs.le ?_⟩
  rw [ey, h, mul_zero]

theorem zero_prod {W : TotallyRealAndCMFunctoriality.Fam k} (h1 : ∀ v, W.fin v = 0) (h2 : ∀ v, W.re v = 0) (h3 : ∀ v, W.co v = 0) :
    (∀ v s, LF W v s = 1) ∧ ∀ s, LI W s = 1 := by
  refine ⟨fun v s => by simp [LF, h1, ParameterLFactorInv], fun s => ?_⟩
  refine Finset.prod_eq_one fun w _ => ?_
  unfold InfinitePlaceLFactor
  split_ifs with h
  · rw [LR, h2]
    exact (congrArg Multiset.prod (Multiset.map_zero _)).trans Multiset.prod_zero
  · simp [LC, h3]

theorem ent_zero {W : TotallyRealAndCMFunctoriality.Fam k} {T : Multiset ℝ} (hp : HasFunctionalEquationWithPoles W T) (h1 : ∀ v, W.fin v = 0) (h2 : ∀ v, W.re v = 0)
    (h3 : ∀ v, W.co v = 0) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ Growth E 0 ∧ (∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → E s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      ∃ y, HasProd (fun v => (LF W v s)⁻¹) y ∧ E s * LI W s = pol (edge T) s * y := by
  obtain ⟨e1, e2⟩ := zero_prod h1 h2 h3
  have hT : T = 0 := by
    obtain ⟨f, -, -, -, a, -⟩ := hp
    refine PoleMultisetUniqueness.fin_uniq a ⟨EntireFunctionGluing.pol_diff 0, PolePolynomials.pol_poly 0, fun s hs => ⟨1, ?_, by simp [pol]⟩, fun s hs => by simp [pol]⟩
    simp only [e1, inv_one]
    exact hasProd_one
  subst hT
  refine ⟨fun _ => 1, differentiable_const _, fun x y => ⟨1, fun s _ _ => by simp⟩, fun _ _ => one_ne_zero, fun s hs => ⟨1, ?_, ?_⟩⟩
  · simp only [e1, inv_one]
    exact hasProd_one
  · simp [e2, pol, edge]
end
section
variable {f k : Fld} [NumberField f] [NumberField k]

theorem dedekind_of_induced_one {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] (I1 : InducedFiniteFactors) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    {r o i : TotallyRealAndCMFunctoriality.Fam f} {o' : TotallyRealAndCMFunctoriality.Fam k} (ho : IsOne o) (ho' : IsOne o') (hI : IndFin h o' i) (ei : i = addFamily r o) (pr : HasFunctionalEquationWithPoles r 0) :
    Dedekind F K := by
  obtain ⟨f₀, -, -, -, ⟨df, -, ef, -⟩, -⟩ := pr
  refine ⟨f₀, df, fun z hz => ?_⟩
  have a := EulerProductFamilies.prod_up h _ (zeta_prod σ ho' hz)
  obtain ⟨y, hy, ey⟩ := ef z hz
  have d := hy.mul (zeta_prod s ho hz)
  have e : (fun v => ∏ w ∈ (finite_placeLiesOver h v).toFinset, (LF o' w z)⁻¹) = fun v => (LF r v z)⁻¹ * (LF o v z)⁻¹ := funext fun v => by
    rw [← mul_inv, ← EulerProductFamilies.finiteLFactor_addFamily, ← ei, LF, hI v, (I1 f k h o' v).1 z, Finset.prod_inv_distrib]
  rw [e] at a
  rw [a.unique d, ey]
  simp [pol]
end
end CompletedLFunctionTheory.RegularFamily₂
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RegularFamily₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm tenC IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsTemperedFamily AutomorphicHypotheses AdmissibleModelClauses)
open AutomorphicRepresentation (Fam Rep)
open CompletedLFunctionResults
open SymmetricPowerDeduction.Loc (tenP ParameterLFactorInv)

theorem exp_zero_uni {k : Fld} [NumberField k] {n : ℕ} {π : Cusp k (Fin n)} (U : π.Unitary) : AutomorphicRepComparison.HasDeterminantExponent π 0 := by
  simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using U

theorem uni_of {k : Fld} [NumberField k] {r : ℕ} {m : Fin r → ℕ} {ρ : ∀ i, Cusp k (Fin (m i))} {y : Fin r → ℝ}
    (hρ : ∀ i, 0 < m i ∧ AutomorphicRepComparison.HasDeterminantExponent (ρ i) (y i) ∧ y i ∈ ({0} : Set ℝ)) (i : Fin r) : 0 < m i ∧ (ρ i).Unitary := by
  obtain ⟨h1, h2, h3⟩ := hρ i
  have e : y i = 0 := h3
  rw [e] at h2
  exact ⟨h1, by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using h2⟩

theorem quo {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) (xk : TransferCuspidality.CuspidalityInputs) (R : RegularFamilyDecomposition) (De : Decay) (Gl : Glue) (G : InfiniteLFactorGammaRealProduct) (D : DuD) (Sm : IsobaricSumPairProperties)
    (dF : DFc) (dI : DIc) (CD : CDc) (Cv : InducedFamilyParameterComparison) (I1 : InducedFiniteFactors) (I2 : InducedParameterCompatibility) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (hs : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (hf : SolubleTowers.Adm f) (hk : SolubleTowers.Adm k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) : Quotient F rec K := by
  intro n π a' φ ψ A B hu hR hRes
  have S := kit.sch
  obtain ⟨π₁, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL f F s n).1 π hu.1
  have U := L.uni.1 hu.2.1
  have hn : 0 < n := hu.1.1
  have hp : AutomorphicRepComparison.FamPar s φ (famC π₁) := (L.rc φ).1 hR
  obtain ⟨ψ₀, hψ, RF, RI⟩ := (Cv f k F K h s σ hs).2 n φ _ ψ hp hRes
  obtain ⟨ψ₁, N₁, hS₁, R1, -⟩ := ((AutomorphicRepComparison.twJ S kit.df.dim f).2.2 k h).2 (kd.c6 f k h hf hk) n π₁ 0 hn (exp_zero_uni U)
  have e1 : ∀ w, ψ₀.fin w = ψ₁.fin w := fun w => by
    have o := (InducedFamilyEpsilon.liesOver_iff_under_eq h _ w).2 rfl
    rw [RF _ w o, R1 _ w o]
  obtain ⟨-, -, -, of, ofU, ofT, -⟩ := D S f
  obtain ⟨-, -, -, ok, okU, okT, -⟩ := D S k
  obtain ⟨rF, o, i, o', ho, ho', hI, hII, ei, hSr, tr, -, sat⟩ := R f k F K h s σ hs hf hk
  obtain ⟨rr, m, ρ, y, hN, hρ, rfl⟩ := id hSr
  have Ur := uni_of hρ
  obtain ⟨T, hQ, hT⟩ := InducedEpsilonFactor₂.count_of kit xk Sm CD hL s Ur sat L hu
  set W := tenF (sumParameterFamily fun i => famC (ρ i)) (famC π₁) with hWdef
  have xφ := ((G f (famC π₁) (1 / 2)).2.2.2.2 n π₁ hn U).1
  have xr : HasBoundedInfiniteExponents (sumParameterFamily fun i => famC (ρ i)) (1 / 2) := fun t p hp' => by
    rw [tr t p hp']
    norm_num
  have xW : HasBoundedInfiniteExponents W (1 / 2) := ((((G f _ (1 / 2)).1 xr).2.2.2 (famC π₁)).2 xφ fun t => Or.inl (tr t))
  have hE : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ Growth E 0 ∧ (∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → E s ≠ 0) ∧ ∀ z : ℂ, 1 < z.re →
      ∃ y, HasProd (fun v => (LF W v z)⁻¹) y ∧ E z * LI W z = pol (edge T) z * y := by
    obtain _ | r' := rr
    · refine ent_zero hQ (fun v => ?_) (fun v => ?_) fun v => ?_
      · show tenP ((sumParameterFamily fun i => famC (ρ i)).fin v) ((famC π₁).fin v) = 0
        rw [show (sumParameterFamily fun i => famC (ρ i)).fin v = 0 by simp [sumParameterFamily]]
        exact SymmetricPowerDeduction.Loc.zero_tensorParameter _
      · show tenP (l := WeilDeligneTheory.locR) ((sumParameterFamily fun i => famC (ρ i)).re v) ((famC π₁).re v) = 0
        rw [show (sumParameterFamily fun i => famC (ρ i)).re v = 0 by simp [sumParameterFamily]]
        exact SymmetricPowerDeduction.Loc.zero_tensorParameter _
      · show tenC ((sumParameterFamily fun i => famC (ρ i)).co v) ((famC π₁).co v) = 0
        rw [show (sumParameterFamily fun i => famC (ρ i)).co v = 0 by simp [sumParameterFamily]]
        rfl
    · refine ent De Gl G hQ xW ?_
      obtain ⟨ψr, hψr⟩ := ((AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL f F s).1 _ _ _ hSr).1
      have t0 : f →+* ℂ := (Classical.choice (inferInstance : Nonempty (f →+* ℂ)))
      refine ⟨t0, ?_⟩
      have c1 := CompletedLFunctionTheory.Cv.card_of s hψr t0
      have c2 := CompletedLFunctionTheory.Cv.card_of s hp t0
      have p1 : 0 < (atEm (sumParameterFamily fun i => famC (ρ i)) t0).card := by
        rw [c1, hN]
        exact Finset.sum_pos (fun i _ => (Ur i).1) ⟨0, Finset.mem_univ _⟩
      have p2 : 0 < (atEm (famC π₁) t0).card := by rwa [c2]
      obtain ⟨x₁, h₁⟩ := Multiset.card_pos_iff_exists_mem.1 p1
      obtain ⟨x₂, h₂⟩ := Multiset.card_pos_iff_exists_mem.1 p2
      intro e
      rw [hWdef, CompletedLFunctionTheory.RealGammaFactors.atEm_tenF] at e
      have q : x₁ + x₂ ∈ tenC (atEm (sumParameterFamily fun i => famC (ρ i)) t0) (atEm (famC π₁) t0) :=
        Multiset.mem_bind.2 ⟨x₁, h₁, Multiset.mem_map.2 ⟨x₂, h₂, rfl⟩⟩
      rw [e] at q
      exact Multiset.notMem_zero _ q
  obtain ⟨E, dE, gE, nE, hE⟩ := hE
  have tO : tenF i (famC π₁) = addFamily W (famC π₁) := by
    rw [ei, tensorFamily_addFamily_left, one_tensor_family ho]
  have tO' : tenF o' ψ₀ = ψ₀ := one_tensor_family ho' ψ₀
  have hF : ∀ v z, ∏ w ∈ (finite_placeLiesOver h v).toFinset, LF ψ₀ w z = LF W v z * LF (famC π₁) v z := fun v z => by
    rw [← EulerProductFamilies.finiteLFactor_addFamily, ← tO, LF]
    show _ = ParameterLFactorInv (tenP (i.fin v) ((famC π₁).fin v)) z
    rw [hI v, (I1 f k h o' v).2.2 _ _ RF, tO', (I1 f k h ψ₀ v).1 z]
  have hLI : ∀ z, LI ψ₀ z = LI W z * LI (famC π₁) z := fun z => by
    have e := InducedFamilyEpsilon.infiniteLFactor_eq_of_induced I2 h (((I2.1 f k h).1 o' i hII).2.1 _ _ RI) z
    rw [tO, tO', EulerProductFamilies.infiniteLFactor_addFamily] at e
    exact e.symm
  refine ⟨T, E, dE, gE, nE, fun z hz => ?_, hT⟩
  obtain ⟨yW, hyW, eE⟩ := hE z hz
  obtain ⟨x₀, hx, nx⟩ : ∃ x, HasProd (fun v => (LF (famC π₁) v z)⁻¹) x ∧ x ≠ 0 := by
    have := exists_hasProd_eulerProduct_ne_zero_unitarySum Sm of ofU ofT (r := 1) (m := fun _ => n) (ρ := fun _ => π₁) (fun _ => ⟨hn, U⟩) hz
    have e : (sumParameterFamily fun _ : Fin 1 => famC π₁) = famC π₁ := by
      simp only [sumParameterFamily, Finset.univ_unique, Finset.sum_singleton]
    rwa [e] at this
  obtain ⟨y₁, hy₁⟩ : ∃ y, HasProd (fun w => (LF ψ₀ w z)⁻¹) y := by
    obtain ⟨r₁, m₁, ρ₁, y', hN₁, hρ₁, rfl⟩ := hS₁
    obtain ⟨y₂, h₂, -⟩ := exists_hasProd_eulerProduct_ne_zero_unitarySum Sm ok okU okT (uni_of hρ₁) hz
    refine ⟨y₂, h₂.congr_fun fun w => ?_⟩
    rw [LF, LF, e1]
  have c := EulerProductFamilies.prod_up h _ hy₁
  have e2 : (fun v => ∏ w ∈ (finite_placeLiesOver h v).toFinset, (LF ψ₀ w z)⁻¹) =
      fun v => (LF W v z)⁻¹ * (LF (famC π₁) v z)⁻¹ := funext fun v => by
    rw [← mul_inv, ← hF, Finset.prod_inv_distrib]
  rw [e2] at c
  have ey := c.unique (hyW.mul hx)
  have nφ : LI (famC π₁) z ≠ 0 := fun e => by
    have := ((G f _ (1 / 2)).1 xφ).2.1 z e
    linarith
  have nW : LI W z ≠ 0 := fun e => by
    have := ((G f _ (1 / 2)).1 xW).2.1 z e
    linarith
  refine ⟨x₀ * (LI (famC π₁) z)⁻¹, y₁ * (LI ψ₀ z)⁻¹,
    PolePolynomials.lam_of (σ := s) (fun v => (dF a ε rec hL f F s A n φ _ hp v z).1) ((dI f F s n φ _ hp).2.2.2 A z).2.1 hx,
    PolePolynomials.lam_of (σ := σ) (fun v => (dF a ε rec hL k K σ B n ψ _ hψ v z).1) ((dI k K σ n ψ _ hψ).2.2.2 B z).2.1 hy₁,
    mul_ne_zero nx (inv_ne_zero nφ), ?_⟩
  have eE' : pol (edge T) z * yW * (LI W z)⁻¹ = E z := by
    rw [← eE, mul_assoc, mul_inv_cancel₀ nW, mul_one]
  rw [ey, hLI, mul_inv, ← eE']
  ring
end CompletedLFunctionTheory.RegularFamily₂
namespace CompletedLFunctionTheory
theorem regularFamilyReduction_holds : RegularFamilyReduction := RegularFamily₂.reg
theorem dedekindQuotientReduction_holds : DedekindQuotientReduction := fun kit kd xk R De Gl G D Sm dF dI dD wk CD Cv I1 I2 F K _ _ _ _ _ hF hK => by
  obtain ⟨f, k, _, _, h, s, σ, hs⟩ := AutomorphicRepComparison.models.2.1 F K
  have hf : SolubleTowers.Adm f := AutomorphicRepComparison.models.2.2.1 f F s hF
  have hk : SolubleTowers.Adm k := AutomorphicRepComparison.models.2.2.1 k K σ hK
  obtain ⟨r, o, i, o', ho, ho', hI, hII, ei, -, -, pr, -⟩ := R f k F K h s σ hs hf hk
  exact ⟨RegularFamily₂.dedekind_of_induced_one I1 h s σ ho ho' hI ei pr, fun a ε rec hL =>
    RegularFamily₂.quo kit kd xk R De Gl G D Sm dF dI CD Cv I1 I2 h s σ hs hf hk hL⟩
end CompletedLFunctionTheory
end
end
