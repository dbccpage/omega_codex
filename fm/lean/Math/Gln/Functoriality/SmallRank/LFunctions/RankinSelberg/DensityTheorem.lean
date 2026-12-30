import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.RootExchange
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ArchimedeanSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.PureVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.SphericalEmbedding
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalSelfDuality
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.LocalMellinTransforms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.CuspidalAndEisenstein
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Multiplicativity
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ChevalleyCongruenceDensity
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RootExchange₂
open AutomorphicRepresentationsGL
theorem scInt : ScInt := fun K _ _ m n j l _ p η φ hp hη hs hφ => by
  simp only [mul_comm _ (η _)]
  refine A1.Fam.sc (Φ := fun x g => η x * φ (g * p x)) ⟨?_, fun y => A1.isBoundedCuspidal_rightTranslate hφ.toCu _ _,
    fun y => A1.smoothFunction_const_mul (A1.smoothFunction_rightTranslate hφ.sm (p y)) _, ?_, fun k => ?_⟩
  · have := hφ.cont
    unfold Function.uncurry; fun_prop
  · obtain ⟨U, hU, h⟩ := hφ.lev
    refine ⟨⨅ x ∈ tsupport η, U.comap (MulAut.conj (p x).2⁻¹).toMonoidHom, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_,
      fun y u hu g => ?_⟩
    · refine (IsCompact.eventually_forall_of_forall_eventually hs
        (P := fun u x => (p x).2⁻¹ * u * (p x).2 ∈ U) (x₀ := 1) fun x _ => ?_).mono fun u hu =>
          Subgroup.mem_iInf.2 fun x => Subgroup.mem_iInf.2 fun e => by simpa using hu x e
      exact (by fun_prop : Continuous fun z : GF K m × _ => (p z.2).2⁻¹ * z.1 * (p z.2).2).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simp))
    · by_cases e : y ∈ tsupport η
      · have : (p y).2⁻¹ * u * (p y).2 ∈ U := by simpa using Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu y) e
        show _ * φ _ = _ * φ _
        rw [← h _ this (g * p y)]
        congr 2
        exact Prod.ext (by simp) (by simp [mul_assoc])
      · simp [image_eq_zero_of_notMem_tsupport e]
  · obtain ⟨B, hB⟩ := hφ.bd k
    have c := (A1.isEmbedding_rI (K := K) (n := m)).continuous
    obtain ⟨D, hD⟩ := IsCompact.exists_bound_of_continuousOn hs
      (f := fun x => ‖rI (p x).1⁻¹‖ * ‖rI (p x).1‖) (Continuous.continuousOn (by fun_prop))
    refine ⟨fun x => ‖η x‖ * (B * max 1 D ^ k), (hη.integrable_of_hasCompactSupport hs).norm.mul_const _, fun y => ?_⟩
    by_cases e : y ∈ tsupport η
    · exact A1.sem_const_mul (A1.smoothFunction_rightTranslate hφ.sm (p y)) (A1.sem_rt_mul_pow hφ.sm hB (p y) (le_max_left _ _)
        ((le_abs_self _).trans ((hD y e).trans (le_max_right _ _)))) _
    · have := A1.sem_const_mul (A1.smoothFunction_rightTranslate hφ.sm (p y)) (A1.sem_rt_mul_pow hφ.sm hB (p y) (le_max_left _ _) (le_max_right _ _)) (η y)
      simpa only [image_eq_zero_of_notMem_tsupport e, norm_zero, zero_mul] using this
theorem exch : RootExchange₃ := rootExchange_of_hypotheses L2.inv scInt
end RankinSelbergTheory.RootExchange₂
end
end
section
namespace RankinSelbergTheory.Core0
theorem cuspidalUnfolding_holds : CuspidalUnfolding := C2.unf_of_decay A2.decay
theorem globalIntegralEntire₂ : GlobalIntegralEntire := C2.ient' A2.decay
theorem dirLt (s : WhittakerModels.ScOf) : DirLt := LocalIntegrandEulerProduct.dirLt kirillov_holds (WhittakerModels.facEx s) globalIntegralEntire₂ cuspidalUnfolding_holds Eu.euler
theorem genDual (s : WhittakerModels.ScOf) (d : KirillovDualProductForm) : GenDual := LocalIntegrandEulerProduct.genDual d (WhittakerModels.facEx s) globalIntegralEntire₂ RootExchange₂.exch Eu.euler
theorem dualLt (s : WhittakerModels.ScOf) (d : KirillovDualProductForm) : DualLt := LocalIntegrandEulerProduct.dualLt (genDual s d) (WhittakerModels.facEx s) cuspidalUnfolding_holds
theorem dirEq (s : WhittakerModels.ScOf) (e : KirillovKernelEqualRank) : DirEq := EqualRankIntegral.dirEq e (WhittakerModels.facEx s) A2.decay C2.chain Eu.euler
theorem dualEq (s : WhittakerModels.ScOf) (e : KirillovKernelEqualRank) : DualEq := EqualRankIntegral.dualEq e (WhittakerModels.facEx s) A2.decay C2.chain Eu.euler
theorem conjugateRankinSelbergEntire_of_kirillovKernel (s : WhittakerModels.ScOf) (e : KirillovKernelEqualRank) : ConjugateRankinSelbergEntire := C4.entire_bounded_of_crudeSatakeBound (dirLt s) (dirEq s e) (WhittakerModels.facEx s) HeckeEigenvalueBound.crude_holds₂
theorem fe (s : WhittakerModels.ScOf) (d : KirillovDualProductForm) (e : KirillovKernelEqualRank) : GlobalFunctionalEquation₂ := C4.fe (dualLt s d) (dualEq s e) (conjugateRankinSelbergEntire_of_kirillovKernel s e) (WhittakerModels.facEx s) HeckeEigenvalueBound.crude_holds₂
theorem js (s : WhittakerModels.ScOf) (e : KirillovKernelEqualRank) : JacquetShalikaBound₂ := HeckeEigenvalueBound.js (conjugateRankinSelbergEntire_of_kirillovKernel s e) (WhittakerModels.facEx s)
end RankinSelbergTheory.Core0
end
section
open NumberField Matrix MeasureTheory ComplexConjugate Complex Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0)
theorem part (hE : ConjugateRankinSelbergEntire) (hF : FacEx) (hNV : NonvanishingOnLineOne) : Part := by
  intro K _ _ n m π π' S α β hn hm u u' hα hβ
  have jsα := jacquetShalika_summable_of_unitary hE hF hn u hα
  have jsβ := jacquetShalika_summable_of_unitary hE hF hm u' hβ
  obtain ⟨hsum, hdiff⟩ := logSeries_differentiableOn_one_lt_re jsα jsβ
  set G : ℂ → ℂ := fun s => cexp (∑' x, lt (qS S) (rs S α) (rs S β) s x)
  have isLS : IsPartialRankinSelbergL S α β G := fun s hs =>
    prod_eul (fun v => zero_lt_two.trans_le (qS2 S v)) (rs S α) (rs S β) (hsum s hs) (norm_satake_mul_cpow_lt_one hE hF hn hm u u' hα hβ hs)
  obtain ⟨P, Pd, ε, J⟩ := exists_local_factor_data hF hn hm u u'
  obtain ⟨h0, hP⟩ := localFactor_eq_eulerPolynomial_of_unramified hF hn hm u u' hα hβ J
  obtain ⟨C, hCα, hCβ⟩ := exists_common_satake_exponent u u' hα hβ
  have cp := fun {Q f : ℂ → ℂ} (dQ : Differentiable ℂ Q) (df : Differentiable ℂ f) (hf : LfK P Q f) =>
    cont_pair h0 hP hCα hCβ hdiff dQ df hf
  constructor
  · intro hnd
    obtain ⟨f, fd, fp, hf, hk⟩ : ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P 1 f ∧
        ((n ≠ m ∧ (1 : ℂ → ℂ) = 1) ∨ ∃ h : m = n, IsPoleCancellingFactor π (h ▸ π') 1) := by
      by_cases hnm : n = m
      · subst hnm
        have nb : ∀ t, ¬ IsTwistedConjugate π π' t := fun t d => hnd t ((isTwistedConjugate_iff_isTwistedContragredient hE hF hn u t).1 d)
        obtain ⟨f, a, b, c⟩ := (hE K n n π π' P Pd ε hn hm u u' J).2 rfl 1 (Or.inl ⟨nb, rfl⟩)
        exact ⟨f, a, b, c, Or.inr ⟨rfl, Or.inl ⟨nb, rfl⟩⟩⟩
      · obtain ⟨f, a, b, c⟩ := (hE K n m π π' P Pd ε hn hm u u' J).1 hnm
        exact ⟨f, a, b, c, Or.inl ⟨hnm, rfl⟩⟩
    have e := fun s hs => cp (differentiable_const 1) fd hf s hs
    refine ⟨fun s => f s * ∏ v ∈ S, (P v).eval (Xs v s), fd.mul (differentiable_prod_localFactor S P), poly_prod fp S P, fun s hs => ?_,
      fun s hs => ?_⟩
    · have := isLS s hs
      convert this using 1
      beta_reduce
      rw [e s hs, one_mul]
    · rcases hs.lt_or_eq with h | h
      · beta_reduce; rw [e s h, one_mul]; exact Complex.exp_ne_zero _
      · exact hNV K n m π π' S α β 1 _ hn hm u u' hα hβ hk (fd.mul (differentiable_prod_localFactor S P)) e s h.symm
  · intro t hdu
    have hdu' := hdu
    obtain ⟨h, -⟩ := hdu
    subst h
    have db : IsTwistedConjugate π π' t := (isTwistedConjugate_iff_isTwistedContragredient hE hF hn u t).2 hdu'
    obtain ⟨f, fd, fp, hf⟩ := (hE K n n π π' P Pd ε hn hm u u' J).2 rfl (fun s => s - 1 - t * I) (Or.inr ⟨t, db, rfl⟩)
    have dQ : Differentiable ℂ fun s : ℂ => s - 1 - t * I := by fun_prop
    have e := fun s hs => cp dQ fd hf s hs
    refine ⟨fun s => f s * ∏ v ∈ S, (P v).eval (Xs v s), G, fd.mul (differentiable_prod_localFactor S P), poly_prod fp S P, isLS,
      fun s hs => ?_, fun s hs => e s hs⟩
    rcases hs.lt_or_eq with h | h
    · beta_reduce; rw [e s h]
      refine mul_ne_zero (fun z => ?_) (Complex.exp_ne_zero _)
      have := congrArg re z
      simp at this
      linarith
    · exact hNV K n n π π' S α β _ _ hn hm u u' hα hβ (Or.inr ⟨rfl, Or.inr ⟨t, db, rfl⟩⟩)
        (fd.mul (differentiable_prod_localFactor S P)) e s h.symm
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
namespace RankinSelbergTheory.PrimeSeriesDivergence
theorem part (hE : ConjugateRankinSelbergEntire) (hF : FacEx) : Part := HeckeEigenvalueBound.part hE hF (nv hE hF)
theorem ent' (hE : ConjugateRankinSelbergEntire) (hF : FacEx) : Ent := ent hE hF (part hE hF)
end RankinSelbergTheory.PrimeSeriesDivergence
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator Pointwise Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL (CP UnitaryMaximalCompact)
open AutomorphicRepresentationsGL.Loc (isCompact_unitaryMaximalCompact)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
def MaximalCompactSupportedOn (S : Finset (CP K)) : Set (ArchimedeanGL₃ K n) := {g | ∀ v, (v ∈ S → g.2 v ∈ UnitaryMaximalCompact ℂ (Fin n)) ∧ (v ∉ S → g.2 v = 1)}
theorem mem_maximalCompactSupportedOn {S : Finset (CP K)} {g : ArchimedeanGL₃ K n} : g ∈ MaximalCompactSupportedOn S ↔ ∀ v, (v ∈ S → g.2 v ∈ UnitaryMaximalCompact ℂ (Fin n)) ∧ (v ∉ S → g.2 v = 1) := Iff.rfl
theorem ιv_ap (v : CP K) (h : GL (Fin n) ℂ) (w) : (ιv v h).2 w = if w = v then h else 1 := by
  by_cases e : w = v
  · subst e; simp [ιv]
  · simp [ιv, e]
theorem kf_S (E1 : URep (ArchimedeanGL₃ K n)) {x : E1.E} (h : ∀ v, IsKFiniteVector₂ (ur E1) (ιv v '' UnitaryMaximalCompact ℂ (Fin n)) x) :
    IsKFiniteVector₂ (ur E1) (NumberFieldFlath.ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n)) x := by
  have k : ∀ S : Finset (CP K), IsKFiniteVector₂ (ur E1) (MaximalCompactSupportedOn S) x := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      refine IsKFiniteVector₂.mono (K := {1}) ?_ fun g hg => Prod.ext (gi_one g) (funext fun v => (mem_maximalCompactSupportedOn.1 hg v).2 (by simp))
      show FiniteDimensional ℂ (Submodule.span ℂ _)
      rw [Set.image_singleton]; infer_instance
    | insert v S hv ih =>
      refine (kf_mul (ur E1) (A := ιv v '' UnitaryMaximalCompact ℂ (Fin n)) (B := MaximalCompactSupportedOn S) ?_ (h v) ih).mono fun g hg => ?_
      · rintro _ ⟨k, hk, rfl⟩ b hb
        refine Prod.ext (by simp [gi_one]) (funext fun w => ?_)
        simp only [Prod.snd_mul, Pi.mul_apply, ιv_ap]
        by_cases e : w = v
        · subst e; simp [(mem_maximalCompactSupportedOn.1 hb w).2 hv]
        · simp [e]
      · refine ⟨ιv v (g.2 v), ⟨g.2 v, (mem_maximalCompactSupportedOn.1 hg v).1 (Finset.mem_insert_self _ _), rfl⟩, (1, Function.update g.2 v 1),
          mem_maximalCompactSupportedOn.2 fun w => ⟨fun m => ?_, fun m => ?_⟩, Prod.ext (by simp [gi_one]) (funext fun w => ?_)⟩
        · have : w ≠ v := fun e => hv (e ▸ m)
          simp only [Function.update_of_ne this]; exact (mem_maximalCompactSupportedOn.1 hg w).1 (Finset.mem_insert_of_mem m)
        · by_cases e : w = v
          · subst e; simp
          · simp only [Function.update_of_ne e]; exact (mem_maximalCompactSupportedOn.1 hg w).2 (by simp [e, m])
        · simp only [Prod.snd_mul, Pi.mul_apply, ιv_ap]
          by_cases e : w = v
          · subst e; simp
          · simp [e]
  exact (k Finset.univ).mono fun g hg => mem_maximalCompactSupportedOn.2 fun v => ⟨fun _ => hg.2 v trivial, fun m => absurd (Finset.mem_univ v) m⟩
theorem kFin_smul {H : Type} [Group H] [TopologicalSpace H] (σ : URep H) {K : Set H} {u : σ.E} (h : σ.IsKFiniteVector K u) (c : ℂ) :
    σ.IsKFiniteVector K (c • u) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k u) '' K)) := h
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => σ.ρ k u) '' K)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  show σ.ρ k (c • u) ∈ _
  rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem ex_pure (E1 : URep (ArchimedeanGL₃ K n)) (A : CP K → URep (GL (Fin n) ℂ)) (hA : ∀ v, BoundedIntertwiners (A v) (ur E1) (ιv v) ≠ ⊥) :
    ∃ x : E1.E, x ≠ 0 ∧ IsKFiniteVector₂ (ur E1) (NumberFieldFlath.ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n)) x ∧ ∀ v, ∃ T ∈ BoundedIntertwiners (A v) (ur E1) (ιv v), ∃ u, T u = x := by
  have ka : ∀ v, ∃ u : (A v).E, ‖u‖ = 1 ∧ (A v).IsKFiniteVector (UnitaryMaximalCompact ℂ (Fin n)) u := fun v => by
    obtain ⟨u, u0, hu⟩ := ex_kf (A v) _ (isCompact_unitaryMaximalCompact (𝕜 := ℂ) (ι := Fin n))
    refine ⟨(‖u‖⁻¹ : ℂ) • u, ?_, kFin_smul _ hu _⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 u0)]
  choose a a1 a2 using ka
  have a0 : ∀ v, a v ≠ 0 := fun v e => by simpa [e] using a1 v
  obtain ⟨x, x0, hx⟩ := prod_co (G := fun _ : CP K => GL (Fin n) ℂ) (eI (K := K) (n := n)).toMulEquiv.toMonoidHom
    eI.surjective A a a0 E1 fun i => hom_co (hA i) (a i)
  have co1 : ∀ v, (A v).co (a v) (a v) 1 = 1 := fun v => by
    simp [URep.co, inner_self_eq_norm_sq_to_K, a1 v]
  have T : ∀ v, ∃ T : (A v).E →ₗᵢ[ℂ] E1.E, T (a v) = x ∧ ∀ g u, T ((A v).ρ g u) = E1.ρ (ιv v g) (T u) := fun v =>
    gns (A v) (ur E1) (ιv v) (a v) x (a0 v) fun g => by
      have := hx (Pi.mulSingle v g)
      rw [Finset.prod_eq_single v (fun w _ e => by rw [Pi.mulSingle_eq_of_ne e, co1]) (by simp), Pi.mulSingle_eq_same] at this
      exact this
  choose T t1 t2 using T
  refine ⟨x, x0, kf_S E1 fun v => ?_, fun v => ⟨(T v).toContinuousLinearMap, t2 v, a v, t1 v⟩⟩
  have := IsKFiniteVector₂.map (π := ur (A v)) (π' := ur E1) (K' := ιv v '' UnitaryMaximalCompact ℂ (Fin n)) (a2 v) (T v).toLinearMap
    fun k' hk' => by
      obtain ⟨k, hk, rfl⟩ := hk'
      exact ⟨k, hk, (t2 v k (a v)).symm⟩
  rw [LinearIsometry.coe_toLinearMap, t1 v] at this
  exact this
end RankinSelbergTheory.WhittakerModels
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator Pointwise Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL (CP UnitaryMaximalCompact)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
theorem superdiagonalSum_val_one : supA ((1 : GL (Fin n) ℂ).val) = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    split_ifs with h
    · exact Matrix.one_apply_ne h.ne
    · rfl
theorem placeEmbedding_mem_unipotent {u : GL (Fin n) ℂ} (h : UniT u) (v : CP K) : IsArchimedeanUnitriangular (ιv v u) :=
  ⟨fun w => isEmptyElim w, fun w => by rw [ιv_ap]; split_ifs; exacts [h, UniT.one]⟩
theorem unipotentCharacter_placeEmbedding (b : Bool) (v : CP K) (u : GL (Fin n) ℂ) : cb b (ιv v u) = c1 b u := by
  have e : ∑ w, 2 * (supA ((ιv v u).2 w).val).re = 2 * (supA u.val).re := by
    rw [Finset.sum_eq_single v (fun w _ e => by rw [ιv_ap, if_neg e, superdiagonalSum_val_one]; simp) (by simp), ιv_ap, if_pos rfl]
  have : (genericUnipotentCharacter (ιv v u) : ℂ) = Complex.exp ((2 * Real.pi * (2 * (supA u.val).re) : ℝ) * Complex.I) := by
    simp only [genericUnipotentCharacter, Finset.univ_eq_empty, Finset.sum_empty, zero_add, e, Circle.coe_exp]
  cases b
  · simp only [cb, Bool.false_eq_true, if_false, this, c1, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  · simp only [cb, if_true, this, c1]; congr 1; push_cast; ring
def mulLocalComponent (v : CP K) (c : GL (Fin n) ℂ → ℂ) (β : ArchimedeanGL₃ K n → ℂ) (y : ArchimedeanGL₃ K n) : ℂ := c (y.2 v) * β y
def bt (v : CP K) (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (y : ArchimedeanGL₃ K n) : ℂ := ∏ w ∈ Finset.univ.erase v, a w (y.2 w).val
theorem pT_split (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (v : CP K) (y : ArchimedeanGL₃ K n) :
    pT a (rI y) = mulLocalComponent v (fun h => a v h.val) (bt v a) y := by
  rw [productTestFunction_apply, mulLocalComponent, bt, Finset.mul_prod_erase _ (fun w => a w (y.2 w).val) (Finset.mem_univ v)]
theorem bt_mul_local_right (v : CP K) (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (y : ArchimedeanGL₃ K n) (h) : bt v a (y * ιv v h) = bt v a y :=
  Finset.prod_congr rfl fun w hw => by
    simp only [Prod.snd_mul, Pi.mul_apply, ιv_ap, if_neg (Finset.ne_of_mem_erase hw), mul_one]
theorem bt_mul_local_left (v : CP K) (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (y : ArchimedeanGL₃ K n) (h) : bt v a (ιv v h * y) = bt v a y :=
  Finset.prod_congr rfl fun w hw => by
    simp only [Prod.snd_mul, Pi.mul_apply, ιv_ap, if_neg (Finset.ne_of_mem_erase hw), one_mul]
variable {a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ}
theorem continuous_bt (ta : ∀ w, (glV n).Test (a w)) (v : CP K) : Continuous (bt (K := K) v a) :=
  continuous_finsetProd _ fun w _ => ((ta w).cont).comp ((continuous_apply w).comp continuous_snd)
theorem exists_norm_bt_le (ta : ∀ w, (glV n).Test (a w)) (v : CP K) : ∃ B, 0 ≤ B ∧ ∀ y : ArchimedeanGL₃ K n, ‖bt v a y‖ ≤ B := by
  choose C hC using fun w => (ta w).cont.bounded_above_of_compact_support (ta w).2
  refine ⟨∏ w ∈ Finset.univ.erase v, |C w|, by positivity, fun y => ?_⟩
  rw [bt, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => (hC w _).trans (le_abs_self _)
def Kb (v : CP K) (C : Set (GL (Fin n) ℂ)) (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) : Set (ArchimedeanGL₃ K n) :=
  eI '' (univ.pi fun w => if w = v then C else tsupport fun g : GL (Fin n) ℂ => a w g.val)
theorem isCompact_Kb (ta : ∀ w, (glV n).Test (a w)) (v : CP K) {C} (hC : IsCompact C) : IsCompact (Kb (K := K) v C a) :=
  (isCompact_univ_pi fun w => by split_ifs; exacts [hC, (ta w).2]).image eI.continuous
theorem mem_Kb_of_mulLocalComponent_ne_zero (v : CP K) {c : GL (Fin n) ℂ → ℂ} {C} (hc : ∀ g, c g ≠ 0 → g ∈ C) {y : ArchimedeanGL₃ K n}
    (h : mulLocalComponent v c (bt v a) y ≠ 0) : y ∈ Kb v C a := by
  refine ⟨y.2, fun w _ => ?_, eI.apply_symm_apply y⟩
  show y.2 w ∈ (if w = v then C else _)
  split_ifs with e
  · subst e; exact hc _ (left_ne_zero_of_mul h)
  · exact subset_tsupport _ (fun z => right_ne_zero_of_mul h (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ w⟩) z))
theorem mulLocalComponent_cc (ta : ∀ w, (glV n).Test (a w)) (v : CP K) {c : GL (Fin n) ℂ → ℂ} (hc : Cc c) : Cc (mulLocalComponent (K := K) v c (bt v a)) :=
  ⟨(hc.1.comp ((continuous_apply v).comp continuous_snd)).mul (continuous_bt ta v),
    HasCompactSupport.intro (isCompact_Kb ta v hc.2) fun y hy => by_contra fun h => hy (mem_Kb_of_mulLocalComponent_ne_zero v (fun g e => subset_tsupport _ e) h)⟩
theorem wf_v {b : Bool} {E1 : URep (ArchimedeanGL₃ K n)} {Λ} (hΛ : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ) (ta : ∀ w, (glV n).Test (a w)) (v : CP K)
    {A : URep (GL (Fin n) ℂ)} {T} (hT : T ∈ BoundedIntertwiners A (ur E1) (ιv v)) :
    IsWhittakerFunctionalForm UniT (c1 b) A fun c u => Λ (mulLocalComponent v c (bt v a)) (T u) where
  add c d hc hd u := by
    rw [show mulLocalComponent v (c + d) (bt v a) = mulLocalComponent v c (bt v a) + mulLocalComponent v d (bt v a) from funext fun y => add_mul _ _ _]
    exact hΛ.add _ _ (mulLocalComponent_cc ta v hc) (mulLocalComponent_cc ta v hd) _
  smul z c hc u := by
    rw [show mulLocalComponent v (z • c) (bt v a) = z • mulLocalComponent v c (bt v a) from funext fun y => mul_assoc _ _ _]
    exact hΛ.smul z _ (mulLocalComponent_cc ta v hc) _
  add' c hc u u' := by rw [map_add]; exact hΛ.add' _ (mulLocalComponent_cc ta v hc) _ _
  smul' c hc z u := by rw [map_smul]; exact hΛ.smul' _ (mulLocalComponent_cc ta v hc) _ _
  bd C hC := by
    obtain ⟨B, B0, hB⟩ := exists_norm_bt_le ta v
    obtain ⟨D, hD⟩ := hΛ.bd _ (isCompact_Kb (K := K) ta v hC)
    refine ⟨|D| * B * ‖T‖, fun c hc hs M hM u => ?_⟩
    have M0 := (norm_nonneg _).trans (hM 1)
    refine (hD _ (mulLocalComponent_cc ta v hc) (fun y h => mem_Kb_of_mulLocalComponent_ne_zero v hs h) (M * B) (fun y => ?_) _).trans ?_
    · rw [mulLocalComponent, norm_mul]; exact mul_le_mul (hM _) (hB y) (norm_nonneg _) M0
    · calc D * (M * B) * ‖T u‖ ≤ |D| * (M * B) * (‖T‖ * ‖u‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)) (T.le_opNorm u) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
  right c hc h u := by
    have e : mulLocalComponent v (fun g => c (g * h)) (bt v a) = fun y => mulLocalComponent v c (bt v a) (y * ιv v h) := funext fun y => by
      simp only [mulLocalComponent, bt_mul_local_right, Prod.snd_mul, Pi.mul_apply, ιv_ap, if_true]
    rw [e, hΛ.right _ (mulLocalComponent_cc ta v hc), ← map_inv, ← hT]
  left c hc u hu z := by
    have e : mulLocalComponent v (fun g => c (u⁻¹ * g)) (bt v a) = fun y => mulLocalComponent v c (bt v a) ((ιv v u)⁻¹ * y) := funext fun y => by
      simp only [mulLocalComponent, ← map_inv, bt_mul_local_left, Prod.snd_mul, Pi.mul_apply, ιv_ap, if_true]
    rw [e, hΛ.left _ (mulLocalComponent_cc ta v hc) _ (placeEmbedding_mem_unipotent hu v), unipotentCharacter_placeEmbedding]
end RankinSelbergTheory.WhittakerModels
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator Pointwise Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL (CP UnitaryMaximalCompact)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
def ag (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (g : ArchimedeanGL₃ K n) (w : CP K) (M : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  a w ((glV n).r (g.2 w)⁻¹ * M)
theorem ag_congr_of_component_eq (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) {g g' : ArchimedeanGL₃ K n} {w} (e : g.2 w = g'.2 w) : ag a g w = ag a g' w :=
  funext fun M => by simp only [ag, e]
theorem productTestFunction_inv_mul (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (g : ArchimedeanGL₃ K n) :
    (fun y => pT a (rI (g⁻¹ * y))) = fun y => pT (ag a g) (rI y) := rfl
theorem test_ag {a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ} (ta : ∀ w, (glV n).Test (a w)) (g : ArchimedeanGL₃ K n) :
    ∀ w, (glV n).Test (ag a g w) := pT_tr' ta g
theorem bt_congr_of_eq_off_place {v : CP K} {β β' : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ} (h : ∀ w, w ≠ v → β w = β' w) :
    bt (K := K) v β = bt v β' := funext fun y => Finset.prod_congr rfl fun w hw => by rw [h w (Finset.ne_of_mem_erase hw)]
theorem F_eq (Λ : (ArchimedeanGL₃ K n → ℂ) → E → ℂ) (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ) (g : ArchimedeanGL₃ K n) (v : CP K) (x : E) :
    Λ (fun y => pT a (rI (g⁻¹ * y))) x = Λ (mulLocalComponent v (fun h => ag a g v h.val) (bt v (ag a g))) x := by
  rw [pT_tr]; congr 1; funext y; exact pT_split _ _ _
theorem mult {b : Bool} {E1 : URep (ArchimedeanGL₃ K n)} {Λ} (hΛ : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ) {a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ}
    (ta : ∀ w, (glV n).Test (a w)) {x : E1.E} (v : CP K) {A : URep (GL (Fin n) ℂ)} {T} (hT : T ∈ BoundedIntertwiners A (ur E1) (ιv v))
    {u} (hx : T u = x) (n0 : Λ (fun y => pT a (rI ((1 : ArchimedeanGL₃ K n)⁻¹ * y))) x ≠ 0) (h) (g' : ArchimedeanGL₃ K n) (hg : g'.2 v = 1) :
    Λ (fun y => pT a (rI ((ιv v h * g')⁻¹ * y))) x * Λ (fun y => pT a (rI ((1 : ArchimedeanGL₃ K n)⁻¹ * y))) x =
      Λ (fun y => pT a (rI ((ιv v h)⁻¹ * y))) x * Λ (fun y => pT a (rI (g'⁻¹ * y))) x := by
  subst hx
  rw [F_eq Λ a _ v, F_eq Λ a 1 v, F_eq Λ a (ιv v h) v, F_eq Λ a g' v] at *
  have w1 : IsWhittakerFunctionalForm UniT (c1 b) A fun c u => Λ (mulLocalComponent v c (bt v (ag a 1))) (T u) := wf_v hΛ (pT_tr' ta 1) v hT
  have w2 : IsWhittakerFunctionalForm UniT (c1 b) A fun c u => Λ (mulLocalComponent v c (bt v (ag a g'))) (T u) := wf_v hΛ (pT_tr' ta g') v hT
  obtain ⟨κ, hκ⟩ := duV b A w1 w2 (pT_tr' ta 1 v) n0
  have e1 : ag a (ιv v h * g') v = ag a (ιv v h) v := ag_congr_of_component_eq a (by simp [ιv_ap, hg])
  have e2 : bt v (ag a (ιv v h * g')) = bt v (ag a g') := bt_congr_of_eq_off_place fun w e => ag_congr_of_component_eq a (by simp [ιv_ap, e])
  have e3 : bt v (ag a (ιv v h)) = bt v (ag a 1) := bt_congr_of_eq_off_place fun w e => ag_congr_of_component_eq a (by simp [ιv_ap, e])
  have e4 : ag a g' v = ag a 1 v := ag_congr_of_component_eq a (by simp [hg])
  rw [e1, e2, e3, e4, hκ _ (show (glV n).Test (ag a (ιv v h) v) from pT_tr' ta _ v),
    hκ _ (show (glV n).Test (ag a 1 v) from pT_tr' ta _ v)]
  ring
theorem prod_of (F : ArchimedeanGL₃ K n → ℂ) (F1 : F 1 = 1) (hm : ∀ v h (g' : ArchimedeanGL₃ K n), g'.2 v = 1 → F (ιv v h * g') = F (ιv v h) * F g')
    (g : ArchimedeanGL₃ K n) : F g = ∏ v, F (ιv v (g.2 v)) := by
  have k : ∀ S : Finset (CP K), F (1, fun w => if w ∈ S then g.2 w else 1) = ∏ v ∈ S, F (ιv v (g.2 v)) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, show ((1 : AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ), fun w => if w ∈ (∅ : Finset (CP K)) then g.2 w else 1) = 1 from
        Prod.ext rfl (funext fun w => by simp)]
      exact F1
    | insert v S hv ih =>
      rw [Finset.prod_insert hv, ← ih, ← hm v _ _ (by simp [hv])]
      congr 1
      refine Prod.ext (by simp [ιv]) (funext fun w => ?_)
      simp only [Prod.snd_mul, Pi.mul_apply, ιv_ap, Finset.mem_insert]
      by_cases e : w = v
      · subst e; simp [hv]
      · simp [e]
  have := k Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  rwa [show ((1 : AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ), g.2) = g from Prod.ext (gi_one g).symm rfl] at this
variable {b : Bool} {E : URep (G K n)} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {i : π.1 →ₗ[ℂ] E.E} {W : E.E →ₗ[ℂ] ℂ} {E1 : URep (ArchimedeanGL₃ K n)}
theorem Md.nzP (M : Md b (νP K n) E i W) (hn : 0 < n) (h0 : JS' E1 E ≠ ⊥) {x : E1.E} (x0 : x ≠ 0) :
    ∃ (κ : JS' E1 E) (a : CP K → Matrix (Fin n) (Fin n) ℂ → ℂ), (∀ w, (glV n).Test (a w)) ∧
      W (archimedeanConvolutionOperator (νP K n) E (fun y => pT a (rI y)) (κ.1 x)) ≠ 0 := by
  obtain ⟨κ, k1, k0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨a, t, a0⟩ := sep_prod E1 x0
  obtain ⟨φ, e⟩ := M.mem _ (tc (pT_test t)) (κ x) (k1.2.mono fun k h => h x)
  by_contra! c
  have := eq_zero_of_WK_eq_zero hn (additiveCharacter_property b) φ.2 fun g => by
    have := M.tr (κ := ⟨κ, k1⟩) e g.1 g.2
    exact this.trans ((congrArg (fun f => W (archimedeanConvolutionOperator (νP K n) E f ((IntertwinerRepresentation E1 E g.2 ⟨κ, k1⟩).1 x))) (productTestFunction_inv_mul a g.1)).trans
      (c (IntertwinerRepresentation E1 E g.2 ⟨κ, k1⟩) (ag a g.1) (test_ag t g.1)))
  exact k0 (hom_zero k1.1 a0 ((oT_intertwiner_eq_integral ⟨κ, k1⟩ (tc (pT_test t)) x).symm.trans (e.symm.trans
    ((congrArg i (Subtype.ext this)).trans i.map_zero))))
end RankinSelbergTheory.WhittakerModels
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator Pointwise Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂ LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL (CP UnitaryMaximalCompact)
theorem factorizableArchWhittaker (sc : ScOf) : FactorizableArchWhittaker₂ := fun K _ _ _ n π b hn hu => by
  obtain ⟨D, h, W, M⟩ := exists_archimedeanWhittakerModel hn hu b (νP K n)
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨⟨E1, hE⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ ca
  have hA : ∀ v, ∃ A : URep (GL (Fin n) ℂ), BoundedIntertwiners A (ur E1) (ιv v) ≠ ⊥ := fun v => by
    obtain ⟨M0, m, -⟩ := (same_self π).2 v
    obtain ⟨A, a, a0, x, y⟩ := exists_archimedean_component (plC v) D h m
    exact ⟨A, hom_down StrongMultiplicityOne₂.flI.toGen2 hE x⟩
  choose A hA using hA
  obtain ⟨x, x0, kx, px⟩ := ex_pure E1 A hA
  obtain ⟨κ, a, ta, n0⟩ := M.nzP hn hE x0
  obtain ⟨Λ, hΛ, n0⟩ : ∃ Λ : (ArchimedeanGL₃ K n → ℂ) → E1.E → ℂ, IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ ∧ Λ (fun y => pT a (rI y)) x ≠ 0 :=
    ⟨_, M.wf E1 κ, n0⟩
  set F : ArchimedeanGL₃ K n → ℂ := fun g => Λ (fun y => pT a (rI (g⁻¹ * y))) x with hF
  have F1 : F 1 ≠ 0 := by simpa [hF] using n0
  have Fa := M.fac sc hn hu (hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ (pT_test ta) n0
  have cF : Continuous F := (Fa.2 _ x (pT_test ta)).1
  set c := (F 1)⁻¹
  have Fc := (Fa.2 _ x (test_smul (pT_test ta) c)).2 (.inr kx)
  have eF : (fun g => Λ (fun y => (c • pT a) (rI (g⁻¹ * y))) x) = fun g => c * F g := funext fun g =>
    hΛ.smul c _ (cc_l (tc (pT_test ta)) g⁻¹) x
  rw [eF] at Fc
  have hm : ∀ v h (g' : ArchimedeanGL₃ K n), g'.2 v = 1 → c * F (ιv v h * g') = c * F (ιv v h) * (c * F g') := fun v h g' hg => by
    obtain ⟨T, hT, u, e⟩ := px v
    have this' : F (ιv v h * g') * F 1 = F (ιv v h) * F g' := mult hΛ ta v hT e (by simpa [hF] using F1) h g' hg
    have k : c * F 1 = 1 := inv_mul_cancel₀ F1
    linear_combination c * c * this' - c * F (ιv v h * g') * k
  refine ⟨fun v h => c * F (ιv v h), fun v => ⟨continuous_const.mul (cF.comp (ιv_cont v)), ?_, fun u hu g => ?_⟩, ?_⟩
  · show c * F (ιv v 1) = 1
    rw [map_one]; exact inv_mul_cancel₀ F1
  · show c * F (ιv v (u * g)) = c1 b u * (c * F (ιv v g))
    have : F (ιv v u * ιv v g) = cb b (ιv v u) * F (ιv v g) := wf_left hΛ (pT_test ta) x (placeEmbedding_mem_unipotent hu v) (ιv v g)
    rw [map_mul, this, unipotentCharacter_placeEmbedding]; ring
  · convert Fc using 1
    funext g
    exact (prod_of (fun g => c * F g) (inv_mul_cancel₀ F1) hm g).symm
end RankinSelbergTheory.WhittakerModels
end
end
section
namespace RankinSelbergTheory.Core1
open Core0
variable (s : WhittakerModels.ScOf) (e : KirillovKernelEqualRank)
include s e
theorem fe : GlobalFunctionalEquation₂ := Core0.fe s A1.kirillovDualProductForm_holds e
theorem part : Part := PrimeSeriesDivergence.part (conjugateRankinSelbergEntire_of_kirillovKernel s e) (WhittakerModels.facEx s)
theorem ent : Ent := PrimeSeriesDivergence.ent' (conjugateRankinSelbergEntire_of_kirillovKernel s e) (WhittakerModels.facEx s)
theorem cuspidalSupportUniqueness_holds : AutomorphicRepresentationsGL.CuspidalSupportUniqueness := GammaVerticalStrips.cuspidalSupportUniqueness_of_part (part s e)
theorem isobaricStrongMultiplicityOne_holds : AutomorphicRepresentationsGL.JacquetShalikaIsobaricClassification := GammaVerticalStrips.isobaricStrongMultiplicityOne_of_partial (part s e)
theorem gs : AutomorphicRepresentationsGL.RankinSelbergBoundedInStrips := GammaVerticalStrips.gs (ent s e)
theorem localFactorsHaveNoPoles : LocalFactorsHaveNoPoles₂ := LocalZetaIntegrals₂.localFactorsHaveNoPoles_of_entire (part s e) (ent s e) (WhittakerModels.facEx s)
theorem pole (b : MaassFixedVectorBesselFactorisation) : Pole' :=
  ArchimedeanUnfolding₂.pole globalIntegralEntire₂ Eu.euler Core0.cuspidalUnfolding_holds RootExchange₂.exch (conjugateRankinSelbergEntire_of_kirillovKernel s e) (WhittakerModels.facEx s) HeckeEigenvalueBound.crude_holds₂ (WhittakerModels.factorizableArchWhittaker s) WhittakerEstimates.kirillovOneComplexPlace_holds WhittakerEstimates.stepW_holds b
theorem archMultiplicativityGLnGL2_of_eisenstein (b : MaassFixedVectorBesselFactorisation) (E : EisensteinWithArchWhittaker) : ArchMultiplicativityGLnGL2 :=
  GlobalIntegralRelations.archMultiplicativityGLnGL2_of_global (genDual s A1.kirillovDualProductForm_holds) b (WhittakerModels.facEx s) HeckeEigenvalueBound.crude_holds₂ (conjugateRankinSelbergEntire_of_kirillovKernel s e) (C2.fourierCoefficientMajorant_of_decay A2.decay) E
theorem multiplicativityGL2GL2_of_eisenstein (g : GenDualE) (b : MaassWhittakerBesselFactorisation) (E : EisensteinWithArchWhittaker) : BaseChangeAndInduction.Mul22 := GlobalIntegralRelations.multiplicativityGL2GL2_of_global g b (WhittakerModels.facEx s) HeckeEigenvalueBound.crude_holds₂ (conjugateRankinSelbergEntire_of_kirillovKernel s e) E
end RankinSelbergTheory.Core1
end
section
namespace RankinSelbergTheory.Main
theorem sc : WhittakerModels.ScOf := S1.scOf
theorem facEx : FacEx := WhittakerModels.facEx sc
theorem conjugateRankinSelbergEntire₂ : ConjugateRankinSelbergEntire := Core0.conjugateRankinSelbergEntire_of_kirillovKernel sc A1.kirillovKernelEqualRank_holds
theorem genDual : GenDual := Core0.genDual sc A1.kirillovDualProductForm_holds
theorem js : JacquetShalikaBound₂ := Core0.js sc A1.kirillovKernelEqualRank_holds
theorem part : Part := Core1.part sc A1.kirillovKernelEqualRank_holds
theorem ent : Ent := Core1.ent sc A1.kirillovKernelEqualRank_holds
theorem fe : GlobalFunctionalEquation₂ := Core1.fe sc A1.kirillovKernelEqualRank_holds
theorem cuspidal_support_uniqueness : AutomorphicRepresentationsGL.CuspidalSupportUniqueness := Core1.cuspidalSupportUniqueness_holds sc A1.kirillovKernelEqualRank_holds
theorem isobaric_strong_multiplicity_one : AutomorphicRepresentationsGL.JacquetShalikaIsobaricClassification := Core1.isobaricStrongMultiplicityOne_holds sc A1.kirillovKernelEqualRank_holds
theorem gs : AutomorphicRepresentationsGL.RankinSelbergBoundedInStrips := Core1.gs sc A1.kirillovKernelEqualRank_holds
theorem localFactorsHaveNoPoles_holds : LocalFactorsHaveNoPoles₂ := Core1.localFactorsHaveNoPoles sc A1.kirillovKernelEqualRank_holds
theorem sha : Sha := LocalZetaIntegrals₂.sha facEx
theorem avg : Avg := RankinSelbergTheory.avg
theorem dens : Dens := RankinSelbergTheory.dens
theorem ms0 : CrudeArchimedeanBound := UnitaryExponents.ms0
end RankinSelbergTheory.Main
end
