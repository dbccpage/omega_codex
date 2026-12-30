import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ProductTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ArchimedeanFunctions
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralLemmas
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.BaseFieldSide
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceOnCuspForm
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Places
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.SatakeComparison
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Statement
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.TwistedConjugationNorms
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ConeCombinatorics
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Main
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.UnitElements
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.IwahoriFiltration
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.LocalFields.Completions.LocalDegreeAndNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.TwistOrbitEulerFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.ClassForm
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.Main
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Side
section hil
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem noncommProd_apply_eigenvector {ι : Type} (s : Finset ι) (f : ι → E →L[ℂ] E) (comm) {y : E} {l : ℂ} (h : ∀ i ∈ s, f i y = l • y) :
    (s.noncommProd f comm) y = l ^ s.card • y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, ContinuousLinearMap.mul_apply,
      ih _ fun j hj => h j (Finset.mem_insert_of_mem hj), map_smul, h i (Finset.mem_insert_self _ _), smul_smul,
      Finset.card_insert_of_notMem hi, pow_succ]
end hil
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N) {c : ℝ}
theorem eL_jL_eq_mulSingle (k) (g) : b.eL (splitFactorInclusion b k g) = ((Pi.mulSingle k g, 1), 1) := b.eL.apply_symm_apply _
abbrev jk (k : Fin (m + 1)) : ArchimedeanGL₄ F n →* GA L (Fin n) := (splitFactorInclusion b k).comp (MonoidHom.inl _ _)
theorem jk_snd_eq_one (sf : Soft L n) (lf1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) (k) (a : ArchimedeanGL₄ F n) :
    (jk b k a).2 = 1 := by
  have e := eL_jL_eq_mulSingle b k ((a, 1) : G0 n T)
  refine sf.ext _ _ fun w => ?_
  rw [map_one]
  obtain ⟨u, ι, hι⟩ := lf1 w
  by_cases hw : w ∈ b.SL
  · rcases Finset.mem_union.1 ((b.SL_iff u w ι hι).1 hw) with hu | hu
    · obtain ⟨k', hk', -⟩ := b.wT_all ⟨u, hu⟩ w ι hι
      subst hk'
      show cp _ (splitFactorInclusion b k (a, 1)).2 = 1
      rw [b.L_T, e]
      by_cases h : k' = k
      · subst h; simp
      · simp [Pi.mulSingle_eq_of_ne h]
    · have hk' := b.w_uniq ⟨u, hu⟩ w ι hι
      subst hk'
      show cp _ (splitFactorInclusion b k (a, 1)).2 = 1
      rw [← b.L_N, e]; rfl
  · show cp _ (splitFactorInclusion b k (a, 1)).2 = 1
    rw [← b.L_S _ _ hw, e]; simp
theorem eI_jk_fst_eq_mulSingle (k) (a : ArchimedeanGL₄ F n) : eI b (jk b k a).1 = Pi.mulSingle k a := funext fun k' => by
  refine (inf_eq b (splitFactorInclusion b k (a, 1)) k').symm.trans ?_
  rw [eL_jL_eq_mulSingle]
  by_cases h : k' = k
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h]
def jp : (Fin (m + 1) → ArchimedeanGL₄ F n) →* GA L (Fin n) := archimedeanInclusion.comp (eI b).symm.toMulEquiv.toMonoidHom
theorem continuous_jp : Continuous (jp (n := n) b) := continuous_archimedeanInclusion₂.comp (eI b).symm.continuous
theorem jp_eI_eq_jI (x : ArchimedeanGL₄ L n) : jp b (eI b x) = archimedeanInclusion x := congrArg archimedeanInclusion ((eI b).symm_apply_apply x)
theorem jk_eq_of_isExt (sf : Soft L n) (lf1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) (k) :
    jk (n := n) b k = (jp b).comp (MonoidHom.mulSingle (fun _ => ArchimedeanGL₄ F n) k) := MonoidHom.ext fun a =>
  Prod.ext (by
    show _ = (eI b).symm (Pi.mulSingle k a)
    rw [ContinuousMulEquiv.eq_symm_apply, eI_jk_fst_eq_mulSingle]) (jk_snd_eq_one b sf lf1 k a)
theorem exists_jk_decomposition (sf : Soft L n) (lf1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) (k) (g : GA L (Fin n)) :
    ∃ a c', (∀ c'' ∈ (jk (n := n) b k).range, Commute a c'') ∧ c' ∈ (jk (n := n) b k).range ∧ g = a * c' := by
  refine ⟨g * (jk b k ((b.eL g).1.1 k).1)⁻¹, jk b k ((b.eL g).1.1 k).1, ?_, ⟨_, rfl⟩, by simp⟩
  rintro _ ⟨a', rfl⟩
  refine b.eL.injective ?_
  have e1 : b.eL (jk b k ((b.eL g).1.1 k).1) = ((Pi.mulSingle k (((b.eL g).1.1 k).1, 1), 1), 1) := eL_jL_eq_mulSingle b k _
  have e2 : b.eL (jk b k a') = ((Pi.mulSingle k (a', 1), 1), 1) := eL_jL_eq_mulSingle b k _
  simp only [map_mul, map_inv, e1, e2]
  refine Prod.ext (Prod.ext (funext fun k' => ?_) (by simp)) (by simp)
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply]
  by_cases h : k' = k
  · subst h
    simp only [Pi.mulSingle_eq_same]
    exact Prod.ext (by simp) (by simp)
  · simp [Pi.mulSingle_eq_of_ne h]
theorem continuous_mulSingle_archimedeanGL (k : Fin (m + 1)) : Continuous (MonoidHom.mulSingle (fun _ => ArchimedeanGL₄ F n) k) :=
  continuous_mulSingle (A := fun _ => ArchimedeanGL₄ F n) k
theorem integratedOperator_archimedean_eigenvector (s : L2Setting L n c) : ∃ r : ℂ, r ≠ 0 ∧ ∀ (h : ArchimedeanGL₄ F n → ℂ) (y : s.π.E) (lam : ℂ), SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ h →
    (∀ k, Op ((s.π.comp (jp b) (continuous_jp b)).comp (MonoidHom.mulSingle (fun _ => ArchimedeanGL₄ F n) k)
      (continuous_mulSingle_archimedeanGL k)) (mI F n) h y = lam • y) →
    Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI L n) (ArchimedeanTensorPower b h) y = (r * lam ^ (m + 1)) • y := by
  haveI : ((mI L n).map (eI b)).IsHaarMeasure := (eI b).isHaarMeasure_map _
  let M : Measure (Fin (m + 1) → ArchimedeanGL₄ F n) := Measure.pi fun _ => mI F n
  have e := Measure.isMulLeftInvariant_eq_smul ((mI L n).map (eI b)) M
  refine ⟨(Measure.haarScalarFactor ((mI L n).map (eI b)) M : ℝ), by
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne', fun h y lam hh hy => ?_⟩
  let πP := s.π.comp (jp b) (continuous_jp b)
  have cc := cc_ox_of_forall_cc (f := fun _ : Fin (m + 1) => h) fun _ => hh
  have iM : Integrable (piTensorFunction fun _ : Fin (m + 1) => h) M := cc.1.integrable_of_hasCompactSupport cc.2
  have cL := tensorPower_continuous_compactSupport b hh
  have iAL : Integrable (ArchimedeanTensorPower b h) (mI L n) := by
    rw [AL_eq_tn]; exact cL.1.integrable_of_hasCompactSupport cL.2
  have ih := hh.1.integrable_of_hasCompactSupport (μ := mI F n) hh.2
  obtain ⟨cm, eo⟩ := SimpleTraceFormula.opp (Fin (m + 1)) (fun _ => ArchimedeanGL₄ F n) (fun _ => mI F n) πP (fun _ => h)
    continuous_mulSingle_archimedeanGL (fun _ => ih)
  have v : Op πP M (piTensorFunction fun _ : Fin (m + 1) => h) y = lam ^ (m + 1) • y := by
    have := congrArg (fun R : πP.E →L[ℂ] πP.E => R y) eo
    refine this.trans ?_
    exact (noncommProd_apply_eigenvector _ _ cm fun k _ => hy k).trans (by simp)
  let G : (Fin (m + 1) → ArchimedeanGL₄ F n) → s.π.E := fun z => piTensorFunction (fun _ => h) z • πP.ρ z y
  have i := integral_map_equiv (μ := mI L n) (eI b).toHomeomorph.toMeasurableEquiv G
  have g1 : (fun x => ArchimedeanTensorPower b h x • (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂).ρ x y) = fun x => G (eI b x) := funext fun x => by
    show ArchimedeanTensorPower b h x • s.π.ρ (archimedeanInclusion x) y = piTensorFunction (fun _ => h) (eI b x) • s.π.ρ (jp b (eI b x)) y
    rw [jp_eI_eq_jI, AL_eq_tn]; rfl
  rw [Op_eq _ iAL, g1]
  refine i.symm.trans ?_
  rw [show Measure.map (⇑(eI b).toHomeomorph.toMeasurableEquiv) (mI L n) = _ from e, integral_smul_nnreal_measure,
    ← Op_eq πP iM, v, NNReal.smul_def, mul_smul, Complex.coe_smul]
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Side
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N T' N' : Finset (Pl F)} (b : BaseChangeDecomposition σ m n T N) {c : ℝ}
theorem eig_rw (s : L2Setting L n c) {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {τ : Cusp L (Fin n)}
    {j j' : G →* GA L (Fin n)} (e : j = j') (hj' : Continuous j') {m : Measure G} {h : G → ℂ} {lam : ℂ}
    (k : s.Eig τ j m h lam) : ∃ x ∈ s.Z τ, x ≠ 0 ∧ Op (s.π.comp j' hj') m h x = lam • x := by
  subst e
  obtain ⟨_, x, a, b, c⟩ := k
  exact ⟨x, a, b, c⟩
theorem commute_jk_of_ne (k k' : Fin (m + 1)) (h : k ≠ k') (x y : ArchimedeanGL₄ F n) : Commute (jk (n := n) b k x) (jk b k' y) := by
  refine b.eL.injective ?_
  have e1 : b.eL (jk b k x) = ((Pi.mulSingle k (x, 1), 1), 1) := eL_jL_eq_mulSingle b k _
  have e2 : b.eL (jk b k' y) = ((Pi.mulSingle k' (y, 1), 1), 1) := eL_jL_eq_mulSingle b k' _
  simp only [map_mul, e1, e2]
  exact Prod.ext (Prod.ext (Pi.mulSingle_commute h _ _).eq (by simp)) (by simp)
theorem fin_b (sf : Soft L n) (smt : SmoothedCuspFormsBounded₂) (bg : CuspidalModelComparison) (lf1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (hn : 0 < n) (hc : 0 < c) (s : L2Setting L n c) (U : ∀ w : Pl L, Subgroup (GLv (Fin n) w)) (hU : ∀ w, IsCompactOpenSubgroup₄ (U w))
    (hK : ∀ᶠ w in cofinite, U w = IntegralGLSubgroup w (Fin n)) {h : ArchimedeanGL₄ F n → ℂ} (hh : SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ h) (AT : T4 (mI L n) (ArchimedeanTensorPower b h)) {lam : ℂ}
    (l0 : lam ≠ 0) : {P : Cusp L (Fin n) | Triv c P ∧ (∀ k, s.Eig P (jk b k) (mI F n) h lam) ∧
      ∀ w, Fixes (P.loc w) (U w)}.Finite := by
  obtain ⟨r, r0, hr⟩ := integratedOperator_archimedean_eigenvector b s
  have ih := hh.1.integrable_of_hasCompactSupport (μ := mI F n) hh.2
  let S := (Filter.eventually_cofinite.1 hK).toFinset
  have nS : ∀ w, w ∉ S → U w = IntegralGLSubgroup w (Fin n) := fun w hw => by
    simpa [S] using hw
  let πP := s.π.comp (jp b) (continuous_jp b)
  refine fin_lvl sf smt bg hn hc s AT (mul_ne_zero r0 (pow_ne_zero (m + 1) l0)) S U hU fun P ⟨t, eg, fx⟩ => ⟨t, ?_⟩
  obtain ⟨y, yZ, y0, e1, e2⟩ := core sf bg hn hc s (r := Fin (m + 1)) (fun k => (jk (n := n) b k).range)
    (by rintro k _ ⟨a, rfl⟩; exact jk_snd_eq_one b sf lf1 k a)
    (by rintro k k' h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact commute_jk_of_ne b k k' h x y) (fun k g => exists_jk_decomposition b sf lf1 k g)
    (fun k => {(Op (πP.comp (MonoidHom.mulSingle (fun _ => ArchimedeanGL₄ F n) k) (continuous_mulSingle_archimedeanGL k)) (mI F n) h, lam)})
    (fun k p hp D hD => by
      rw [Set.mem_singleton_iff.1 hp]
      exact comm_op (πP.comp (MonoidHom.mulSingle (fun _ => ArchimedeanGL₄ F n) k) (continuous_mulSingle_archimedeanGL k)) D
        (fun g => hD _ ⟨g, DFunLike.congr_fun (jk_eq_of_isExt b sf lf1 k) g⟩) ih) t
    (fun k => by
      obtain ⟨x, xZ, x0, hx⟩ := eig_rw s (jk_eq_of_isExt b sf lf1 k) ((continuous_jp b).comp (continuous_mulSingle_archimedeanGL k)) (eg k)
      exact ⟨x, xZ, x0, fun p hp => by rw [Set.mem_singleton_iff.1 hp]; exact hx⟩)
    S U (fun _ _ => 1) (fun u _ => by
      obtain ⟨y, y0, hy⟩ := fx u
      exact ⟨y, y0, fun a ha => by simpa using hy a ha⟩) (fun w hw => by
      have := fx w
      rw [nS w hw] at this
      exact this)
  exact ⟨y, yZ, y0, hr h y lam hh fun k => e1 k _ rfl, fun g g1 g2 => by simpa using e2 g g1 g2⟩
def fp (b : BaseChangeDecomposition σ m n T N) : (AutomorphicRepresentationsGL.CP F × Fin (m + 1) ≃ AutomorphicRepresentationsGL.CP L) × (AutomorphicRepresentationsGL.CP F × Fin (m + 1) → Bool) :=
  (b.wI, fun p => decide (b.κ p = RingHom.id ℂ))
theorem fp_κ {b : BaseChangeDecomposition σ m n T N} {b' : BaseChangeDecomposition σ m n T' N'} (h : fp b = fp b') (p) : b.κ p = b'.κ p := by
  have e : decide (b.κ p = RingHom.id ℂ) = decide (b'.κ p = RingHom.id ℂ) := congrFun (congrArg Prod.snd h) p
  have e' := decide_eq_decide.1 e
  rcases (b.κ_spec p).1 with x | x
  · rw [x, e'.1 x]
  · rcases (b'.κ_spec p).1 with y | y
    · rw [e'.2 y, y]
    · rw [x, y]
theorem eI_eq_of_fp_eq {b : BaseChangeDecomposition σ m n T N} {b' : BaseChangeDecomposition σ m n T' N'} (h : fp b = fp b') (y : ArchimedeanGL₄ L n) : eI b y = eI b' y := funext fun k =>
  Prod.ext rfl (funext fun p => by
    have w : b.wI = b'.wI := congrArg Prod.fst h
    show GeneralLinearGroup.map (b.κ (p, k)) (y.2 (b.wI (p, k))) = GeneralLinearGroup.map (b'.κ (p, k)) (y.2 (b'.wI (p, k)))
    rw [fp_κ h, w])
theorem jk_eq_of_fp_eq (sf : Soft L n) (lf1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    {b : BaseChangeDecomposition σ m n T N} {b' : BaseChangeDecomposition σ m n T' N'} (h : fp b = fp b') (k) : jk (n := n) b k = jk b' k := by
  rw [jk_eq_of_isExt b sf lf1, jk_eq_of_isExt b' sf lf1]
  refine MonoidHom.ext fun a => congrArg archimedeanInclusion ((eI b').injective ?_)
  show eI b' ((eI b).symm _) = eI b' ((eI b').symm _)
  rw [← eI_eq_of_fp_eq h, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
end SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness
namespace SimpleTraceFormula.SpectralComparison
open UpperFieldFiniteness
theorem upperField_spectral_finiteness : UpperFieldSpectralFiniteness := fun F L _ _ _ _ _ _ _ σ m n pr fr ord hn c sF s I hc hI h lam U hT l0 hU hK => by
  have sf := soft L n
  have st := smoothedCuspFormsBounded_of_adelicGroupProperties soft
  have bg := cuspidalSpectrumComparison_of_adelicGroupProperties soft st
  have lf1 := (lf soft F L σ m n pr fr ord hn).1
  have hh : IsContinuousCompactSupport₉ h := ⟨(hT.cc (soft F n)).1, (hT.cc (soft F n)).2⟩
  have fin : ∀ d, {P : Cusp L (Fin n) | Triv c P ∧ (∃ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N), fp b = d ∧
      ∀ k, s.Eig P (jk b k) (mI F n) h lam) ∧ ∀ w, Fixes (P.loc w) (U w)}.Finite := fun d => by
    by_cases hd : ∃ (T N : Finset (Pl F)) (b : BaseChangeDecomposition σ m n T N), fp b = d
    · obtain ⟨T, N, b, hb⟩ := hd
      refine (fin_b b sf st bg lf1 hn hc s U hU hK hh ((arch F L σ m n pr fr ord hn h hT).2 T N b) l0).subset ?_
      rintro P ⟨t, ⟨T', N', b', hb', e⟩, fx⟩
      refine ⟨t, fun k => ?_, fx⟩
      rw [jk_eq_of_fp_eq sf lf1 (hb.trans hb'.symm)]
      exact e k
    · refine Set.finite_empty.subset ?_
      rintro P ⟨-, ⟨T', N', b', hb', -⟩, -⟩
      exact (hd ⟨T', N', b', hb'⟩).elim
  refine (Set.finite_iUnion fin).subset ?_
  rintro P ⟨t, ⟨T, N, b, e⟩, fx⟩
  exact Set.mem_iUnion.2 ⟨fp b, t, ⟨T, N, b, rfl, e⟩, fx⟩
end SimpleTraceFormula.SpectralComparison
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
end SimpleTraceFormula.SpectralComparison
namespace SimpleTraceFormula
open SpectralComparison
theorem i1 : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → BaseChangeAndInduction.Glob → BaseChangeAndInduction.LocalExponentBounds → AdelicGroupProperties → SmoothedCuspFormsBounded₂ → CuspidalModelComparison → LF → BaseChangeDescentAtOne → Elem → GeometricSidesAgree → IwahoriDoubleCosetTrace → WeylConeCharacterIndependence → IrreducibleIsotypicUnderFactor → WeakBaseChangeFibres → PrimeCyclicExtensionProperties → I1 :=
  fun a b c _ _ d e f g gc _ _ _ h i => i1_of side auxiliaryStatement_holds pos upperField_spectral_finiteness arch loct_holds₂ (dict e g) (tri gc loct_holds₂ (dict e g) side)
    (separationAndCuspidalExpansion_of_places (dict e g)) spectralComparisonConclusion_holds a b c d e f g h i
end SimpleTraceFormula
end
end
section
open scoped Topology Classical
open MeasureTheory Matrix
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.BaseChangeTraceIdentity₂
open Desc
section alg
variable {G G' : Type} [Group G] [Group G'] (j : G →* G') (θ : G' →* G') (d : ℕ) (γ : G) (J J0 K : Subgroup G)
  (K' : Subgroup G')
def TwistedConjugatesSet : Set G' := {y | ∃ k ∈ K', ∃ v ∈ J0, y = (θ k)⁻¹ * j v * k}
structure TwistedConjugationHypotheses : Prop where
  θj : ∀ x, θ (j x) = j x
  θd : ∀ g, θ^[d] g = g
  fix : ∀ g, θ g = g → ∃ x, j x = g
  inj : Function.Injective j
  cm : ∀ a b, Commute a γ → Commute b γ → Commute a b
  cm' : ∀ a b, Commute a (j γ) → Commute b (j γ) → Commute a b
  cj : ∀ t γ', t⁻¹ * j γ * t = j γ' → ∃ h, γ' = h⁻¹ * γ * h
  jK : ∀ g, j g ∈ K' ↔ g ∈ K
  nK : ∀ k ∈ K, ∀ x ∈ J, k * x * k⁻¹ ∈ J
  rt : ∀ γ ∈ J, ∃ v ∈ J0, v ^ d = γ
  pw : ∀ v ∈ J0, v ^ d ∈ J
  tor : ∀ v v' : G, Commute v v' → (∃ h, h⁻¹ * v * h ∈ J0) → (∃ h, h⁻¹ * v' * h ∈ J0) → v ^ d = v' ^ d → v = v'
variable {j θ d γ J J0 K K'} (D : TwistedConjugationHypotheses j θ d γ J J0 K K')
include D
theorem TwistedConjugationHypotheses.nrm_j (v : G) (k : ℕ) : nrm θ k (j v) = j (v ^ k) := by
  induction k with
  | zero => simp [nrm_zero]
  | succ k ih => rw [nrm_succ, ih, Function.iterate_fixed (D.θj v), pow_succ', map_mul]
theorem TwistedConjugationHypotheses.root {g} (h : g⁻¹ * γ * g ∈ J) : ∃ v, v ^ d = γ ∧ ∃ h, h⁻¹ * v * h ∈ J0 := by
  obtain ⟨v, hv, e⟩ := D.rt _ h
  exact ⟨g * v * g⁻¹, by rw [conj_pow, e]; group, g, by simpa [mul_assoc] using hv⟩
theorem TwistedConjugationHypotheses.l1 {δ t v} (hN : nrm θ d δ = j γ) (e : (θ t)⁻¹ * δ * t = j v) :
    t⁻¹ * j γ * t = j (v ^ d) ∧ ∃ h, v ^ d = h⁻¹ * γ * h := by
  have := nrm_tw θ d t δ
  rw [e, D.nrm_j, D.θd, hN] at this
  exact ⟨this.symm, D.cj _ _ this.symm⟩
theorem red {δ x k : G'} {v} (e : (θ x)⁻¹ * δ * x = (θ k)⁻¹ * j v * k) : (θ (x * k⁻¹))⁻¹ * δ * (x * k⁻¹) = j v := by
  rw [map_mul, map_inv, show (θ x * (θ k)⁻¹)⁻¹ * δ * (x * k⁻¹) = θ k * ((θ x)⁻¹ * δ * x) * k⁻¹ by group, e]; group
theorem TwistedConjugationHypotheses.l0 {δ x} (hN : nrm θ d δ = j γ) (h : (θ x)⁻¹ * δ * x ∈ TwistedConjugatesSet j θ J0 K') : ∃ g, g⁻¹ * γ * g ∈ J := by
  obtain ⟨k, -, v, hv, e⟩ := h
  obtain ⟨-, g, hg⟩ := D.l1 hN (red D e)
  exact ⟨g, hg ▸ D.pw v hv⟩
variable {v : G} (hv : v ^ d = γ) (h0 : ∃ h, h⁻¹ * v * h ∈ J0)
include hv h0
theorem TwistedConjugationHypotheses.uq {g v₁} (h₁ : v₁ ∈ J0) (e : v₁ ^ d = g⁻¹ * γ * g) : g * v₁ * g⁻¹ = v := by
  have p : (g * v₁ * g⁻¹) ^ d = γ := by rw [conj_pow, e]; group
  exact D.tor _ _ (D.cm _ _ (p ▸ Commute.self_pow _ _) (hv ▸ Commute.self_pow _ _)) ⟨g, by simpa [mul_assoc] using h₁⟩ h0
    (p.trans hv.symm)
theorem TwistedConjugationHypotheses.l2 {x} (h : (θ x)⁻¹ * j v * x ∈ TwistedConjugatesSet j θ J0 K') : ∃ g, ∃ k ∈ K', x = j g * k ∧ g⁻¹ * γ * g ∈ J := by
  obtain ⟨k, hk, v₁, h₁, e⟩ := h
  have e := red D e
  obtain ⟨e1, g, hg⟩ := D.l1 ((D.nrm_j v d).trans (by rw [hv])) e
  set t := x * k⁻¹ with ht
  have c1 : Commute (t * (j g)⁻¹) (j γ) := by
    rw [hg, map_mul, map_mul, map_inv] at e1
    calc t * (j g)⁻¹ * j γ = t * ((j g)⁻¹ * j γ * j g) * (j g)⁻¹ := by group
      _ = _ := by rw [← e1]; group
  have c2 := D.cm' _ _ c1 ((hv ▸ Commute.self_pow v d : Commute v γ).map j)
  have e2 : j g * j v₁ * (j g)⁻¹ = j v := by rw [← map_inv, ← map_mul, ← map_mul, D.uq hv h0 h₁ hg]
  obtain ⟨z, hz⟩ := D.fix (t * (j g)⁻¹) (by
    rw [map_mul, map_inv, D.θj]
    calc θ t * (j g)⁻¹ = θ t * j v₁ * (j g)⁻¹ * (j g * j v₁ * (j g)⁻¹)⁻¹ := by group
      _ = j v * (t * (j g)⁻¹) * (j v)⁻¹ := by rw [e2, ← e]; group
      _ = _ := by rw [← c2.eq]; group)
  have c3 : z * γ = γ * z := D.inj (by rw [map_mul, map_mul, hz, c1.eq])
  refine ⟨z * g, k, hk, by rw [map_mul, hz, ht]; group, ?_⟩
  rw [show (z * g)⁻¹ * γ * (z * g) = g⁻¹ * z⁻¹ * (γ * z) * g by group, ← c3,
    show g⁻¹ * z⁻¹ * (z * γ) * g = g⁻¹ * γ * g by group, ← hg]
  exact D.pw _ h₁
omit hv h0 in
theorem TwistedConjugationHypotheses.nk {g k} (hk : k ∈ K) : (g * k)⁻¹ * γ * (g * k) ∈ J ↔ g⁻¹ * γ * g ∈ J :=
  ⟨fun h => by simpa [mul_assoc] using D.nK k hk _ h, fun h => by simpa [mul_assoc] using D.nK _ (K.inv_mem hk) _ h⟩
theorem TwistedConjugationHypotheses.l3 {g k} (hk : k ∈ K') : (θ (j g * k))⁻¹ * j v * (j g * k) ∈ TwistedConjugatesSet j θ J0 K' ↔ g⁻¹ * γ * g ∈ J := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g', k', hk', e, h'⟩ := D.l2 hv h0 h
    have : g'⁻¹ * g ∈ K := (D.jK _).1 (by
      rw [map_mul, map_inv, show (j g')⁻¹ * j g = (j g')⁻¹ * (j g * k) * k⁻¹ by group, e]
      simpa using K'.mul_mem hk' (K'.inv_mem hk))
    simpa using (D.nk (g := g') this).2 h'
  · obtain ⟨v₁, h₁, e⟩ := D.rt _ h
    refine ⟨k, hk, v₁, h₁, ?_⟩
    rw [← D.uq hv h0 h₁ e, map_mul, D.θj, map_mul, map_mul, map_inv]; group
end alg
section meas
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G'] {j : G →* G'} {θ : G' →* G'} {d : ℕ} {γ : G} {J J0 K : Subgroup G} {K' : Subgroup G'}
  (μ : Measure G) [IsTwoSidedHaarMeasure μ] (μ' : Measure G') [IsTwoSidedHaarMeasure μ']
theorem oi (D : TwistedConjugationHypotheses j θ d γ J J0 K K') (ce : Topology.IsClosedEmbedding j) (cθ : Continuous θ) (cJ : SpectralComparison.IsCompactOpenSubgroup₄ J)
    (cK : SpectralComparison.IsCompactOpenSubgroup₄ K) (cK' : SpectralComparison.IsCompactOpenSubgroup₄ K') (oS : IsOpen (TwistedConjugatesSet j θ J0 K')) (pr : IsTwistedConjProperMod (ElementCentralizer γ).subtype id γ) {δ}
    (hN : nrm θ d δ = j γ) (h90 : ∀ v, v ^ d = γ → ∃ k, Commute k (j γ) ∧ δ = (θ k)⁻¹ * j v * k)
    (ν : Measure (ElementCentralizer γ)) [ν.IsHaarMeasure] :
    TwistedOrbitalIntegral₂ (j.comp (ElementCentralizer γ).subtype) ν μ' θ δ ((TwistedConjugatesSet j θ J0 K').indicator fun _ => (μ.real K / μ'.real K' : ℝ)) =
      TwistedOrbitalIntegral₂ (ElementCentralizer γ).subtype ν μ id γ (doubleCosetIndicator₄ J 1) := by
  by_cases hg : ∃ g, g⁻¹ * γ * g ∈ J
  swap
  · have h1 : ∀ x, (θ x)⁻¹ * δ * x ∉ TwistedConjugatesSet j θ J0 K' := fun x h => hg (D.l0 hN h)
    have h2 : ∀ x, x⁻¹ * γ * x ∉ J := fun x h => hg ⟨x, h⟩
    simp [TwistedOrbitalIntegral₂, h1, h2, SpectralComparison.doubleCosetFun_one]
  obtain ⟨v, hv, h0⟩ := D.root hg.choose_spec
  obtain ⟨k, ck, rfl⟩ := h90 v hv
  have mc : ∀ t : ElementCentralizer γ, Commute t.1 γ := fun t => Subgroup.mem_centralizer_singleton_iff.1 t.2
  have cT : IsClosed (ElementCentralizer γ : Set G) := Set.isClosed_centralizer _
  have := LG.sub _ cT
  have := IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (D.cm _ _ (mc x) (mc y))
  have hi' : Topology.IsClosedEmbedding (ElementCentralizer γ).subtype := cT.isClosedEmbedding_subtypeVal
  have hi : Topology.IsClosedEmbedding (j.comp (ElementCentralizer γ).subtype) := ce.comp hi'
  let F' : G' → ℂ := fun x => (TwistedConjugatesSet j θ J0 K').indicator (fun _ => ((μ.real K / μ'.real K' : ℝ) : ℂ)) ((θ x)⁻¹ * j v * x)
  let F : G → ℂ := fun x => doubleCosetIndicator₄ J 1 (x⁻¹ * γ * x)
  have m' : Measurable F' := (measurable_const.indicator oS.measurableSet).comp
    ((cθ.inv.mul continuous_const).mul continuous_id).measurable
  have cF : Continuous F := (SpectralComparison.doubleCoset_locConstCompact cJ 1).1.continuous.comp (by fun_prop)
  have i' : Inv (j.comp (ElementCentralizer γ).subtype) F' := fun t x => by
    have := (D.cm _ _ (hv ▸ Commute.self_pow v d) (mc t)).map j
    simp only [F', MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, D.θj]
    rw [show (j t * θ x)⁻¹ * j v * (j t * x) = (θ x)⁻¹ * (j t)⁻¹ * (j v * j t) * x by group, this.eq]
    congr 1; group
  have i : Inv (ElementCentralizer γ).subtype F := fun t x => by
    simp only [F, Subgroup.subtype_apply]
    rw [show (t * x)⁻¹ * γ * (t * x) = x⁻¹ * (t : G)⁻¹ * (γ * t) * x by group, ← (mc t).eq]
    congr 1; group
  have q1 := ((qt _ _ ν μ' _ hi _ _ ν μ' _ hi).1 (MeasurableEquiv.refl _) (MeasurableEquiv.mulLeft k) 1 1 one_ne_zero
    one_ne_zero (by rw [one_smul]; exact Measure.map_id) (by rw [one_smul]; exact map_mul_left_eq_self μ' k) (fun t x => by
      have := D.cm' _ _ ck ((mc t).map j)
      simp [← mul_assoc, this.eq]) F' m' i').2
  have v' : μ'.real K' ≠ 0 := by exact_mod_cast TensorTestFunction.vol_ne (m := μ') cK'.1 cK'.2
  have q2 := ((qt _ _ ν μ _ hi' _ _ ν μ' _ hi).2.1 (MeasurableEquiv.refl _) j
    ((K' : Set G').indicator fun _ => (μ'.real K')⁻¹) Measure.map_id ce.continuous (fun _ => rfl)
    (measurable_const.indicator cK'.1.measurableSet) (fun x => Set.indicator_nonneg (fun _ _ => by positivity) x)
    ((integrable_indicator_iff cK'.1.measurableSet).2 (integrableOn_const cK'.2.measure_lt_top.ne)) F F' cF.measurable i
    ((qm' _ _ ν μ _ hi').2.2.1 F cF.measurable i ⟨1, fun x => by simp only [F, doubleCosetIndicator₄]; split_ifs <;> simp⟩ (by
      obtain ⟨Q, q, hq⟩ := pr _ cJ.2
      exact ⟨Q, q, fun x hx => hq x (not_not.1 fun z => hx (by simpa [F, SpectralComparison.doubleCosetFun_one] using z))⟩)) m' fun x => by
      by_cases hx : ∃ g, ∃ k ∈ K', x = j g * k
      · obtain ⟨g, k, hk, rfl⟩ := hx
        have : ∀ y, F (g * y) * (((K' : Set G').indicator (fun _ => (μ'.real K')⁻¹) ((j (g * y))⁻¹ * (j g * k)) : ℝ) : ℂ) =
            (K : Set G).indicator (fun _ => F g * ((μ'.real K')⁻¹ : ℝ)) y := fun y => by
          have a : (j (g * y))⁻¹ * (j g * k) ∈ K' ↔ y ∈ K := by
            rw [show (j (g * y))⁻¹ * (j g * k) = (j y)⁻¹ * k by rw [map_mul]; group, K'.mul_mem_cancel_right hk,
              K'.inv_mem_iff, D.jK]
          by_cases hy : y ∈ K
          · rw [Set.indicator_of_mem (a.2 hy), Set.indicator_of_mem hy]
            simp only [F, SpectralComparison.doubleCosetFun_one, Set.indicator_apply, SetLike.mem_coe, D.nk hy, Pi.one_apply]
          · rw [Set.indicator_of_notMem (fun z => hy (a.1 z)), Set.indicator_of_notMem hy]; simp
        rw [← integral_mul_left_eq_self _ g]
        simp only [this]
        rw [integral_indicator_const _ cK.1.measurableSet]
        simp only [F, F', SpectralComparison.doubleCosetFun_one, Set.indicator_apply, SetLike.mem_coe, D.l3 hv h0 hk]
        split_ifs <;> simp [div_eq_mul_inv]
      · have : ∀ g, (j g)⁻¹ * x ∉ K' := fun g z => hx ⟨g, _, z, by group⟩
        simp only [F']
        rw [Set.indicator_of_notMem fun z => hx ((D.l2 hv h0 z).imp fun g ⟨k, a, b, _⟩ => ⟨k, a, b⟩)]
        simp [this]).2
  rw [integral_indicator_const _ cK'.1.measurableSet, smul_eq_mul, mul_inv_cancel₀ v'] at q2
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul] at q1 q2
  refine .trans ?_ (q1.trans q2)
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [F', mul_assoc]
theorem locallyConstant_compactSupport_indicator₂ (cj : Continuous j) (cθ : Continuous θ) (c0 : IsCompact (J0 : Set G)) (c3 : IsCompact (K' : Set G'))
    (oS : IsOpen (TwistedConjugatesSet j θ J0 K')) (r : ℂ) : IsLocallyConstantCompactSupport₂ ((TwistedConjugatesSet j θ J0 K').indicator fun _ => r) := by
  have cS : IsCompact (TwistedConjugatesSet j θ J0 K') := by
    convert (c3.prod c0).image (f := fun p => (θ p.1)⁻¹ * j p.2 * p.1) (by fun_prop) using 1
    ext y
    exact ⟨fun ⟨k, a, v, b, c⟩ => ⟨(k, v), ⟨a, b⟩, c.symm⟩, fun ⟨p, a, c⟩ => ⟨_, a.1, _, a.2, c.symm⟩⟩
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_,
    HasCompactSupport.intro cS fun x hx => Set.indicator_of_notMem hx _⟩
  by_cases h : x ∈ TwistedConjugatesSet j θ J0 K'
  · filter_upwards [oS.mem_nhds h] with y hy
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hy]
  · filter_upwards [cS.isClosed.isOpen_compl.mem_nhds h] with y hy
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hy]
end meas
theorem charpoly_eq_of_conj_map {A B : Type} [Field A] [Field B] {n : ℕ} (ι : A →+* B) (t : GL (Fin n) B) (γ γ' : GL (Fin n) A)
    (h : t⁻¹ * GeneralLinearGroup.map ι γ * t = GeneralLinearGroup.map ι γ') : γ'.val.charpoly = γ.val.charpoly := by
  refine Polynomial.map_injective ι ι.injective ?_
  rw [← charpoly_map, ← charpoly_map]
  have h2 : γ'.val.map ι = (t⁻¹).val * γ.val.map ι * t.val := (congrArg Units.val h).symm
  rw [h2, charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
end SimpleTraceFormula.BaseChangeTraceIdentity₂
namespace SimpleTraceFormula
open BaseChangeTraceIdentity₂ Desc
theorem descAsm : DescAsm := by
  intro F L _ _ _ _ u w d e n μ μ' hn hd hμ hμ' J J0 K K' J' o1 c1 c0 o2 c2 o3 c3 jK _ _ nK rt pw tor oS
  have : BorelSpace (GLv (Fin n) u) := ⟨rfl⟩
  have : BorelSpace (GLv (Fin n) w) := ⟨rfl⟩
  have : LG (GLv (Fin n) u) := locallyCompactGroup_generalLinear
  have : LG (GLv (Fin n) w) := locallyCompactGroup_generalLinear
  have := isTwoSidedHaarMeasure_generalLinear μ
  have := isTwoSidedHaarMeasure_generalLinear μ'
  obtain ⟨ce, tp⟩ := localTwistedProperness_holds F L u w d e n μ μ' hn hd hμ hμ'
  refine ⟨_, locallyConstant_compactSupport_indicator₂ ce.continuous (θ_cont e) c0 c3 oS (μ.real K / μ'.real K' : ℝ), fun γ hγ => ?_⟩
  have cz := fun {G : Type} [Group G] {a g : G} (h : Commute a g) => Subgroup.mem_centralizer_singleton_iff.2 h.eq
  have D : TwistedConjugationHypotheses (e.j n) (e.θ n) d γ J J0 K K' := ⟨θ_j e, θ_d e, fix_j e, ce.injective,
    fun a b x y => SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn hγ a (cz x) b (cz y), fun a b x y => SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn (sep_j e hγ) a (cz x) b (cz y),
    fun t γ' h => by
      obtain ⟨c, hc⟩ := isConj_iff.1 (SupercuspidalOrbitalVanishing.isConj hn hγ (charpoly_eq_of_conj_map e.ι t γ γ' h))
      exact ⟨c⁻¹, by rw [← hc, inv_inv]⟩, jK, nK, rt, pw, tor⟩
  have cv : ∀ v, v ^ d = γ → Commute (e.j n v) (e.j n γ) ∧ nrm (e.θ n) d (e.j n v) = e.j n γ := fun v hv =>
    ⟨(hv ▸ Commute.self_pow v d : Commute v γ).map _, by rw [D.nrm_j, hv]⟩
  refine ⟨fun δ hc hN ν hν => ?_, fun ⟨g, hg⟩ => ?_⟩
  · rw [one_mul]
    exact oi μ μ' D ce (θ_cont e) ⟨o1, c1⟩ ⟨o2, c2⟩ ⟨o3, c3⟩ oS ((conjugationProperFinitePlace_holds F u n hn).1 γ hγ).1 hN
      (fun v hv => (tp γ hγ _ (cv v hv).1 (cv v hv).2).2.2 δ hc hN) ν
  · obtain ⟨v, hv, -⟩ := D.root (g := g) (not_not.1 fun z => hg (by simpa [SpectralComparison.doubleCosetFun_one] using z))
    exact ⟨_, cv v hv⟩
end SimpleTraceFormula
end
end
section
open Matrix Filter Topology Metric
open scoped Matrix.Norms.Elementwise
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
open SimpleTraceFormula.Desc in
theorem SimpleTraceFormula.desc1 : SimpleTraceFormula.BaseChangeDescentAtOne := fun F L _ _ _ _ u w d e n μ μ' hn hd _ _ U hU => by
  have : CharZero (Fv F u) := charZero_of_injective_algebraMap (algebraMap F (Fv F u)).injective
  have hdF : ((d : ℕ) : Fv F u) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  set D := ‖((d : ℕ) : Fv F u)‖ with hDdef
  have hD : 0 < D := norm_pos_iff.2 hdF
  have hD1 : D ≤ 1 := dle d
  have hDL : ‖((d : ℕ) : Fv L w)‖ = D ^ d := by rw [← map_natCast e.ι, e.nι]
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one (Fv F u)
  obtain ⟨ε, hε, hBU⟩ := glNormBall_subset_of_mem_nhds hU
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hπ1
  set c0 : Fv F u := ((d : ℕ) : Fv F u) ^ 3 * π ^ (N + 1)
  set ρ0 := ‖c0‖ with hρ0
  have hρ0e : ρ0 = D ^ 3 * ‖π‖ ^ (N + 1) := by rw [hρ0, norm_mul, norm_pow, norm_pow]
  have hp1 : ‖π‖ ^ (N + 1) < 1 := pow_lt_one₀ hπ0.le hπ1 (by omega)
  have hp0 : 0 < ‖π‖ ^ (N + 1) := pow_pos hπ0 _
  have h0 : 0 < ρ0 := by rw [hρ0e]; positivity
  have hlt : ρ0 < D ^ 2 := by
    rw [hρ0e]; calc D ^ 3 * ‖π‖ ^ (N + 1) < D ^ 3 * 1 := mul_lt_mul_of_pos_left hp1 (by positivity)
      _ ≤ D ^ 2 := by nlinarith [pow_pos hD 2]
  have hρD : ρ0 < D := hlt.trans_le (by nlinarith)
  have h1 : ρ0 < 1 := hρD.trans_le hD1
  have hc1 : ‖c0‖ ≤ 1 := h1.le
  have hc0 : c0 ≠ 0 := norm_pos_iff.1 h0
  have hcd : ‖c0 / ((d : ℕ) : Fv F u)‖ < 1 := by rw [norm_div]; exact (div_lt_one hD).2 hρD
  have hDρ0 : 0 ≤ D * ρ0 := by positivity
  have hDρ1 : D * ρ0 < 1 := by nlinarith
  have hDρε : D * ρ0 < ε := by
    calc D * ρ0 ≤ ρ0 := mul_le_of_le_one_left h0.le hD1
      _ ≤ ‖π‖ ^ (N + 1) := by rw [hρ0e]; exact mul_le_of_le_one_left hp0.le (pow_le_one₀ hD.le hD1)
      _ ≤ ‖π‖ ^ N := pow_le_pow_of_le_one hπ0.le hπ1.le (by omega)
      _ < ε := hN
  have hO : ρ0 ^ d < ‖((d : ℕ) : Fv L w)‖ ^ 2 := by
    rw [hDL, ← pow_mul, mul_comm, pow_mul]
    exact pow_lt_pow_left₀ hlt h0.le hd.ne'
  obtain ⟨φ, hφ, hM⟩ := SimpleTraceFormula.descAsm F L u w d e n μ μ' hn hd ‹_› ‹_›
    (GLNormBall (K := Fv F u) (n := n) (D * ρ0) hDρ0 hDρ1.le) (GLNormBall (K := Fv F u) (n := n) ρ0 h0.le h1.le)
    (GLNormBall (K := Fv F u) (n := n) 1 zero_le_one le_rfl) (GLNormBall (K := Fv L w) (n := n) 1 zero_le_one le_rfl)
    (GLNormBall (K := Fv L w) (n := n) ((D * ρ0) ^ d) (pow_nonneg hDρ0 d) (pow_le_one₀ hDρ0 hDρ1.le))
    (isOpen_glNormBall (by positivity)) isCompact_glNormBall isCompact_glNormBall (isOpen_glNormBall one_pos) isCompact_glNormBall (isOpen_glNormBall one_pos) isCompact_glNormBall
    (fun g => j_Bl' e hd zero_le_one le_rfl (one_pow d).symm _ _ g) (fun g => baseChange_mem_glNormBall_iff e hd hDρ0 hDρ1.le g)
    (fun k hk x hx => conj_mem_glNormBall hk hx) (fun k hk x hx => conj_mem_glNormBall hk hx)
    (fun γ hγ => by
      obtain ⟨v, hv, hvd⟩ := gl_root hd hdF h0.le hρD hγ.1
      exact ⟨v, mem_glNormBall_of_norm_sub_one_le h1 hv, hvd⟩)
    (fun v hv => mem_glNormBall_of_norm_sub_one_le hDρ1 (by rw [Units.val_pow_eq_pow_val]; exact pow_ball hd h0.le hρD.le hv.1))
    (fun v v' hvv hv hv' hp => gl_tors hdF hc0 hc1 hcd hvv hv hv' hp)
    (S_open e hd h0 h1 hO)
  exact ⟨_, φ, isOpen_glNormBall (by positivity), isCompact_glNormBall, fun g hg => hBU _ _ _ hDρε hg, hφ, hM⟩
end
end
section
namespace SimpleTraceFormula
theorem twistedKernelTraceFormula_holds : TwistedKernelTraceFormula := twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds
theorem smoothedCuspFormsBounded₂_holds : SmoothedCuspFormsBounded₂ := smoothedCuspFormsBounded_of_adelicGroupProperties soft
theorem cuspidalModelComparison_holds : CuspidalModelComparison := cuspidalSpectrumComparison_of_adelicGroupProperties soft smoothedCuspFormsBounded₂_holds
theorem AP_holds : AdelicToriProperties := ap soft conjugationProperFinitePlace_holds
theorem local_field_facts_hold : LF := lf soft
theorem iwahoriDoubleCosetTrace_holds : IwahoriDoubleCosetTrace := iwahoriDoubleCosetTrace_of_smoothOperatorCalculus operatorDatum
theorem Elem_holds : Elem := elem localTwistedProperness_holds
theorem unitFundamentalLemma_holds : UnitFundamentalLemma := unit soft AP_holds local_field_facts_hold localTwistedProperness_holds
theorem geometricComparison_holds : GeometricSidesAgree := gc soft AP_holds local_field_facts_hold localTwistedProperness_holds unitFundamentalLemma_holds
theorem supercuspidalGlobalises_holds : SupercuspidalGlobalises := glob soft smoothedCuspFormsBounded₂_holds cuspidalModelComparison_holds supercuspidalCoefficients_holds
theorem supercuspidalGlobalisation_holds₄ : BaseChangeAndInduction.SupercuspidalGlobalisation := supercuspidalGlobalisation_of_globalises supercuspidalGlobalises_holds
theorem I1_of (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) : I1 :=
  i1 smo gl ex soft smoothedCuspFormsBounded₂_holds cuspidalModelComparison_holds local_field_facts_hold desc1 Elem_holds geometricComparison_holds iwahoriDoubleCosetTrace_holds cone res (fib px smo gl) eta
end SimpleTraceFormula
end
