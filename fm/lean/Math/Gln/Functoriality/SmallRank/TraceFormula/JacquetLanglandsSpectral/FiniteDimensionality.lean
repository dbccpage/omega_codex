import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.AdmissibleSemisimple
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Topology NumberField
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure Op LC AdelicUnipotentRadicals HasTr IsLocallyConstantCompactSupport₂ BiInv cv adj)
open AutomorphicRepresentationsGL (RP jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace CompactOperatorEigenspace
variable {F : Type} [Field F] [NumberField F]

theorem zero_pair : IsPair (fun b => fG (0 : ℝ × ℝ → ℂ) b) :=
  ⟨0, ⟨continuous_const, HasCompactSupport.zero⟩, fun _ => rfl⟩

theorem ex_eps (hM : MassConvolution) (m : CompatibleHaarMeasures F) : ∃ ε : RP F → Bool → RealGL2 → ℂ, Eps ε := by
  have h := fun w => (hM (m.mw w) (m.hw w).1 (m.κ w) (m.hw w).2.2 _ _ zero_pair zero_pair).2.2.2
  choose ε hε using h
  exact ⟨ε, hε⟩

theorem mass_sq (hAB : AbelMultiplicativity) (hS : RealGL2BasicProperties) {μ : Measure RealGL2} (hμ : μ.IsHaarMeasure) {κ : ℝ} (hκ : 0 < κ) (hP : Pol μ κ)
    {ε : Bool → RealGL2 → ℂ} (h : SmP ε) (h0 : ∫ s, mass (ε false) s ≠ 0) : ∫ s, mt κ (sq μ ε) s ≠ 0 := by
  have T := CuspidalKernelTraces.isPair_hasWeightType hS (CuspidalKernelTraces.isPair_of_smoothPair₂ hS h) false
  have e := (hAB μ hμ κ hP false _ _ T T).2.2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  simp only [mt, sq]
  rw [integral_const_mul, e]
  exact mul_ne_zero (div_ne_zero hk hpi) (mul_ne_zero (mul_ne_zero (div_ne_zero hk hpi) h0) h0)

theorem biInvariant_levelIdempotent {mf : Measure (FiniteAdelicGL2 F)} {K : Subgroup (FiniteAdelicGL2 F)} : BiInv K (eK mf K) := fun k hk x => by
  simp [eK, QuaternionSpectralTraces.doubleCosetFunction_one_eq_indicator, Set.indicator, K.mul_mem_cancel_left hk, K.mul_mem_cancel_right hk]

section core
variable [IsTotallyReal F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ] {D : Set (AdelicGL2₂ F)}
  (hD : IsFundamentalDomain (ΓA F) D m.μ) [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)]
  (hc : ∀ w : RP F, Continuous (jR (ι := Fin 2) w)) {ε : RP F → Bool → RealGL2 → ℂ} (hε : Eps ε)
  {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K) {P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E}
  (hP : IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P)

include hc hε hK hP in
theorem sh_props (hV : CuspidalHolomorphicVectors) : ∀ φ ∈ HolomorphicFormsOfLevel K, Hol φ ∧ (∀ k ∈ K, ∀ g, φ (g * iF F k) = φ g) ∧
    φ ∈ LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) :=
  (hV F m D hD hc ε K P hε hK hP).2.2.1

include hc hε hK hP in
theorem sh_eig (hV : CuspidalHolomorphicVectors) (hPC : PairConvolutionClosed) (hS : RealGL2BasicProperties) [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] (φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2))
    (hφ : φ.1 ∈ HolomorphicFormsOfLevel K) :
    (P * Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (eK m.mf K))) (EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) φ) =
      (∏ w, ∫ s, mt (m.κ w) (sq (m.mw w) (ε w)) s) • EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) φ := by
  have hpr := sh_props m hD hc hε hK hP hV φ.1 hφ
  obtain ⟨hPx, -, h4⟩ := (hV F m D hD hc ε K P hε hK hP).2.2.2 φ hφ
  have hpair : ∀ w, IsPair (sq (m.mw w) (ε w)) := fun w => by
    have p := CuspidalKernelTraces.isPair_of_smoothPair₂ hS (hε w).1
    exact hPC _ (m.hw w).1 _ _ p p
  obtain ⟨ψ, -, hψe, hop⟩ := h4 (fun w => sq (m.mw w) (ε w)) (eK m.mf K) hpair (CuspidalKernelTraces.locallyConstantCompactSupport_normalizedIndicator _ hK.1 hK.2) biInvariant_levelIdempotent
  have : ψ = φ := Subtype.ext (funext fun y => by
    rw [hψe]
    have e : ∀ h, eK m.mf K h * φ.1 (y * iF F h) = eK m.mf K h * φ.1 y := fun h => by
      by_cases hh : eK m.mf K h = 0
      · simp [hh]
      · rw [hpr.2.1 h (QuaternionSpectralTraces.mem_of_normalizedIndicator_ne_zero h hh) y]
    simp only [e]
    rw [integral_mul_const, QuaternionSpectralTraces.integral_normalizedIndicator hK, one_mul])
  subst this
  show P (Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (eK m.mf K)) (EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) ψ)) = _
  rw [hop, map_smul, hPx]

include hc hε hK hP in
theorem fd_core (hV : CuspidalHolomorphicVectors) (hPC : PairConvolutionClosed) (hAB : AbelMultiplicativity) (hS : RealGL2BasicProperties) [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf]
    (hcomp : IsCompactOperator (Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (eK m.mf K)))) :
    FiniteDimensional ℂ (HolomorphicFormsOfLevel K) := by
  set T := Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (tn (fun w => sq (m.mw w) (ε w) true) (eK m.mf K)) with hT
  set c : ℂ := ∏ w, ∫ s, mt (m.κ w) (sq (m.mw w) (ε w)) s with hcdef
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ =>
    mass_sq hAB hS (m.hw w).1 (m.hw w).2.1 (m.hw w).2.2 (hε w).1 (hε w).2.2
  have hcP : IsCompactOperator (P * T) := hcomp.clm_comp P
  have hfd := ContinuousLinearMap.finite_dimensional_eigenspace hcP c hc0
  have hle : HolomorphicFormsOfLevel K ≤ LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := fun φ h => (sh_props m hD hc hε hK hP hV φ h).2.2
  let L : HolomorphicFormsOfLevel K →ₗ[ℂ] Module.End.eigenspace (P * T : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E).toLinearMap c :=
    LinearMap.codRestrict _ ((EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD)) ∘ₗ Submodule.inclusion hle) fun φ =>
      Module.End.mem_eigenspace_iff.2 (sh_eig m hD hc hε hK hP hV hPC hS (Submodule.inclusion hle φ) φ.2)
  refine FiniteDimensional.of_injective L fun a b h => ?_
  have h1 := congrArg Subtype.val h
  exact Submodule.inclusion_injective hle (EisensteinContinuation.N.hilbertEmbedding_injective _ hD h1)
end core
end CompactOperatorEigenspace

open CompactOperatorEigenspace in
theorem CompactOperatorEigenspace.holomorphicForms_finiteDimensional_of (hV : CuspidalHolomorphicVectors) (hSm : TensorSmoothing) (hM : MassConvolution) (hPC : PairConvolutionClosed) (hAB : AbelMultiplicativity) (hS : RealGL2BasicProperties) (h0 : ProductGroupSeparation) (hX : CompatibleMeasuresExist)
    (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hT : SimpleTraceFormula.AdelicGroupProperties) : HolomorphicFormsFiniteDimensional := by
  intro F _ _ _ K hK
  have s := hT F 2
  have : LG (AdelicGL2₂ F) := s.lgA
  have : LG (FiniteAdelicGL2 F) := s.lgF
  have : Countable (ΓA F) := s.cnt _
  have : LG RealGL2 := hS.1
  obtain ⟨m, -⟩ := hX F Measure.haar inferInstance
  have : IsTwoSidedHaarMeasure m.μ := s.uhA _ m.hμ
  have : IsTwoSidedHaarMeasure m.mf := s.uhF _ m.hf
  have : ∀ w, IsTwoSidedHaarMeasure (m.mw w) := fun w => hS.2.1 _ (m.hw w).1
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨D, hD⟩, hfin⟩ := s.fd two_pos _ hl m.μ m.hμ
  have hfinD := hfin D hD
  obtain ⟨ε, hε⟩ := ex_eps hM m
  obtain ⟨P, hP⟩ := (h0 _ _ _ (CuspidalKernelTraces.realCenterHom F) (CuspidalKernelTraces.realCenterHom F) (LC (AdelicUnipotentRadicals F 2) hD) (LC (AdelicUnipotentRadicals F 2) hD) (CuspidalKernelTraces.continuous_jz F) (CuspidalKernelTraces.continuous_jz F)).1
  rw [CuspidalKernelTraces.range_centerHom_eq_range_realCenter] at hP
  have hadm := hA (AdelicGL2₂ F) (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) hD hfinD (s.disc two_pos _ hl)
  have hsm : ∀ w, AutomorphicRepresentationsGL.SmoothG (ε w true) ∧ HasCompactSupport (ε w true) ∧ IsContinuousCompactSupport₈ (ε w true) := fun w =>
    have cc := CuspidalKernelTraces.pair_cc hS (CuspidalKernelTraces.isPair_of_smoothPair₂ hS (hε w).1) true
    ⟨(hS.2.2.2.2.1 _ (hε w).1).2 true, cc.2, cc⟩
  have hcomp := hadm.2.2.2.2.2.2 _ (hSm F m D hD (fun w => ε w true) (fun w => ε w true) (eK m.mf K) hsm
    (CuspidalKernelTraces.locallyConstantCompactSupport_normalizedIndicator _ hK.1 hK.2))
  exact fd_core m hD (fun w => LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) hε hK hP hV hPC hAB hS hcomp
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Topology NumberField
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure Op LC AdelicUnipotentRadicals HasTr IsLocallyConstantCompactSupport₂ BiInv cv adj)
open AutomorphicRepresentationsGL (RP jR rationalToAdelicGL₄)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands
namespace CompactOperatorEigenspace
open QuaternionJacquetLanglands.UnitarySmoothSemisimple
variable {F : Type} [Field F] [NumberField F]

theorem holomorphicForms_antitone {K K' : Subgroup (FiniteAdelicGL2 F)} (h : K' ≤ K) : HolomorphicFormsOfLevel K ≤ HolomorphicFormsOfLevel K' :=
  Submodule.span_mono fun _ hφ => ⟨hφ.1, fun k hk g => hφ.2 k (h hk) g⟩

theorem realPlaceInclusion_comm_finiteInclusion (w : RP F) (h : RealGL2) (g : FiniteAdelicGL2 F) : jR w h * iF F g = iF F g * jR w h :=
  Prod.ext (by simp [iF, jR]) (by simp [iF, jR])

theorem lieDerivative_rightTranslate (w : RP F) (X) (φ : AdelicGL2₂ F → ℂ) (g : FiniteAdelicGL2 F) (x : AdelicGL2₂ F) :
    AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X (SymplecticTransfer.rt (iF F g) φ) x = AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X φ (x * iF F g) := by
  unfold AutomorphicRepresentationsGL.lieDerivativeAlong
  congr 1
  funext t
  show φ (x * jR w _ * iF F g) = _
  rw [mul_assoc, realPlaceInclusion_comm_finiteInclusion, ← mul_assoc]

theorem dS_rt_iF_apply (w : RP F) (e : ℂ) (φ : AdelicGL2₂ F → ℂ) (g : FiniteAdelicGL2 F) (x : AdelicGL2₂ F) :
    dS (jR w) e (SymplecticTransfer.rt (iF F g) φ) x = dS (jR w) e φ (x * iF F g) := by
  simp only [dS, lieDerivative_rightTranslate]

theorem holomorphic_rightTranslate {φ : AdelicGL2₂ F → ℂ} (h : Hol φ) (g : FiniteAdelicGL2 F) : Hol (SymplecticTransfer.rt (iF F g) φ) where
  cont := h.cont.comp (continuous_mul_const _)
  inv γ x := by
    show φ (rationalToAdelicGL₄ F _ γ * x * iF F g) = φ (x * iF F g)
    rw [mul_assoc, h.inv]
  cen s x := by
    show φ (zI s * x * iF F g) = φ (x * iF F g)
    rw [mul_assoc, h.cen]
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun x => hC _⟩
  cusp U hU ν E q x := by
    simpa only [SymplecticTransfer.rt, mul_assoc] using h.cusp U hU ν E q (x * iF F g)
  wt w x θ := by
    show φ (x * jR w (rot θ) * iF F g) = _ * φ (x * iF F g)
    rw [mul_assoc, realPlaceInclusion_comm_finiteInclusion, ← mul_assoc, h.wt]
  sm w x := by
    have e : (fun y => SymplecticTransfer.rt (iF F g) φ (x * jR w y)) = fun y => φ (x * iF F g * jR w y) := funext fun y => by
      show φ (x * jR w y * iF F g) = _
      rw [mul_assoc, realPlaceInclusion_comm_finiteInclusion, ← mul_assoc]
    rw [e]
    exact h.sm w _
  hol w := funext fun x => by
    rw [dS_rt_iF_apply, h.hol w]
    rfl

theorem rightTranslate_mem_holomorphicForms_conj {K : Subgroup (FiniteAdelicGL2 F)} {φ : AdelicGL2₂ F → ℂ} (hφ : φ ∈ HolomorphicFormsOfLevel K) (g : FiniteAdelicGL2 F) :
    SymplecticTransfer.rt (iF F g) φ ∈ HolomorphicFormsOfLevel (K.comap (MulAut.conj g⁻¹).toMonoidHom) := by
  have : (HolomorphicFormsOfLevel K).map (QuaternionInnerProduct.rtL (iF F g)) ≤ HolomorphicFormsOfLevel (K.comap (MulAut.conj g⁻¹).toMonoidHom) := by
    refine (Submodule.map_span_le _ _ _).2 fun ψ hψ => Submodule.subset_span ⟨holomorphic_rightTranslate hψ.1 g, fun k hk x => ?_⟩
    have hk' : g⁻¹ * k * g ∈ K := by simpa [MulAut.conj_apply] using hk
    show ψ (x * iF F k * iF F g) = ψ (x * iF F g)
    rw [← hψ.2 _ hk' (x * iF F g), mul_assoc, mul_assoc, ← map_mul, ← map_mul]
    congr 3
    group
  exact this ⟨φ, hφ, rfl⟩

theorem mem_holomorphicForms_iff_exists_open {φ : AdelicGL2₂ F → ℂ} : φ ∈ SHa F ↔ ∃ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ φ ∈ HolomorphicFormsOfLevel K := by
  constructor
  · intro hf
    let T : Submodule ℂ (AdelicGL2₂ F → ℂ) :=
      { carrier := {f | ∃ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ f ∈ HolomorphicFormsOfLevel K}
        add_mem' := fun ⟨K, a, b⟩ ⟨K', a', b'⟩ => ⟨K ⊓ K', a.inter a',
          Submodule.add_mem _ (holomorphicForms_antitone inf_le_left b) (holomorphicForms_antitone inf_le_right b')⟩
        zero_mem' := ⟨⊤, isOpen_univ, Submodule.zero_mem _⟩
        smul_mem' := fun c f ⟨K, a, b⟩ => ⟨K, a, Submodule.smul_mem _ c b⟩ }
    have : SHa F ≤ T := iSup₂_le fun K hK f hf => ⟨K, hK, hf⟩
    exact this hf
  · rintro ⟨K, hK, hf⟩
    exact (le_iSup₂ (f := fun (K : Subgroup (FiniteAdelicGL2 F)) (_ : K ∈ {K : Subgroup (FiniteAdelicGL2 F) | IsOpen (K : Set (FiniteAdelicGL2 F))}) => HolomorphicFormsOfLevel K) K hK) hf

theorem mem_holomorphicForms_iff_exists_compactOpen {φ : AdelicGL2₂ F → ℂ} : φ ∈ SHa F ↔ ∃ K, IsCompactOpenSubgroup K ∧ φ ∈ HolomorphicFormsOfLevel K := by
  rw [mem_holomorphicForms_iff_exists_open]
  constructor
  · rintro ⟨K, hK, h⟩
    obtain ⟨J, hle, a, b⟩ := FixedVectorFiniteness.exJ K hK
    exact ⟨J, ⟨a, b⟩, holomorphicForms_antitone hle h⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK.1, h⟩

theorem stable_holomorphicForms : Stab (SHa F) := fun g φ hφ => by
  obtain ⟨K, hK, h⟩ := mem_holomorphicForms_iff_exists_open.1 hφ
  refine mem_holomorphicForms_iff_exists_open.2 ⟨_, ?_, rightTranslate_mem_holomorphicForms_conj h g⟩
  have : ((K.comap (MulAut.conj g⁻¹).toMonoidHom : Subgroup (FiniteAdelicGL2 F)) : Set (FiniteAdelicGL2 F)) = (fun x => g⁻¹ * x * g) ⁻¹' K := by
    ext x; simp [MulAut.conj_apply]
  rw [this]
  exact hK.preimage (by fun_prop)

theorem rightTranslate_eq_of_mem_level {K : Subgroup (FiniteAdelicGL2 F)} {φ : AdelicGL2₂ F → ℂ} (h : φ ∈ HolomorphicFormsOfLevel K) : ∀ k ∈ K, SymplecticTransfer.rt (iF F k) φ = φ := by
  refine Submodule.span_induction (p := fun φ _ => ∀ k ∈ K, SymplecticTransfer.rt (iF F k) φ = φ) ?_ ?_ ?_ ?_ h
  · exact fun ψ hψ k hk => funext fun g => hψ.2 k hk g
  · exact fun _ _ => rfl
  · exact fun a b _ _ ha hb k hk => funext fun g => by
      show a _ + b _ = a g + b g
      exact congrArg₂ (· + ·) (congrFun (ha k hk) g) (congrFun (hb k hk) g)
  · exact fun c a _ ha k hk => funext fun g => by
      show c • a _ = c • a g
      exact congrArg (c • ·) (congrFun (ha k hk) g)

def AllHol (F : Type) [Field F] [NumberField F] : Prop := ∀ K : Subgroup (FiniteAdelicGL2 F), IsCompactOpenSubgroup K → ∀ φ ∈ HolomorphicFormsOfLevel K, Hol φ

theorem mem_holomorphicForms_level_iff (hH : AllHol F) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) {φ : AdelicGL2₂ F → ℂ} :
    φ ∈ HolomorphicFormsOfLevel K ↔ φ ∈ SHa F ∧ ∀ k ∈ K, SymplecticTransfer.rt (iF F k) φ = φ :=
  ⟨fun h => ⟨mem_holomorphicForms_iff_exists_open.2 ⟨K, hK, h⟩, rightTranslate_eq_of_mem_level h⟩, fun ⟨h, hf⟩ => by
    obtain ⟨J, hJ, hj⟩ := mem_holomorphicForms_iff_exists_compactOpen.1 h
    exact Submodule.subset_span ⟨hH J hJ φ hj, fun k hk g => congrFun (hf k hk) g⟩⟩

def rG (A : Submodule ℂ (AdelicGL2₂ F → ℂ)) (hA : Stab A) : Representation ℂ (FiniteAdelicGL2 F) A where
  toFun g := (QuaternionInnerProduct.rtL (iF F g)).restrict (hA g)
  map_one' := by
    ext f x
    show f.1 (x * iF F 1) = f.1 x
    rw [map_one, mul_one]
  map_mul' g h := by
    ext f x
    show f.1 (x * iF F (g * h)) = f.1 (x * iF F g * iF F h)
    rw [map_mul, mul_assoc]

section fx
variable (hH : AllHol F) (hfd : ∀ K : Subgroup (FiniteAdelicGL2 F), IsCompactOpenSubgroup K → FiniteDimensional ℂ (HolomorphicFormsOfLevel K))
  {A : Submodule ℂ (AdelicGL2₂ F → ℂ)} (hle : A ≤ SHa F) (hA : Stab A)
include hH hle in
theorem mem_holomorphicForms_of_fixed {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) {x : A} (hx : x ∈ SubgroupFixedVectors₃ (rG A hA) K) : x.1 ∈ HolomorphicFormsOfLevel K :=
  (mem_holomorphicForms_level_iff hH hK).2 ⟨hle x.2, fun k hk => congrArg Subtype.val (hx k hk)⟩
include hH hfd hle in
theorem finiteDimensional_fixedVectors_level {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K) : FiniteDimensional ℂ (SubgroupFixedVectors₃ (rG A hA) K) := by
  have := hfd K hK
  let L : SubgroupFixedVectors₃ (rG A hA) K →ₗ[ℂ] HolomorphicFormsOfLevel K :=
    LinearMap.codRestrict _ (A.subtype.comp (SubgroupFixedVectors₃ (rG A hA) K).subtype) fun x => mem_holomorphicForms_of_fixed hH hle hA hK.1 x.2
  exact FiniteDimensional.of_injective L fun a b h =>
    Subtype.ext (Subtype.ext (show a.1.1 = b.1.1 from congrArg (fun z : HolomorphicFormsOfLevel K => z.1) h))
end fx
end CompactOperatorEigenspace
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Topology NumberField
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure Op LC AdelicUnipotentRadicals HasTr IsLocallyConstantCompactSupport₂ BiInv cv adj)
open AutomorphicRepresentationsGL (RP jR rationalToAdelicGL₄)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands
namespace CompactOperatorEigenspace
open QuaternionJacquetLanglands.UnitarySmoothSemisimple
variable {F : Type} [Field F] [NumberField F]

abbrev pS (F : Type) [Field F] [NumberField F] : Representation ℂ (FiniteAdelicGL2 F) (SHa F) := rG (SHa F) stable_holomorphicForms

section ip
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : SHa F →ₗ[ℂ] E)
def ipJ : SHa F →ₗ⋆[ℂ] SHa F →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => ⟪J x, J y⟫_ℂ)
    (fun a b c => by simp [inner_add_left]) (fun c a b => by simp [inner_smul_left, mul_comm])
    (fun a b c => by simp [inner_add_right]) (fun c a b => by simp [inner_smul_right])
theorem pullbackInner_apply (x y : SHa F) : ipJ J x y = ⟪J x, J y⟫_ℂ := rfl
theorem pullbackInner_self_pos (hJ : Function.Injective J) (x : SHa F) (h : x ≠ 0) : 0 < (ipJ J x x).re := by
  have : J x ≠ 0 := fun e => h (hJ (e.trans (map_zero J).symm))
  have e : (⟪J x, J x⟫_ℂ).re = ‖J x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [pullbackInner_apply, e]
  exact pow_pos (norm_pos_iff.2 this) 2
theorem pullbackInner_conj_symm (x y : SHa F) : ipJ J y x = conj (ipJ J x y) := by
  simp only [pullbackInner_apply, inner_conj_symm]
theorem pullbackInner_invariant (U : FiniteAdelicGL2 F → E ≃ₗᵢ[ℂ] E) (hU : ∀ g x, J (pS F g x) = U g (J x)) (g : FiniteAdelicGL2 F) (x y : SHa F) :
    ipJ J (pS F g x) (pS F g y) = ipJ J x y := by
  simp only [pullbackInner_apply, hU, LinearIsometryEquiv.inner_map_map]
end ip

section main
variable (hH : AllHol F) (hfd : ∀ K : Subgroup (FiniteAdelicGL2 F), IsCompactOpenSubgroup K → FiniteDimensional ℂ (HolomorphicFormsOfLevel K))
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : SHa F →ₗ[ℂ] E) (hJ : Function.Injective J)
  (U : FiniteAdelicGL2 F → E ≃ₗᵢ[ℂ] E) (hU : ∀ g x, J (pS F g x) = U g (J x))

include hH hfd hJ hU in
theorem sh_compl (W : Submodule ℂ (SHa F)) (hW : IsStableSubmodule₁₁ (pS F) W) : ∃ W', IsStableSubmodule₁₁ (pS F) W' ∧ IsCompl W W' := by
  have hinv := pullbackInner_invariant J U hU
  have hpos := pullbackInner_self_pos J hJ
  have hsym := pullbackInner_conj_symm J
  refine ⟨sesquilinearOrthogonalComplement (ipJ J) W, st_oc _ hinv hW, disjoint_oc _ hpos W, codisjoint_iff.2 ?_⟩
  refine sup_oc_eq_top (P := IsCompactOpenSubgroup) (fun x => ?_) (fun K hK => ?_) (fun K K' hK hK' => ?_) _ hpos hsym hinv hW
  · obtain ⟨K, hK, h⟩ := mem_holomorphicForms_iff_exists_compactOpen.1 x.2
    exact ⟨K, hK, fun k hk => Subtype.ext (rightTranslate_eq_of_mem_level h k hk)⟩
  · exact finiteDimensional_fixedVectors_level hH hfd le_rfl _ hK
  · exact FixedVectorFiniteness.fi hK.2 hK'.1

theorem constituent_of_irreducible {S : Submodule ℂ (SHa F)} (h : IsStableIrreducible (pS F) S) : ConstH (S.map (SHa F).subtype) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · intro e
    exact h.2.1 (FixedVectorFiniteness.eq_bot_of_map_subtype_eq_bot e)
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, h.1 g x hx, rfl⟩
  · intro σ' hle hs
    have hσ' : σ' ≤ SHa F := fun x hx => by
      obtain ⟨y, _, rfl⟩ := hle hx; exact y.2
    have e : (σ'.comap (SHa F).subtype).map (SHa F).subtype = σ' := by
      rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 hσ'
    have h1 : σ'.comap (SHa F).subtype ≤ S := fun x hx => by
      obtain ⟨y, hy, e'⟩ := hle hx
      have : y = x := Subtype.ext e'
      exact this ▸ hy
    rcases h.2.2 _ h1 (fun g x hx => hs g _ hx) with h2 | h2
    · left; rw [← e, h2]; simp
    · right; rw [← e, h2]

include hH hfd hJ hU in
theorem semi (W : Submodule ℂ (AdelicGL2₂ F → ℂ)) (hW : W ≤ SHa F) (hs : Stab W) :
    W ≤ sSup {τ | ConstH τ ∧ τ ≤ W} ∧ ∃ W' ≤ SHa F, Stab W' ∧ Disjoint W W' ∧ W ⊔ W' = SHa F := by
  let Wt := W.comap (SHa F).subtype
  have hWt : IsStableSubmodule₁₁ (pS F) Wt := fun g x hx => hs g _ hx
  have hc := sh_compl hH hfd J hJ U hU
  have e : Wt.map (SHa F).subtype = W := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 hW
  constructor
  · have h1 := sum_irr hc hWt
    have h2 : sSup {S | IsStableIrreducible (pS F) S ∧ S ≤ Wt} ≤ (sSup {τ | ConstH τ ∧ τ ≤ W}).comap (SHa F).subtype :=
      sSup_le fun S hS x hx => by
        have hm : S.map (SHa F).subtype ∈ {τ | ConstH τ ∧ τ ≤ W} := ⟨constituent_of_irreducible hS.1, by
          rintro _ ⟨y, hy, rfl⟩; exact hS.2 hy⟩
        exact (le_sSup hm : _ ≤ sSup {τ | ConstH τ ∧ τ ≤ W}) ⟨x, hx, rfl⟩
    exact fun x hx => h2 (h1 (show (⟨x, hW hx⟩ : SHa F) ∈ Wt from hx))
  · obtain ⟨V, hV, hi⟩ := hc Wt hWt
    refine ⟨V.map (SHa F).subtype, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, hV g x hx, rfl⟩
    · rw [Submodule.disjoint_def]
      rintro _ hx ⟨y, hy, rfl⟩
      have : y ∈ Wt := hx
      have h0 := (Submodule.disjoint_def.1 hi.disjoint) y this hy
      simp [h0]
    · conv_lhs => rw [← e]
      rw [← Submodule.map_sup, hi.sup_eq_top, Submodule.map_top, Submodule.range_subtype]

def rp (σ : Submodule ℂ (AdelicGL2₂ F → ℂ)) (hs : Stab σ) : Rp (FiniteAdelicGL2 F) := ⟨σ, rG σ hs⟩

theorem smooth_rp_of_le_SHa {σ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : σ ≤ SHa F) (hs : Stab σ) : SymplecticTransfer.Smooth (rp σ hs).π := by
  intro ξ
  obtain ⟨K, hK, hf⟩ := mem_holomorphicForms_iff_exists_open.1 (h ξ.2)
  let S : Subgroup (FiniteAdelicGL2 F) :=
    { carrier := {h | (rp σ hs).π h ξ = ξ}
      mul_mem' := fun {a b} ha hb => by
        show (rp σ hs).π (a * b) ξ = ξ
        rw [map_mul, Module.End.mul_apply, show (rp σ hs).π b ξ = ξ from hb, show (rp σ hs).π a ξ = ξ from ha]
      one_mem' := by show (rp σ hs).π 1 ξ = ξ; simp
      inv_mem' := fun {a} ha => by
        show (rp σ hs).π a⁻¹ ξ = ξ
        conv_lhs => rw [← show (rp σ hs).π a ξ = ξ from ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  exact Subgroup.isOpen_mono (H₁ := K) (H₂ := S) (fun k hk => Subtype.ext (rightTranslate_eq_of_mem_level hf k hk)) hK

theorem irred_rp_of_constH {σ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH σ) : SymplecticTransfer.Irred (rp σ h.2.2.1).π := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 h.2.1, fun W hW => ?_⟩
  rcases h.2.2.2 (W.map σ.subtype) (Submodule.map_subtype_le _ _) (by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, rfl⟩) with e | e
  · left; exact FixedVectorFiniteness.eq_bot_of_map_subtype_eq_bot e
  · right
    refine eq_top_iff.2 fun x _ => ?_
    have : x.1 ∈ W.map σ.subtype := by rw [e]; exact x.2
    obtain ⟨y, hy, e'⟩ := this
    exact (Subtype.ext e' : y = x) ▸ hy

include hH hfd in
theorem admis_rp_of_le_SHa {σ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : σ ≤ SHa F) (hs : Stab σ) : SymplecticTransfer.Admis (rp σ hs).π := by
  refine ⟨smooth_rp_of_le_SHa h hs, fun L hL => ?_⟩
  obtain ⟨L', hle, a, b⟩ := FixedVectorFiniteness.exJ L hL
  exact ⟨SubgroupFixedVectors₃ (rG σ hs) L', finiteDimensional_fixedVectors_level hH hfd h hs ⟨a, b⟩, fun ξ hξ k hk => hξ k (hle hk)⟩
end main
end CompactOperatorEigenspace

open CompactOperatorEigenspace in
theorem CompactOperatorEigenspace.hss (hF : HolomorphicFormsFiniteDimensional) (hV : CuspidalHolomorphicVectors) (hM : MassConvolution) (hS : RealGL2BasicProperties) (h0 : ProductGroupSeparation) (hX : CompatibleMeasuresExist) (hT : SimpleTraceFormula.AdelicGroupProperties) : HolomorphicFormsSemisimple := by
  intro F _ _ _
  have s := hT F 2
  have : LG (AdelicGL2₂ F) := s.lgA
  have : LG (FiniteAdelicGL2 F) := s.lgF
  have : Countable (ΓA F) := s.cnt _
  have : LG RealGL2 := hS.1
  obtain ⟨m, -⟩ := hX F Measure.haar inferInstance
  have : IsTwoSidedHaarMeasure m.μ := s.uhA _ m.hμ
  have : ∀ w, IsTwoSidedHaarMeasure (m.mw w) := fun w => hS.2.1 _ (m.hw w).1
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨⟨D, hD⟩, -⟩ := s.fd two_pos _ hl m.μ m.hμ
  obtain ⟨ε, hε⟩ := ex_eps hM m
  obtain ⟨P, hP⟩ := (h0 _ _ _ (CuspidalKernelTraces.realCenterHom F) (CuspidalKernelTraces.realCenterHom F) (LC (AdelicUnipotentRadicals F 2) hD) (LC (AdelicUnipotentRadicals F 2) hD) (CuspidalKernelTraces.continuous_jz F) (CuspidalKernelTraces.continuous_jz F)).1
  rw [CuspidalKernelTraces.range_centerHom_eq_range_realCenter] at hP
  have hpr := fun (K : Subgroup (FiniteAdelicGL2 F)) (hK : IsCompactOpenSubgroup K) =>
    sh_props m hD (fun w => LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) hε hK hP hV
  have hH : AllHol F := fun K hK φ h => (hpr K hK φ h).1
  have hfd := hF F
  have hle : SHa F ≤ LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2) := fun φ h => by
    obtain ⟨K, hK, hφ⟩ := mem_holomorphicForms_iff_exists_compactOpen.1 h
    exact (hpr K hK φ hφ).2.2
  let J : SHa F →ₗ[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E := (EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD)) ∘ₗ Submodule.inclusion hle
  have hJ : Function.Injective J := fun a b h =>
    Submodule.inclusion_injective hle (EisensteinContinuation.N.hilbertEmbedding_injective _ hD h)
  have hU : ∀ g x, J (pS F g x) = (LC (AdelicUnipotentRadicals F 2) hD).ρ (iF F g) (J x) := fun g x =>
    (EisensteinContinuation.N.π0_j (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) hD (iF F g) (Submodule.inclusion hle x)).symm
  refine ⟨stable_holomorphicForms, fun φ => mem_holomorphicForms_iff_exists_compactOpen, fun K φ hK => mem_holomorphicForms_level_iff hH hK,
    fun W hW hs => semi hH hfd J hJ _ hU W hW hs, fun τ h => ⟨rp τ h.2.2.1, τ.subtype, Subtype.val_injective,
      Submodule.range_subtype _, fun _ _ => rfl, ⟨smooth_rp_of_le_SHa h.1 _, irred_rp_of_constH h⟩, admis_rp_of_le_SHa hH hfd h.1 _⟩⟩
end QuaternionJacquetLanglands
end
end
