import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.SixExponentials
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (rationalToAdelicGL₄)
open SimpleTraceFormula (cp)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace cmp
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem cyc_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : Matrix (Fin n) (Fin n) A) (ξ : Fin n → A) :
    cyc (g.map f) (fun i => f (ξ i)) = (cyc g ξ).map f := by
  ext i j
  have h : (g.map f) ^ i.val = (g ^ i.val).map f := by
    simpa using (map_pow (RingHom.mapMatrix f) g i.val).symm
  simp only [cyc, of_apply, map_apply, h]
  simp [vecMul, dotProduct, map_sum, map_mul]
theorem localMatrix_val (u : Pl F) (γ : GL (Fin n) F) : (gv u γ).val = γ.val.map (toV u) := rfl
theorem localVector_eq (u : Pl F) (ξ : Fin n → F) : xv u ξ = fun i => toV u (ξ i) := rfl
theorem det_cyclic_localMatrix (u : Pl F) (γ : GL (Fin n) F) (ξ : Fin n → F) :
    (cyc (gv u γ).val (xv u ξ)).det = toV u (cyc γ.val ξ).det := by
  rw [localMatrix_val, localVector_eq, cyc_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
theorem det_cyclic_localMatrix_ne_zero (u : Pl F) (γ : GL (Fin n) F) (ξ : Fin n → F) (h : (cyc γ.val ξ).det ≠ 0) :
    (cyc (gv u γ).val (xv u ξ)).det ≠ 0 := by
  rw [det_cyclic_localMatrix]; exact (map_ne_zero _).2 h
theorem det_localMatrix (u : Pl F) (γ : GL (Fin n) F) : (gv u γ).val.det = toV u γ.val.det := by
  rw [localMatrix_val, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
theorem fin_ne {a : F} (h : a ≠ 0) : {u : Pl F | ‖toV u a‖ ≠ 1}.Finite := by
  refine ((LocalHarmonicAnalysis.WeilRepresentationPresentation.poles a).union (LocalHarmonicAnalysis.WeilRepresentationPresentation.poles a⁻¹)).subset fun u hu => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  refine hu (le_antisymm hc.1 ?_)
  have := hc.2
  rw [map_inv₀, norm_inv] at this
  have hp : 0 < ‖toV u a‖ := norm_pos_iff.2 ((map_ne_zero _).2 h)
  exact (inv_le_one₀ hp).1 this
theorem cyc_zero_det (hn : 0 < n) (g : Matrix (Fin n) (Fin n) F) : (cyc g (0 : Fin n → F)).det = 0 := by
  refine det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun j => ?_
  simp [cyc]
variable {K : Type} [Field K] [NumberField K] [Algebra F K]
theorem int_mat (u : Pl F) (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (θ : 𝓞 K) (γ : GL (Fin n) F) (h : γ.val = mat b θ) :
    SymplecticTransfer.IsIntegralMatrix₃ u (gv u γ).val := fun i j => by
  rw [localMatrix_val, h]
  exact SymplecticTransfer.norm_toCompletion_integer_le_one _
theorem int_vec (u : Pl F) (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) : ‖xv u (vec b)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => SymplecticTransfer.norm_toCompletion_integer_le_one _
open SimpleTraceFormula in
theorem places (v u₀ : Pl F) (hu : u₀ ≠ v) (γ : GL (Fin n) F) (ξ : Fin n → F) (h : (cyc γ.val ξ).det ≠ 0) :
    ∃ S : Finset (Pl F), v ∉ S ∧ S.Nonempty ∧ ∀ u ∉ insert v S, ‖(gv u γ).val.det‖ = 1 ∧
      ‖(cyc (gv u γ).val (xv u ξ)).det‖ = 1 := by
  have hd : γ.val.det ≠ 0 := (Matrix.isUnits_det_units γ).ne_zero
  have hfin := (fin_ne hd).union (fin_ne h)
  refine ⟨insert u₀ (hfin.toFinset.erase v), by simp [hu.symm], by simp, fun u hu' => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_erase, Set.Finite.mem_toFinset, not_or, not_and] at hu'
  have h3 := hu'.2.2 hu'.1
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h3
  rw [det_localMatrix, det_cyclic_localMatrix]
  exact h3
open SimpleTraceFormula in
theorem levels (hLocS : LocalOtherBadPlaces) (hs : SimpleTraceFormula.Soft F n) (S : Finset (Pl F)) (γ : GL (Fin n) F) (ξ : Fin n → F)
    (hI : ∀ u : Pl F, SymplecticTransfer.IsIntegralMatrix₃ u (gv u γ).val) (hξ : ∀ u : Pl F, ‖xv u ξ‖ ≤ 1) (h : (cyc γ.val ξ).det ≠ 0) :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, Lev S m γ ∧ (∀ u ∈ S, VectorCongruenceIndicator (xv u ξ) m ∈ SymplecticTransfer.SchwartzBruhatSpace n u) ∧
      ∀ μv : ∀ u : Pl F, Measure (GLv (Fin n) u), (∀ u, (μv u).IsHaarMeasure) → ∀ u ∈ S, ∃ c : ℝ, 0 < c ∧
        ∀ s, Integrable (oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s) (μv u) ∧
          ∫ x, oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s x ∂μv u = c := by
  choose m₀ hm using fun u : Pl F => hLocS F u n (gv u γ) (xv u ξ) (hI u) (hξ u) (det_cyclic_localMatrix_ne_zero u γ ξ h)
  refine ⟨S.sup m₀, fun m hm' => ?_⟩
  have hle : ∀ u ∈ S, m ≥ m₀ u := fun u hu => le_trans (Finset.le_sup hu) hm'
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun μv hμ u hu => ?_⟩
  · obtain ⟨a, b, c, -, -⟩ := hm u m (hle u hu)
    exact ⟨a, b, c⟩
  · exact (hm u m (hle u hu)).2.2.2.1
  · obtain ⟨-, -, -, -, hh⟩ := hm u m (hle u hu)
    exact @hh _ (hs.hasCompactOpenSubgroupBasis_local u) (μv u) (hs.localHaarTwoSided u _ (hμ u))
end
end cmp
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (rationalToAdelicGL₄ GA RP CP finitePlaceEmbeddingGL jR UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals CuspFn AutomorphicKernel cv adj FiniteAdelicGLAwayFrom₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain AdmΦ pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace cmp
theorem exH (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] : ∃ μ : Measure H, μ.IsHaarMeasure :=
  ⟨Measure.haar, inferInstance⟩
theorem kernel_const_mul {H : Type} [Group H] (Γ : Subgroup H) (c : ℂ) (φ : H → ℂ) (x y : H) :
    AutomorphicKernel Γ (fun g => c * φ g) x y = c * AutomorphicKernel Γ φ x y := tsum_mul_left
theorem one_sub_ne (q : ℝ) (h : 1 < q) {s : ℂ} (hs : 0 < s.re) : 1 - (q : ℂ) ^ (-s) ≠ 0 := by
  intro e
  have h1 : (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 e).symm
  have h2 := congrArg norm h1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), norm_one, Complex.neg_re] at h2
  have := Real.rpow_lt_one_of_one_lt_of_neg h (neg_lt_zero.2 hs)
  linarith
theorem one_sub_diff (q : ℝ) (h : 1 < q) : Differentiable ℂ fun s : ℂ => 1 - (q : ℂ) ^ (-s) := by
  intro s
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  exact (differentiableAt_id.neg.const_cpow (Or.inl hq)).const_sub 1
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem fin_part {A B : ℂ → ℂ} {T : Type} (W : Finset T) (q : T → ℝ) (hq : ∀ w, 1 < q w) (C : ℂ) {s₀ : ℂ} (C0 : C ≠ 0)
    (hA : Differentiable ℂ A) (hB : DifferentiableOn ℂ B {s | 0 < s.re}) (hs₀ : 0 < s₀.re) (A0 : A s₀ ≠ 0) (B0 : B s₀ ≠ 0) :
    DifferentiableOn ℂ (fun s => C * A s * B s * ∏ w ∈ W, (1 - (q w : ℂ) ^ (-s))) {s | 0 < s.re} ∧
      (C * A s₀ * B s₀ * ∏ w ∈ W, (1 - (q w : ℂ) ^ (-s₀))) ≠ 0 := by
  refine ⟨?_, mul_ne_zero (mul_ne_zero (mul_ne_zero C0 A0) B0) (Finset.prod_ne_zero_iff.2 fun w _ => one_sub_ne _ (hq w) hs₀)⟩
  refine (((differentiableOn_const C).mul hA.differentiableOn).mul hB).mul ?_
  exact (DifferentiableOn.fun_finsetProd fun w _ => (one_sub_diff _ (hq w)).differentiableOn)
end
end cmp
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (rationalToAdelicGL₄ GA RP CP finitePlaceEmbeddingGL jR UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals CuspFn AutomorphicKernel cv adj FiniteAdelicGLAwayFrom₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain AdmΦ pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace cmp
theorem admissible_finiteSchwartzFunction {F : Type} [Field F] [NumberField F] {n : ℕ} (S : Finset (Pl F)) (m : ℕ) (ξ : Fin n → F)
    (h : ∀ u ∈ S, VectorCongruenceIndicator (xv u ξ) m ∈ SymplecticTransfer.SchwartzBruhatSpace n u) : AdmΦ (FiniteSchwartzFunction S m ξ) := by
  refine ⟨fun u => ?_, Filter.Eventually.mono S.finite_toSet.compl_mem_cofinite fun u hu => ?_⟩
  · by_cases hu : u ∈ S
    · simpa [FiniteSchwartzFunction, hu] using h u hu
    · simpa [FiniteSchwartzFunction, hu] using SymplecticTransfer.integralIndicator_mem_schwartzBruhat
  · have : u ∉ S := by simpa using hu
    simp [FiniteSchwartzFunction, this]
theorem continuous_tensorFunction {F : Type} [Field F] [NumberField F] {n : ℕ} {f : ArchimedeanGL₃ F n → ℂ} {A : GF F n → ℂ} (hf : Continuous f)
    (hA : IsLocallyConstantCompactSupport₂ A) : Continuous (tf f A) :=
  (hf.comp continuous_fst).mul (hA.1.continuous.comp continuous_snd)
open SimpleTraceFormula in
theorem core (hSpec : Spec) (hArch : Arch) (hCnv : Cnv) (hGeoI : ConjugacyClassIsolation) (hGeoU : GeometricSideUnfolding) (hGeoF : GeometricIntegralFactorization) (hLocS : LocalOtherBadPlaces)
    (hGoodS : GoodPlacesPartialZeta) (hBnd : BoundedContinuation) (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsPrincipalIdealRing (𝓞 F)]
    (h1 : Module.finrank ℚ F = 1) (K : Type) [Field K] [NumberField K] [Algebra F K] (n : ℕ) (hn : 0 < n)
    (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (w : RP F) (hw : One w) (v : Pl F) (t : SimpleSupercuspidalType v n) (θ : 𝓞 K)
    (γ : GL (Fin n) F) (hγ : γ.val = mat b θ) (irr : Irreducible γ.val.charpoly) (cne : (cyc γ.val (vec b)).det ≠ 0)
    (sep : Sep ((rationalToAdelicGL₄ F _ γ).1.1 w).val.charpoly) (S : Finset (Pl F)) (hvS : v ∉ S) (hS : S.Nonempty)
    (hgood : ∀ u ∉ insert v S, ‖(gv u γ).val.det‖ = 1 ∧ ‖(cyc (gv u γ).val (xv u (vec b))).det‖ = 1)
    (s₀ : ℂ) (hs₀ : 0 < s₀.re)
    (hv : ∀ μ : Measure (GLv (Fin n) v), μ.IsHaarMeasure →
      (∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v (vec b)) s) μ) ∧
      DifferentiableOn ℂ (fun s => ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v (vec b)) s x ∂μ) {s | 0 < s.re} ∧
      ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v (vec b)) s₀ x ∂μ ≠ 0) :
    ∃ E O : ℂ → ℂ, Differentiable ℂ E ∧ IsZetaDivisibleInStrip E ∧ DifferentiableOn ℂ O {s | 0 < s.re} ∧ O s₀ ≠ 0 ∧
      ∀ s : ℂ, 1 < s.re → E s = s * (s - 1) * (O s * dedekindZeta K s) := by
  have hs := SimpleTraceFormula.soft F n
  have hξ0 : vec b ≠ 0 := fun e => cne (by rw [e]; exact cyc_zero_det hn _)
  obtain ⟨m₁, hm₁⟩ := levels hLocS hs S γ (vec b) (fun u => int_mat u b θ γ hγ) (fun u => int_vec u b) cne
  obtain ⟨ν, hν⟩ := @exH (RankinSelbergTheory.ArchimedeanGL₃ F n) _ _ _ hs.lgI
  obtain ⟨μ, hμ⟩ := @exH (RankinSelbergTheory.G F n) _ _ _ hs.lgA
  obtain ⟨μS, hμS⟩ := @exH (FiniteAdelicGLAwayFrom₂ n (insert v S)) _ _ _ (hs.lgS _)
  have hμv : ∀ u : Pl F, ∃ μ : Measure (GLv (Fin n) u), μ.IsHaarMeasure := fun u => @exH _ _ _ _ (hs.hasCompactOpenSubgroupBasis_local u)
  choose μv hμv using hμv
  obtain ⟨α, β, υ, Φ, hα, hβ, hυ, hκ, hf⟩ := hArch F n w γ (vec b) s₀ ν hw sep cne hν
  obtain ⟨fc, fcs, fint, fdiff, fne⟩ := hf
  obtain ⟨c, hc, m₀, hIso⟩ := hGeoI F n v t S γ _ hn hS hvS fcs fun u _ => int_mat u b θ γ hγ
  obtain ⟨hlev, hX, hU⟩ := hm₁ (max m₀ m₁) (le_max_right _ _)
  have hIso := hIso (max m₀ m₁) (le_max_left _ _)
  generalize max m₀ m₁ = m at hlev hX hU hIso
  obtain ⟨lA, lB, typ, cusp, hcv⟩ := hCnv F n v t S m γ hn hvS hlev
  obtain ⟨c₁, hc₁, hcv⟩ := hcv μ ν hμ hν
  have hkey := hcv α β υ hα hβ hυ
  obtain ⟨⟨D, hD⟩, -⟩ := hs.fd hn c hc μ hμ
  obtain ⟨DP, hDP⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds F n μ hμ).1 (n - 1)
  have adm := admissible_finiteSchwartzFunction S m (vec b) hX
  obtain ⟨E, hZ, hEd, hE⟩ := hSpec F n w v t c μ D DP α β υ (FiniteCongruenceTestFunction t S m γ) (FiniteCongruenceTestFunction t S m 1) (FiniteCongruenceTestFunction t S m 1) Φ (FiniteSchwartzFunction S m (vec b)) h1
    ⟨hn, hc, hμ, hD⟩ hDP hα hβ hυ lA lB lB (cusp α hα).1 (cusp β hβ).2 hκ typ adm
  have cΦ := (hBnd F n μ DP ⊤ Φ (FiniteSchwartzFunction S m (vec b)) hn hμ hDP (by rw [Subgroup.coe_top]; exact isOpen_univ) adm).1
  obtain ⟨c₂, hc₂, hprod⟩ := hGeoF F n v S μ ν μv μS hn hvS hμ hν hμv hμS
  obtain ⟨c₃, T, hc₃, hT⟩ := hGoodS F K n b θ γ (insert v S) μS hγ hgood hμS
  have hU := hU μv hμv
  choose! cU hcU using hU
  obtain ⟨vI, vD, vN⟩ := hv (μv v) (hμv v)
  have C0 : ((c₁ * (c₂ * ((∏ u ∈ S, cU u) * c₃)) : ℝ) : ℂ) ≠ 0 := by
    have : ∏ u ∈ S, cU u ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => (hcU u hu).1.ne'
    exact_mod_cast mul_ne_zero hc₁.ne' (mul_ne_zero hc₂.ne' (mul_ne_zero this hc₃.ne'))
  obtain ⟨od, on⟩ := fin_part T (fun w : Pl K => SymplecticTransfer.qv w) (fun w => SymplecticTransfer.one_lt_residueCard₇ w) _ C0 fdiff vD hs₀ fne vN
  refine ⟨E, _, hEd, hZ, od, on, fun s hs1 => ?_⟩
  have hs0 : 0 < s.re := by linarith
  obtain ⟨iS, vS⟩ := hT s hs1
  obtain ⟨iG, vG⟩ := hprod t m γ (vec b) _ Φ s (fint s) (vI s hs0) (fun u hu => ((hcU u hu).2 s).1) iS
  have g := hGeoU F n c μ DP _ _ γ (vec b) s hn hc hμ hDP (continuous_tensorFunction fc lA) cΦ irr hξ0 hIso iG
  have e1 := hE s hs1
  rw [hkey] at e1
  simp only [kernel_const_mul, mul_assoc] at e1
  rw [integral_const_mul] at e1
  rw [e1, g, vG, vS, Finset.prod_congr rfl fun u hu => ((hcU u hu).2 s).2]
  push_cast
  ring
end cmp
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace cmp
instance nfBot : NumberField (⊥ : CharactersWithLocalConditions.Fld) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
theorem rk_bot : Module.finrank ℚ (⊥ : CharactersWithLocalConditions.Fld) = 1 := IntermediateField.finrank_bot
section
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
instance fin : Module.Finite (𝓞 F) (𝓞 K) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 K)
theorem free [IsPrincipalIdealRing (𝓞 F)] : Module.Free (𝓞 F) (𝓞 K) := inferInstance
theorem rank_eq [IsPrincipalIdealRing (𝓞 F)] (h1 : Module.finrank ℚ F = 1) :
    Module.finrank (𝓞 F) (𝓞 K) = Module.finrank ℚ K := by
  haveI := free F K
  have := Module.finrank_mul_finrank ℤ (𝓞 F) (𝓞 K)
  rw [RingOfIntegers.rank, RingOfIntegers.rank, h1, one_mul] at this
  exact this
end
end cmp
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
theorem cmp (hSpec : Spec) (hArch : Arch) (hCnv : Cnv) (hGeoI : ConjugacyClassIsolation) (hGeoU : GeometricSideUnfolding) (hGeoF : GeometricIntegralFactorization) (hLocP : LocalCuspidalFunctionPlace)
    (hLocS : LocalOtherBadPlaces) (hGoodS : GoodPlacesPartialZeta) (hDeg1 : DegreeOneFieldProperties) (hLegendreThetaStatement : Theta) (hBnd : BoundedContinuation) (hPP : PrimePow) : Cmp := by
  intro K _ _ s₀ hK hs₀ him
  obtain ⟨-, ⟨uRP⟩, eCP, pid, hpr, hinj, -⟩ := hDeg1 (⊥ : CharactersWithLocalConditions.Fld) cmp.rk_bot
  have := pid
  let _ : Algebra (⊥ : CharactersWithLocalConditions.Fld) K :=
    ((algebraMap ℚ K).comp (IntermediateField.botEquiv ℚ CharactersWithLocalConditions.Qb).toRingEquiv.toRingHom).toAlgebra
  have hn := cmp.rank_eq (⊥ : CharactersWithLocalConditions.Fld) K cmp.rk_bot
  set n := Module.finrank ℚ K
  have hn0 : 0 < n := by omega
  have b : Module.Basis (Fin n) (𝓞 (⊥ : CharactersWithLocalConditions.Fld)) (𝓞 K) := Module.finBasisOfFinrankEq _ _ hn
  obtain ⟨V, hV, hVt⟩ := hLegendreThetaStatement (⊥ : CharactersWithLocalConditions.Fld) K n b default
  choose pf hpf using hpr
  have hpinj : Set.InjOn pf V := fun x _ y _ h => hinj (by show SymplecticTransfer.qv x = SymplecticTransfer.qv y; rw [(hpf x).2, (hpf y).2, h])
  obtain ⟨p, ⟨v, hv, rfl⟩, hnalg⟩ := hPP s₀ him (pf '' V) (hV.image hpinj) (by rintro _ ⟨u, -, rfl⟩; exact (hpf u).1)
  obtain ⟨u₀, hu₀, hu₀v⟩ := (hV.sdiff (Set.finite_singleton v)).nonempty
  obtain ⟨θ, γ, hγ, irr, cne, spl, sep⟩ := hVt v hv
  obtain ⟨t, ht⟩ := hLocP (⊥ : CharactersWithLocalConditions.Fld) v n hK
  obtain ⟨S, hvS, hS, hgood⟩ := cmp.places v u₀ hu₀v γ (vec b) cne
  have hs := SimpleTraceFormula.soft (⊥ : CharactersWithLocalConditions.Fld) n
  have hq : ((SymplecticTransfer.qv v : ℝ) : ℂ) = (pf v : ℂ) := by rw [(hpf v).2]; push_cast; rfl
  refine cmp.core hSpec hArch hCnv hGeoI hGeoU hGeoF hLocS hGoodS hBnd (⊥ : CharactersWithLocalConditions.Fld) cmp.rk_bot K n hn0 b default
    ⟨fun _ => Subsingleton.elim _ _, eCP⟩ v t θ γ hγ irr cne sep S hvS hS hgood s₀ hs₀ fun μ hμ => ?_
  obtain ⟨i1, i2, i3⟩ := @ht _ (hs.hasCompactOpenSubgroupBasis_local v) μ (hs.localHaarTwoSided v μ hμ) (gv v γ) (xv v (vec b)) spl (cmp.det_cyclic_localMatrix_ne_zero v γ _ cne)
  exact ⟨i1, i2, i3 s₀ hs₀ (by rw [hq]; exact hnalg)⟩
end DedekindConjecture
end
end
