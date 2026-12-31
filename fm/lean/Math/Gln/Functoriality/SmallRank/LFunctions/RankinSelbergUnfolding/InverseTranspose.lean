import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.ForMathlib.Compatibility.Lemmas
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def iTE : G K n ≃ₜ* G K n where
  toFun := iT
  invFun := iT
  left_inv := adelicInvTranspose_adelicInvTranspose
  right_inv := adelicInvTranspose_adelicInvTranspose
  map_mul' := adelicInvTranspose_mul
  continuous_toFun := continuous_adelicInvTranspose
  continuous_invFun := continuous_adelicInvTranspose
theorem mem_ΓR_top {x : G K n} : x ∈ ΓR K n n ↔ ∃ γ, rationalToAdelicGL₄ K _ γ = x := by
  refine ⟨fun ⟨γ, _, e⟩ => ⟨γ, e⟩, fun ⟨γ, e⟩ => ⟨γ, fun i j hi => ?_, e⟩⟩
  exact absurd i.2 (by omega)
theorem mem_iff_iT_mem (x : G K n) : x ∈ ΓR K n n ↔ iT x ∈ ΓR K n n := by
  have h : ∀ x : G K n, x ∈ ΓR K n n → iT x ∈ ΓR K n n := fun x hx => by
    obtain ⟨γ, rfl⟩ := mem_ΓR_top.1 hx
    exact mem_ΓR_top.2 ⟨_, (iT_ratG γ).symm⟩
  exact ⟨h x, fun e => adelicInvTranspose_adelicInvTranspose x ▸ h _ e⟩
theorem map_haar_inverseTranspose (μ : Measure (G K n)) [μ.IsHaarMeasure] : μ.map iT = μ := by
  have m : Measurable (iT : G K n → G K n) := continuous_adelicInvTranspose.measurable
  have : (μ.map iTE).IsHaarMeasure := iTE.isHaarMeasure_map μ
  have : (μ.map iT).IsHaarMeasure := this
  obtain ⟨c, c0, hc⟩ := SymplecticTransfer.haar_eq_smul (μ.map iT) μ
  have h2 : μ = (c * c) • μ := by
    have := congrArg (fun ν => ν.map iT) hc
    simp only [Measure.map_map m m, show iT ∘ iT = (id : G K n → _) from funext adelicInvTranspose_adelicInvTranspose, Measure.map_id] at this
    rw [Measure.map_smul, hc, smul_smul] at this
    exact this
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  obtain ⟨B, hB, h1⟩ := exists_compact_mem_nhds (1 : G K n)
  have b0 := (Measure.measure_pos_of_mem_nhds μ h1).ne'
  have b1 := hB.measure_lt_top (μ := μ) |>.ne
  have e := congrArg (fun ν : Measure (G K n) => ν B) h2
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
  have e2 : ((c * c : NNReal) : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj b0 b1).1 (by rw [one_mul]; exact e.symm)
  have e3 : c * c = 1 := by exact_mod_cast e2
  have e4 : c = 1 := by
    have : (c - 1 : ℝ) * (c + 1) = 0 := by
      have : ((c * c : NNReal) : ℝ) = 1 := by rw [e3]; rfl
      push_cast at this; linarith
    have p : (0 : ℝ) < c + 1 := by positivity
    have := (mul_eq_zero.1 this).resolve_right p.ne'
    exact_mod_cast (sub_eq_zero.1 this)
  rw [hc, e4, one_smul]
theorem integral_fundamentalDomain_inverseTranspose (μ : Measure (G K n)) [μ.IsHaarMeasure] {D} (hD : IsRationalFundamentalDomain n μ D) (F : G K n → ℂ)
    (hF : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) : ∫ g in D, F (iT g) ∂μ = ∫ g in D, F g ∂μ := by
  have h1 : IsFundamentalDomain (ΓR K n n) (iTE '' D) (μ.map iTE) := fd_iso iTE mem_iff_iT_mem hD
  have e : μ.map iTE = μ := map_haar_inverseTranspose μ
  have h2 := setInt_iso (μ := μ) (D := D) iTE F
  rw [e] at h1 h2
  have : ∫ g in D, F (iT g) ∂μ = ∫ g in iTE '' D, F g ∂μ := h2.symm
  rw [this]
  refine IsFundamentalDomain.setIntegral_eq h1 hD fun γ x => ?_
  obtain ⟨δ, e⟩ := mem_ΓR_top.1 γ.2
  exact (congrArg F (show γ • x = rationalToAdelicGL₄ K _ δ * x by rw [e]; rfl)).trans (hF δ x)
theorem exists_fundamentalDomain_holds : ExistsFundamentalDomainAndInvariance := fun K _ _ n μ hμ =>
  ⟨fun k => exists_FD k μ, haar_right μ, map_haar_inverseTranspose μ, fun D hD F hF => integral_fundamentalDomain_inverseTranspose μ hD F hF⟩
end RankinSelbergTheory.L2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem inverseTranspose_eq_components (g : G K n) : iT g = ((fun w => SymplecticTransfer.invTranspose (g.1.1 w), fun w => SymplecticTransfer.invTranspose (g.1.2 w)), SymplecticTransfer.invTranspose g.2) :=
  Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun i j => rfl))
    (funext fun w => Units.ext (Matrix.ext fun i j => rfl))) (Units.ext (Matrix.ext fun i j => rfl))
theorem injective_rI : Function.Injective (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).emb.injective
theorem unitOf_archimedeanMatrix (h : ArchimedeanGL₃ K n) : uI (rI h) = h := by
  have e : ∃ g, rI g = rI h := ⟨h, rfl⟩
  rw [uI, dif_pos e]; exact injective_rI e.choose_spec
theorem archimedeanMatrix_one₂ : rI (1 : ArchimedeanGL₃ K n) = 1 := map_one _
theorem localChart_archimedeanMatrix (φ : G K n → ℂ) (g : G K n) (h : ArchimedeanGL₃ K n) : lc φ g (rI h) = φ (g * (h, 1)) := by rw [lc, unitOf_archimedeanMatrix]
instance : CompleteSpace (ArchimedeanMatrixAlgebra₂ K n) := FiniteDimensional.complete ℝ _
theorem range_archimedeanMatrix_eq_units : range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) = {M | IsUnit M} := by
  ext M
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨h, rfl⟩
    exact ((rI : ArchimedeanGL₃ K n →* ArchimedeanMatrixAlgebra₂ K n).toHomUnits h).isUnit
  · obtain ⟨u, rfl⟩ := h
    refine ⟨(fun w => ⟨u.val.1 w, u.inv.1 w, congrFun (congrArg Prod.fst u.val_inv) w, congrFun (congrArg Prod.fst u.inv_val) w⟩,
      fun w => ⟨u.val.2 w, u.inv.2 w, congrFun (congrArg Prod.snd u.val_inv) w, congrFun (congrArg Prod.snd u.inv_val) w⟩), rfl⟩
theorem isOpen_range_archimedeanMatrix : IsOpen (range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n)) := by rw [range_archimedeanMatrix_eq_units]; exact Units.isOpen
theorem one_mem_U : (1 : ArchimedeanMatrixAlgebra₂ K n) ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := ⟨1, archimedeanMatrix_one₂⟩
theorem smooth_rightDerivativesBounded_comp {T : ArchimedeanMatrixAlgebra₂ K n → ArchimedeanMatrixAlgebra₂ K n} (hT : ContDiffOn ℝ ∞ T (range rI)) (hm : MapsTo T (range rI) (range rI))
    (h1 : T 1 = 1) {φ ψ : G K n → ℂ} (s : G K n → G K n) (h : ∀ g, EqOn (lc ψ g) (lc φ (s g) ∘ T) (range rI))
    (hφ : Sm φ) (hb : ∀ k, ∃ B, RightDerivativesBounded₂ k B φ) : Sm ψ ∧ ∀ k, ∃ B, RightDerivativesBounded₂ k B ψ := by
  have Uo := isOpen_range_archimedeanMatrix (K := K) (n := n)
  have o1 := one_mem_U (K := K) (n := n)
  refine ⟨fun g => ((hφ (s g)).comp hT hm).congr (h g), fun k => ?_⟩
  obtain ⟨B, hB⟩ := hb k
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 1)
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i T 1‖
  have D1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨k.factorial * B * D ^ k, fun i hi g => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i Uo o1, iteratedFDerivWithin_congr (h g) o1 i]
  have := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := ∞) (n := i) (C := B) (D := D) (x := 1) (hφ (s g)) hT
    (by exact_mod_cast le_top) Uo.uniqueDiffOn Uo.uniqueDiffOn hm o1 (fun j hj => by
      rw [h1, iteratedFDerivWithin_of_isOpen j Uo o1]; exact hB j (hj.trans hi) _) (fun j j1 hj => by
      rw [iteratedFDerivWithin_of_isOpen j Uo o1]
      have a : ‖iteratedFDeriv ℝ j T 1‖ ≤ D := by
        refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i T 1‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 (by omega))
      exact a.trans (le_self_pow₀ D1 (by omega)))
  refine this.trans ?_
  have f1 : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hi
  have f2 : D ^ i ≤ D ^ k := pow_le_pow_right₀ D1 hi
  have : 0 ≤ D ^ i := by positivity
  gcongr
theorem smooth_rightDerivativesBounded_rightTranslate (x : ArchimedeanGL₃ K n) (a : GF K n) {φ : G K n → ℂ} (hφ : Sm φ) (hb : ∀ k, ∃ B, RightDerivativesBounded₂ k B φ) :
    Sm (SymplecticTransfer.rt (x, a) φ) ∧ ∀ k, ∃ B, RightDerivativesBounded₂ k B (SymplecticTransfer.rt (x, a) φ) := by
  have hm : MapsTo (fun M => rI x⁻¹ * M * rI x) (range rI) (range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n)) := by
    rintro _ ⟨h, rfl⟩; exact ⟨x⁻¹ * h * x, by simp only [map_mul]⟩
  refine smooth_rightDerivativesBounded_comp (T := fun M => rI x⁻¹ * M * rI x) ?_ hm ?_ (fun g => g * (x, a)) ?_ hφ hb
  · exact ((contDiff_const.mul contDiff_id).mul contDiff_const).contDiffOn
  · simp only [mul_one, ← map_mul, inv_mul_cancel, map_one]
  · rintro g _ ⟨h, rfl⟩
    have e : rI x⁻¹ * rI h * rI x = rI (x⁻¹ * h * x) := by simp only [map_mul]
    simp only [Function.comp, e, localChart_archimedeanMatrix, SymplecticTransfer.rt]
    congr 1
    simp only [mul_assoc]
    congr 1
    exact Prod.ext (by simp [mul_assoc]) (by simp)
end RankinSelbergTheory.L2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG φK AdeleRingProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH rG AdelicColumnRadical adelicUnipotentRadicalGL₂ mem_adelicColumnRadical mem_adelicUnipotentRadicalGL sA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (K n) in
def LongWeylElement₂ : G K n := rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K)
theorem jG_starA (g : G K n) : jG (adelicOuterInvolution g) = SymplecticTransfer.starGL (jG g) := by
  have e : tG (SymplecticTransfer.starGL (jG g)) = adelicOuterInvolution g :=
    Prod.ext (Prod.ext (funext fun w => SymplecticTransfer.map_starGL _ _) (funext fun w => SymplecticTransfer.map_starGL _ _)) (SymplecticTransfer.map_starGL _ _)
  rw [← e, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
theorem jG_Jg_eq_Jn : jG (LongWeylElement₂ K n) = SymplecticTransfer.Jn n _ := (LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map _).trans (SymplecticTransfer.map_antidiagonalMatrix _)
theorem Jg_mul_self : LongWeylElement₂ K n * LongWeylElement₂ K n = 1 := by rw [LongWeylElement₂, ← map_mul, SymplecticTransfer.Jn_mul_self_eq_one, map_one]
theorem jG_iT_eq_invT (g : G K n) : jG (iT g) = SymplecticTransfer.invTranspose (jG g) := Units.ext (by
  rw [show (jG (iT g)).val = adelicMatrixHom₂ (iT g) from rfl, vG_iT_eq_transpose]
  exact congrArg (fun M => Mᵀ) (congrArg Units.val (map_inv jG g)))
theorem star_eq_longWeylElement_conj_inverseTranspose (x : G K n) : adelicOuterInvolution x = LongWeylElement₂ K n * iT x * LongWeylElement₂ K n := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
  rw [map_mul, map_mul, jG_starA, SymplecticTransfer.starGL_eq, jG_Jg_eq_Jn, jG_iT_eq_invT])
theorem iT_eq_Jg_mul_starA_mul_Jg (x : G K n) : iT x = LongWeylElement₂ K n * adelicOuterInvolution x * LongWeylElement₂ K n := by
  rw [star_eq_longWeylElement_conj_inverseTranspose, ← mul_assoc, ← mul_assoc, Jg_mul_self, one_mul, mul_assoc, Jg_mul_self, mul_one]
def e1 : GG K n ≃ₜ* GG K n := restrictContinuousMulEquiv adelicOuterInvolutionEquiv fun g => by
  change _ ↔ adelicOuterInvolution g ∈ _
  rw [mem_normOneSubgroup, mem_normOneSubgroup, adelicDet_adelicOuterInvolution, ideleNorm_inv, inv_eq_one]
theorem e1_val (u : GG K n) : (e1 u).1 = adelicOuterInvolution u.1 := rfl
theorem jH_e1_eq_starGL (u : GG K n) : jH (e1 u) = SymplecticTransfer.starGL (jH u) := jG_starA u.1
theorem e1_e1 (u : GG K n) : e1 (e1 u) = u := Subtype.ext (adelicOuterInvolution_involutive _)
theorem e1_Γ (u : GG K n) : u ∈ Γ1 K (Fin n) ↔ e1 u ∈ Γ1 K (Fin n) := by
  have h : ∀ u : GG K n, u ∈ Γ1 K (Fin n) → e1 u ∈ Γ1 K (Fin n) := fun u hu => by
    obtain ⟨γ, e⟩ := mem_Γ1.1 hu
    exact mem_Γ1.2 ⟨SymplecticTransfer.starGL γ, by rw [e1_val, ← e, adelicOuterInvolution_rational]⟩
  exact ⟨h u, fun e => e1_e1 u ▸ h _ e⟩
theorem e1_avg {U U' : Subgroup (GG K n)} [LocallyCompactSpace U] [LocallyCompactSpace U'] (hU : ∀ u, u ∈ U ↔ e1 u ∈ U') {ν : Measure U} {E : Set U}
    (q : SymplecticTransfer.IsQ (Γ1 K (Fin n)) U ν E) : ∃ ν' E', SymplecticTransfer.IsQ (Γ1 K (Fin n)) U' ν' E' ∧ ∀ F : U' → ℂ,
      ∫ u in E, F ⟨e1 u.1, (hU _).1 u.2⟩ ∂ν = ∫ v in E', F v ∂ν' :=
  ⟨_, _, q.iso (restrictContinuousMulEquiv e1 hU) fun u => e1_Γ u.1, fun F => (setInt_iso (restrictContinuousMulEquiv e1 hU) F).symm⟩
theorem rad_e1 {b : Fin n} (hb : ∃ c, b < c) : ∃ b' : Fin n, (∃ c, b' < c) ∧ ∀ u : GG K n,
    u ∈ adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b) ↔ e1 u ∈ adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b') := by
  obtain ⟨c, hc⟩ := hb
  have hc' : (b : ℕ) < c := hc
  have := c.2
  let b' : Fin n := ⟨n - 2 - b, by omega⟩
  have k : ∀ c c' : Fin n, (c : ℕ) + c' + 2 = n → ∀ u : GG K n,
      u ∈ adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc c) → e1 u ∈ adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc c') := fun c c' e u hu => by
    have h : ∀ i j : Fin n, LocalHarmonicAnalysis.CuspFormDecay.wc c' i ≤ LocalHarmonicAnalysis.CuspFormDecay.wc c' j → LocalHarmonicAnalysis.CuspFormDecay.wc c j.rev ≤ LocalHarmonicAnalysis.CuspFormDecay.wc c i.rev := fun i j => by
      have := i.2; have := j.2
      simp only [LocalHarmonicAnalysis.CuspFormDecay.wc, Fin.le_def, Fin.val_rev]
      split_ifs <;> omega
    rw [mem_adelicUnipotentRadicalGL, jH_e1_eq_starGL]
    exact SymplecticTransfer.E6.rad_star h (mem_adelicUnipotentRadicalGL.1 hu)
  have e1' := k b b' (by simp only [b']; omega)
  have e2 := k b' b (by simp only [b']; omega)
  exact ⟨b', ⟨⟨n - 1, by omega⟩, by simp only [Fin.lt_def, b']; omega⟩, fun u =>
    ⟨e1' u, fun h => e1_e1 u ▸ e2 _ h⟩⟩
theorem ti_eq_apply_starA_mul_Jg {φ : G K n → ℂ} (hφ : Au φ) (x : G K n) : ti φ x = φ (adelicOuterInvolution x * LongWeylElement₂ K n) := by
  rw [ti, iT_eq_Jg_mul_starA_mul_Jg, mul_assoc, LongWeylElement₂, hφ.inv]
theorem ti_mul_eq_apply_e1_mul {φ : G K n → ℂ} (hφ : Au φ) (u : GG K n) (g : G K n) :
    ti φ (u.1 * g) = φ ((e1 u).1 * (LongWeylElement₂ K n * iT g)) := by
  rw [ti, adelicInvTranspose_mul, iT_eq_Jg_mul_starA_mul_Jg, mul_assoc, mul_assoc, LongWeylElement₂, hφ.inv, e1_val]
theorem csp_res1_rt_ti {φ : G K n → ℂ} (hφ : Cu φ) (g : G K n) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.HasVanishingConstantTerms₂ (res1 (SymplecticTransfer.rt g (ti φ))) := by
  intro b hb ν E q y
  obtain ⟨b', hb', hU⟩ := rad_e1 (K := K) hb
  obtain ⟨ν', E', q', h⟩ := e1_avg hU q
  have z := hφ.cuspidalTranslate (LongWeylElement₂ K n * iT (y.1 * g)) b' hb' ν' E' q' 1
  have h2 := h fun v => res1 (SymplecticTransfer.rt (LongWeylElement₂ K n * iT (y.1 * g)) φ) (v.1 * 1)
  rw [← h2] at z
  rw [← z]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change ti φ ((u.1 * y).1 * g) = φ ((⟨e1 u.1, _⟩ * 1 : GG K n).1 * _)
  have := ti_mul_eq_apply_e1_mul hφ.toAu u.1 (y.1 * g)
  simpa [mul_assoc] using this
theorem mem_unipotent_iff_unitriangular₂ {u : GG K n} : u ∈ AdelicColumnRadical n K 1 ↔ SymplecticTransfer.UniT (jH u) := by
  rw [mem_adelicColumnRadical]
  constructor
  · intro h i j hij
    exact (h i j (.inl hij)).trans (by simp [one_apply, eq_comm])
  · intro h i j hij
    have : j ≤ i := by
      rcases hij with a | a
      · exact a
      · have : (j : ℕ) = 0 := by omega
        exact Fin.le_def.2 (by omega)
    exact (h i j this).trans (by simp [one_apply, eq_comm])
theorem mem_subgroup_iff_inverseTranspose_mem (u : GG K n) : u ∈ AdelicColumnRadical n K 1 ↔ e1 u ∈ AdelicColumnRadical n K 1 := by
  have h : ∀ u : GG K n, u ∈ AdelicColumnRadical n K 1 → e1 u ∈ AdelicColumnRadical n K 1 := fun u hu => by
    rw [mem_unipotent_iff_unitriangular₂, jH_e1_eq_starGL]; exact (mem_unipotent_iff_unitriangular₂.1 hu).star
  exact ⟨h u, fun e => e1_e1 u ▸ h _ e⟩
theorem sA_e1 {u : GG K n} (hu : u ∈ AdelicColumnRadical n K 1) : sA (e1 u) = -sA u := by
  rw [sA, jH_e1_eq_starGL]; exact SymplecticTransfer.superdiagonalSum_starGL (mem_unipotent_iff_unitriangular₂.1 hu)
theorem whittakerCoeff_inverseTranspose {φ : G K n → ℂ} (hφ : Au φ) {χ : AddChar (AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (g : G K n) :
    PartialWhittakerCoefficient χ⁻¹ 1 (ti φ) g = PartialWhittakerCoefficient χ 1 φ (LongWeylElement₂ K n * iT g) := by
  obtain ⟨ν', E', q', h⟩ := e1_avg (U := AdelicColumnRadical n K 1) (U' := AdelicColumnRadical n K 1) mem_subgroup_iff_inverseTranspose_mem (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV 1)
  let Φ : GG K n → ℂ := res1 (SymplecticTransfer.rt (LongWeylElement₂ K n * iT g) φ)
  have hΦ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Aut Φ := ⟨(hφ.cont.comp ((continuous_subtype_val).mul continuous_const)), fun γ x => by
    show φ (rationalToAdelicGL₄ K _ γ * x.1 * _) = φ (x.1 * _)
    rw [mul_assoc, hφ.inv]⟩
  let f : AdelicColumnRadical n K 1 → ℂ := fun v => Φ (v.1 * 1) * conj (χ (sA v.1))
  have h2 := h f
  have h3 := q'.integral_eq (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV 1) (f := f) fun γ a u => by
    simpa [f] using LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicWhittakerIntegrand_rational_mul hχ hΦ 1 _ a γ.2 _ u.2
  have h4 : PartialWhittakerCoefficient χ 1 φ (LongWeylElement₂ K n * iT g) = ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1, f u ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1 := WK_eq_Wk_res1_rt χ 1 φ _
  rw [h4, ← h3, ← h2, PartialWhittakerCoefficient]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show ti φ (u.1.1 * g) * conj (χ⁻¹ (sA u.1)) = φ ((e1 u.1 * 1).1 * _) * conj (χ (sA (e1 u.1)))
  rw [sA_e1 u.2, AddChar.inv_apply, ti_mul_eq_apply_e1_mul hφ, mul_one]
end RankinSelbergTheory.L2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG φK AdeleRingProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH rG AdelicColumnRadical sA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Tr : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n where
  toFun M := (fun w => (M.1 w)ᵀ, fun w => (M.2 w)ᵀ)
  map_add' a b := Prod.ext (funext fun w => transpose_add _ _) (funext fun w => transpose_add _ _)
  map_smul' c a := Prod.ext (funext fun w => Matrix.ext fun i j => rfl) (funext fun w => Matrix.ext fun i j => rfl)
def tau (M : ArchimedeanMatrixAlgebra₂ K n) : ArchimedeanMatrixAlgebra₂ K n := Tr (Ring.inverse M)
theorem ringInverse_archimedeanMatrix (h : ArchimedeanGL₃ K n) : Ring.inverse (rI h) = rI h⁻¹ := by
  rw [← MonoidHom.coe_toHomUnits (rI : ArchimedeanGL₃ K n →* ArchimedeanMatrixAlgebra₂ K n) h, Ring.inverse_unit, ← map_inv, MonoidHom.coe_toHomUnits]
theorem inverseTranspose_archimedeanMatrix (h : ArchimedeanGL₃ K n) : tau (rI h) = rI (iT ((h, 1) : G K n)).1 := by
  rw [tau, ringInverse_archimedeanMatrix, inverseTranspose_eq_components]
  exact Prod.ext (funext fun w => Matrix.ext fun i j => rfl) (funext fun w => Matrix.ext fun i j => rfl)
theorem tau_one : tau (1 : ArchimedeanMatrixAlgebra₂ K n) = 1 := by
  have := inverseTranspose_archimedeanMatrix (1 : ArchimedeanGL₃ K n)
  rw [archimedeanMatrix_one₂] at this
  rw [this, show ((1 : ArchimedeanGL₃ K n), (1 : GF K n)) = (1 : G K n) from rfl, show iT (1 : G K n) = 1 from map_one iTE]
  exact archimedeanMatrix_one₂
theorem tau_smooth : ContDiffOn ℝ ∞ (tau : ArchimedeanMatrixAlgebra₂ K n → ArchimedeanMatrixAlgebra₂ K n) (range rI) := by
  rintro _ ⟨h, rfl⟩
  have a := contDiffAt_ringInverse (n := ∞) ℝ ((rI : ArchimedeanGL₃ K n →* ArchimedeanMatrixAlgebra₂ K n).toHomUnits h)
  rw [MonoidHom.coe_toHomUnits] at a
  exact ((LinearMap.toContinuousLinearMap (Tr (K := K) (n := n))).contDiff.contDiffAt.comp _ a).contDiffWithinAt
theorem inverseTranspose_one₄ {A : Type} [CommRing A] : SymplecticTransfer.invTranspose (1 : GL (Fin n) A) = 1 := Units.ext (by simp [SymplecticTransfer.invTranspose])
theorem iT_inl_eq_inl (h : ArchimedeanGL₃ K n) : iT ((h, 1) : G K n) = ((iT ((h, 1) : G K n)).1, 1) :=
  Prod.ext rfl (by rw [inverseTranspose_eq_components]; exact inverseTranspose_one₄)
theorem iT_inr_eq_inr (a : GF K n) : iT ((1, a) : G K n) = (1, (iT ((1, a) : G K n)).2) :=
  Prod.ext (by
    rw [inverseTranspose_eq_components]
    exact Prod.ext (funext fun w => inverseTranspose_one₄) (funext fun w => inverseTranspose_one₄)) rfl
theorem sm_ti_and_exists_sem_ti {φ : G K n → ℂ} (hφ : Sm φ) (hb : ∀ k, ∃ B, RightDerivativesBounded₂ k B φ) : Sm (ti φ) ∧ ∀ k, ∃ B, RightDerivativesBounded₂ k B (ti φ) := by
  refine smooth_rightDerivativesBounded_comp tau_smooth ?_ tau_one iT ?_ hφ hb
  · rintro _ ⟨h, rfl⟩; exact ⟨_, (inverseTranspose_archimedeanMatrix h).symm⟩
  · rintro g _ ⟨h, rfl⟩
    simp only [Function.comp, inverseTranspose_archimedeanMatrix, localChart_archimedeanMatrix, ti, adelicInvTranspose_mul]
    rw [← iT_inl_eq_inl]
theorem smoothCuspidal_comp_inverseTranspose {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) : IsSmoothBoundedCuspidal (ti φ) where
  cont := h.cont.comp continuous_adelicInvTranspose
  inv γ g := by simp only [ti, adelicInvTranspose_mul, iT_ratG, h.inv]
  cuspidalTranslate := csp_res1_rt_ti h.toCu
  sm := (sm_ti_and_exists_sem_ti h.sm h.bd).1
  lev := by
    obtain ⟨U, Uo, hU⟩ := h.lev
    let p : GF K n →* GF K n :=
      { toFun := fun a => (iT ((1, a) : G K n)).2
        map_one' := congrArg Prod.snd (map_one iTE)
        map_mul' := fun a b => by
          rw [← Prod.snd_mul, ← adelicInvTranspose_mul]
          congr 2
          exact Prod.ext (by simp) rfl }
    have pc : Continuous p := continuous_snd.comp (continuous_adelicInvTranspose.comp (continuous_const.prodMk continuous_id))
    refine ⟨U.comap p, Uo.preimage pc, fun u hu g => ?_⟩
    simp only [ti, adelicInvTranspose_mul]
    rw [iT_inr_eq_inr]
    exact hU _ hu _
  bd := (sm_ti_and_exists_sem_ti h.sm h.bd).2
theorem smoothCuspidal_rightTranslate {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) (x : G K n) : IsSmoothBoundedCuspidal (SymplecticTransfer.rt x φ) where
  cont := h.cont.comp (continuous_mul_const x)
  inv γ g := by simp only [SymplecticTransfer.rt, mul_assoc, h.inv]
  cuspidalTranslate g := by
    have := h.cuspidalTranslate (g * x)
    convert this using 2
    funext y
    show φ (y * g * x) = φ (y * (g * x))
    rw [mul_assoc]
  sm := (smooth_rightDerivativesBounded_rightTranslate x.1 x.2 h.sm h.bd).1
  lev := by
    obtain ⟨U, Uo, hU⟩ := h.lev
    refine ⟨U.comap (MulAut.conj x.2⁻¹).toMonoidHom, Uo.preimage ?_, fun u hu g => ?_⟩
    · exact (continuous_const.mul continuous_id).mul continuous_const
    · have e : ((1, u) : G K n) * x = x * (1, (MulAut.conj x.2⁻¹).toMonoidHom u) :=
        Prod.ext (by simp) (by simp [mul_assoc])
      simp only [SymplecticTransfer.rt, mul_assoc, e]
      rw [← mul_assoc]
      exact hU _ hu _
  bd := (smooth_rightDerivativesBounded_rightTranslate x.1 x.2 h.sm h.bd).2
theorem lc_star (φ : G K n → ℂ) (g : G K n) : lc (star φ) g = Complex.conjLIE ∘ lc φ g := rfl
theorem sc_star {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) : IsSmoothBoundedCuspidal (star φ) where
  cont := h.cont.star
  inv γ g := by simp only [Pi.star_apply, h.inv]
  cuspidalTranslate g := fun b hb ν E q y => by
    have := h.cuspidalTranslate g b hb ν E q y
    have e := integral_conj (μ := ν.restrict E) (f := fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b) => res1 (SymplecticTransfer.rt g φ) (u.1 * y))
    rw [this, map_zero] at e
    exact e
  sm g := by rw [lc_star]; exact Complex.conjCLE.contDiff.comp_contDiffOn (h.sm g)
  lev := by
    obtain ⟨U, Uo, hU⟩ := h.lev
    exact ⟨U, Uo, fun u hu g => by simp only [Pi.star_apply, hU u hu]⟩
  bd k := by
    obtain ⟨B, hB⟩ := h.bd k
    exact ⟨B, fun i hi g => by
      rw [lc_star, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]; exact hB i hi g⟩
theorem WK_inv_star_eq_conj (φ : G K n → ℂ) {χ : AddChar (AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (g : G K n) :
    PartialWhittakerCoefficient χ⁻¹ 1 (star φ) g = conj (PartialWhittakerCoefficient χ 1 φ g) := by
  rw [PartialWhittakerCoefficient, PartialWhittakerCoefficient, ← integral_conj]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show star (φ (u.1.1 * g)) * conj (χ⁻¹ (sA u.1)) = conj (φ (u.1.1 * g) * conj (χ (sA u.1)))
  rw [AddChar.inv_apply, hχ.neg, map_mul]
  rfl
theorem χb_not (b : Bool) : χb K (!b) = (χb K b)⁻¹ := by cases b <;> simp [χb]
theorem ps_χb (b : Bool) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter (χb K b) := by
  cases b
  · have h := LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK (F := K)
    exact ⟨h.cont.comp continuous_neg, fun x => h.nrm _, fun q => by
      simp only [χb, Bool.false_eq_true, if_false]
      rw [AddChar.inv_apply, ← map_neg, h.rat], fun x e => h.nd x fun y => by simpa [χb] using e (-y)⟩
  · exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK
theorem inv : Inv := fun K _ _ m φ h => ⟨smoothCuspidal_comp_inverseTranspose h, sc_star h, smoothCuspidal_rightTranslate h, fun b g => by
  rw [χb_not]
  exact ⟨whittakerCoeff_inverseTranspose h.toAu (ps_χb b) g, WK_inv_star_eq_conj φ (ps_χb b) g⟩⟩
end RankinSelbergTheory.L2
end
end
