import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.PeriodicMeanZeroBound
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row row_le row_surj row_eq row_ne row_one)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ Δ V : Subgroup H} [Countable Γ] [Countable Δ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {D D' : Set H} {ι : Type} {η : ι → H}
theorem lintegral_unfolding_fundamentalDomain (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Δ D' μ) (hle : Δ ≤ Γ) (hr : RepsOf Γ Δ η)
    {f : H → ℝ≥0∞} (hm : Measurable f) (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) :
    ∫⁻ z in D', f z ∂μ = ∫⁻ z in D, ∑' i, f (η i * z) ∂μ := by
  have := hr.countable
  obtain ⟨h1, h2⟩ := fd_sub hD hle hr
  rw [hD'.setLIntegral_eq h1 f fun γ x => hf _ γ.2 x, lintegral_iUnion₀ (fun i => hD.nullMeasurableSet_smul _) h2,
    lintegral_tsum (f := fun i z => f (η i * z)) fun i => (hm.comp (measurable_const_mul _)).aemeasurable]
  simp only [lint_smul]
theorem setIntegral_eq_setIntegral_tsum (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Δ D' μ) (hle : Δ ≤ Γ) (hr : RepsOf Γ Δ η)
    {f : H → ℂ} (hm : Measurable f) (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) (hi : IntegrableOn f D' μ) :
    ∫ z in D', f z ∂μ = ∫ z in D, ∑' i, f (η i * z) ∂μ := by
  have := hr.countable
  obtain ⟨h1, h2⟩ := fd_sub hD hle hr
  have k := lintegral_unfolding_fundamentalDomain hD hD' hle hr (f := fun z => ‖f z‖ₑ) hm.enorm fun δ a z => by rw [hf δ a]
  have hI := (hD'.integrableOn_iff h1 (f := f) fun γ x => hf _ γ.2 x).1 hi
  rw [hD'.setIntegral_eq h1 fun γ x => hf _ γ.2 x, integral_iUnion_ae (fun i => hD.nullMeasurableSet_smul _) h2 hI,
    integral_tsum (f := fun i z => f (η i * z)) (fun i => (hm.comp (measurable_const_mul _)).aestronglyMeasurable)]
  · simp only [int_smul]
  · rw [← lintegral_tsum (f := fun i z => ‖f (η i * z)‖ₑ) fun i => (hm.comp (measurable_const_mul _)).enorm.aemeasurable]
    exact k ▸ hi.2.ne
theorem integral_left_average_fundamentalDomain [LocallyCompactSpace V] (hD : IsFundamentalDomain Δ D μ) {ν E} (q : IsQ Δ V ν E)
    (hn : ∀ δ ∈ Δ, ∀ u, u ∈ V ↔ δ * u * δ⁻¹ ∈ V) {f : H → ℂ} (hm : Measurable f)
    (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) (hi : IntegrableOn f D μ) :
    ∫ z in D, ∫ e in E, f (e.1 * z) ∂ν ∂μ = ∫ z in D, f z ∂μ := by
  have := q.prob
  have m : Measurable fun p : H × V => f (p.2.1 * p.1) := hm.comp (by fun_prop)
  have e : ((μ.restrict D).prod (ν.restrict E)).map (fun p : H × V => f (p.2.1 * p.1)) = (μ.restrict D).map f := by
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
      lintegral_map (measurable_one.indicator hs) m, lintegral_map (measurable_one.indicator hs) hm,
      lintegral_prod (fun p : H × V => s.indicator 1 (f (p.2.1 * p.1))) ((measurable_one.indicator hs).comp m).aemeasurable]
    exact LocalHarmonicAnalysis.Four.lintegral_average_fundamentalDomain hD q hn (f := fun z => s.indicator 1 (f z)) ((measurable_one.indicator hs).comp hm)
      fun δ a z => by rw [hf δ a]
  have i : Integrable (fun p : H × V => f (p.2.1 * p.1)) ((μ.restrict D).prod (ν.restrict E)) := by
    have := (integrable_map_measure (g := id) (f := f) (μ := μ.restrict D) aestronglyMeasurable_id hm.aemeasurable).2 hi
    rw [← e] at this
    exact (integrable_map_measure (g := id) aestronglyMeasurable_id m.aemeasurable).1 this
  rw [← integral_prod _ i]
  have a := integral_map (μ := μ.restrict D) (f := id) hm.aemeasurable aestronglyMeasurable_id
  rw [← e, integral_map m.aemeasurable aestronglyMeasurable_id] at a
  exact a
theorem isQ_map {U' : Subgroup H} [MeasurableSpace U'] [BorelSpace U'] {Γ' V : Subgroup U'} [LocallyCompactSpace V]
    {ν E} (q : IsQ Γ' V ν E) (hΔ : ∀ u ∈ V, u.1 ∈ Δ ↔ u ∈ Γ') : ∃ ν' E', IsQ Δ (V.map U'.subtype) ν' E' ∧
      (∀ f : H → ℝ≥0∞, ∫⁻ e in E', f e.1 ∂ν' = ∫⁻ e in E, f e.1.1 ∂ν) ∧
      ∀ f : H → ℂ, ∫ e in E', f e.1 ∂ν' = ∫ e in E, f e.1.1 ∂ν := by
  have hm : ∀ w : V.map U'.subtype, (⟨w.1, Subgroup.map_subtype_le V w.2⟩ : U') ∈ V := fun ⟨_, x, a, rfl⟩ => a
  let φ : V ≃ₜ* V.map U'.subtype :=
    { toFun := fun v => ⟨v.1.1, v.1, v.2, rfl⟩
      invFun := fun w => ⟨⟨w.1, Subgroup.map_subtype_le V w.2⟩, hm w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have := q.1
  obtain ⟨K, hK, hE⟩ := q.2.2.2
  refine ⟨ν.map φ.toHomeomorph, φ.toHomeomorph '' E, ⟨φ.isHaarMeasure_map ν,
    q.2.1.image_of_equiv φ.toHomeomorph.toEquiv ?_
    ⟨fun γ => ⟨φ.symm γ.1, (hΔ _ (φ.symm γ.1).2).1 γ.2⟩, fun γ => ⟨φ γ.1, (hΔ _ γ.1.2).2 γ.2⟩, fun γ => rfl, fun γ => rfl⟩
    (fun γ u => rfl), ?_, φ '' K, hK.image φ.continuous, Set.image_mono hE⟩, fun f => ?_, fun f => ?_⟩
  · exact (MeasurePreserving.symm φ.toHomeomorph.toMeasurableEquiv
      ⟨φ.toHomeomorph.measurable, rfl⟩).quasiMeasurePreserving
  · rw [φ.toHomeomorph.measurableEmbedding.map_apply, φ.toHomeomorph.injective.preimage_image, q.2.2.1]
  · rw [φ.toHomeomorph.measurableEmbedding.restrict_map, φ.toHomeomorph.measurableEmbedding.lintegral_map,
      φ.toHomeomorph.injective.preimage_image]; rfl
  · rw [φ.toHomeomorph.measurableEmbedding.setIntegral_map, φ.toHomeomorph.injective.preimage_image]; rfl
end abs
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {b c : Fin n} {χ : AddChar (AdeleRingProduct F) ℂ} {Φ : G F n → ℂ}
def IsMirabolicAutomorphic (Φ : G F n → ℂ) : Prop := Continuous Φ ∧ ∀ γ ∈ rowGrp n (n - 1) F, ∀ g, Φ ((rG γ : GG F n).1 * g) = Φ g
theorem mirabolicAutomorphic_of_continuous_of_invariant (h : Continuous Φ) (h' : IsMirabolicRationalInvariant Φ) : IsMirabolicAutomorphic Φ := ⟨h, fun γ a g => h' _ ⟨γ, a, rfl⟩ g⟩
theorem pa_of_au (h : Au Φ) : IsMirabolicAutomorphic Φ := ⟨h.cont, fun γ _ g => h.inv γ g⟩
theorem W_cont (h : IsNondegenerateAdeleCharacter χ) (hΦ : Continuous Φ) (k) : Continuous (PartialWhittakerCoefficient χ k Φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV k) ((hΦ.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).mul
    continuous_fst)).mul
    (Complex.continuous_conj.comp (h.cont.comp (sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem whittakerIntegrand_rational_invariant (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) {k k'} (g) : ∀ γ ∈ Γ1 F (Fin n), γ ∈ AdelicColumnRadical n F k → ∀ u ∈ AdelicColumnRadical n F k',
    Φ ((γ * u).1 * g) * conj (χ (sA (γ * u))) = Φ (u.1 * g) * conj (χ (sA u)) := fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 a
  rw [Subgroup.coe_mul, mul_assoc, hΦ.2 _ (rat_N d), sA_mul d hu, sA_rat, AddChar.map_add_eq_mul, h.rat, one_mul]
theorem W_V (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) {k} {v} (hv : v ∈ AdelicColumnRadical n F k) (g) : PartialWhittakerCoefficient χ k Φ (v.1 * g) = χ (sA v) * PartialWhittakerCoefficient χ k Φ g := by
  rw [PartialWhittakerCoefficient, PartialWhittakerCoefficient, ← (qV k).integral_mul_right (f := fun u => Φ (u.1.1 * g) * conj (χ (sA u.1)))
    (fun γ a u => whittakerIntegrand_rational_invariant h hΦ g _ a γ.2 _ u.2) ⟨v, hv⟩, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, sA_mul u.2 hv, AddChar.map_add_eq_mul, map_mul, mul_assoc]
  have : χ (sA v) * conj (χ (sA v)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  linear_combination (-Φ (u.1.1 * (v.1 * g)) * conj (χ (sA u.1))) * this
theorem W_top (Φ : G F n → ℂ) : PartialWhittakerCoefficient χ n Φ = Φ := funext fun g => by
  rw [WK_eq_Wk_res1_rt, LocalHarmonicAnalysis.StrongMultiplicityOne₂.W_top]; exact congrArg Φ (one_mul g)
theorem W_conj (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) {k} (hk : k ≤ n - 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n k F) (g) :
    PartialWhittakerCoefficient χ k Φ ((rG γ : GG F n).1 * g) = ∫ u in ColumnRadicalFundamentalDomain n F k, Φ (u.1.1 * g) *
      conj (χ (sA (rG γ * u.1 * (rG γ)⁻¹))) ∂νV n F k := by
  rw [PartialWhittakerCoefficient, ← (qV k).integral_conj (qV k) (g := rG γ) (fun u => ⟨(inR_rat hγ).conj, fun e => by
      simpa [mul_assoc] using (inR_rat hγ).inv.conj e⟩) (fun u _ => conj_mem_iff (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.2 ⟨γ, rfl⟩) u)
    (f := fun u => Φ (u.1 * ((rG γ : GG F n).1 * g)) * conj (χ (sA u))) (whittakerIntegrand_rational_invariant h hΦ _)]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left, hΦ.2 _ (row_le hk hγ)]
theorem W_coef (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    PartialWhittakerCoefficient χ c Φ ((rG γ : GG F n).1 * g) =
      ∫ u in ColumnRadicalFundamentalDomain n F c, Φ (u.1.1 * g) * conj (ψ' χ b c (row b c γ) u.1) ∂νV n F c := by
  rw [W_conj h hΦ (by have := c.2; omega) hγ]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [sA_conj hbc hγ u.2, AddChar.map_add_eq_mul]; rfl
theorem W_row (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) {k} (hk : k + 1 ≤ n) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n k F) (g) :
    PartialWhittakerCoefficient χ (k + 1) Φ ((rG γ : GG F n).1 * g) = PartialWhittakerCoefficient χ (k + 1) Φ g := by
  rcases hk.eq_or_lt with e | l
  · rw [e, W_top]; exact hΦ.2 _ (row_le (by omega) hγ) g
  · have a := W_coef (b := ⟨k, by omega⟩) (c := ⟨k + 1, l⟩) h hΦ rfl (row_le (Nat.le_succ k) hγ) g
    rw [(row_one rfl (row_le (Nat.le_succ k) hγ)).2 hγ, ← W_coef h hΦ rfl (one_mem _), map_one] at a
    simpa using a
def hh (χ : AddChar (AdeleRingProduct F) ℂ) (Φ : G F n → ℂ) (b c : Fin n) (g : G F n) (x : IndexBelow c → AdeleRingProduct F) : ℂ :=
  PartialWhittakerCoefficient χ (c + 1) Φ ((sc b c x).1 * g)
theorem periodic_whittakerCoefficientTranslate (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) (g) : Per (hh χ Φ b c g) := by
  refine ⟨(W_cont h hΦ.1 _).comp ((continuous_subtype_val.comp sc_cont).mul continuous_const), fun q x => ?_⟩
  obtain ⟨γ, e⟩ := sc_rat (b := b) q
  have m := sc_mem hbc fun i => φK F (q i)
  rw [e] at m
  rw [hh, sc_add, Subgroup.coe_mul, mul_assoc, e, W_row h hΦ c.2 (rat_N m), hh]
theorem whittakerCoefficientTranslate_zero (g) : hh χ Φ b c g 0 = PartialWhittakerCoefficient χ (c + 1) Φ g := by
  rw [hh, show sc b c (0 : IndexBelow c → AdeleRingProduct F) = 1 from mul_eq_left.1 ((sc_add 0 0).symm.trans (by rw [add_zero]))]
  exact congrArg _ (one_mul g)
theorem fac (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) {u} (hu : u ∈ AdelicColumnRadical n F c) (g) :
    PartialWhittakerCoefficient χ (c + 1) Φ (u.1 * g) = ψ' χ b c 0 u * hh χ Φ b c g (pc c u) := by
  have m := sc_mem hbc (pc c u)
  have m1 := mul_mem hu (inv_mem m)
  have e : u = u * (sc b c (pc c u))⁻¹ * sc b c (pc c u) := by simp
  have m2 : u * (sc b c (pc c u))⁻¹ ∈ AdelicColumnRadical n F (c + 1) := mem_succ m1 (by
    have := columnCoord_mul m1 m
    rw [← e, columnCoord_columnSection hbc] at this
    exact left_eq_add.1 (this.trans (add_comm _ _)))
  have e2 : ψ' χ b c 0 (sc b c (pc c u)) = 1 := by
    rw [ψ', superdiagonalSum_eq_entry hbc (columnSection_mem_adelicUnipotentRadicalGL _)]; simp [dualCharacter_zero]
  conv_lhs => rw [e, Subgroup.coe_mul, mul_assoc, W_V h hΦ m2]
  conv_rhs => rw [e, ψ'_mul hbc _ m1 m, e2, ψ'_succ hbc _ m2, ← e, mul_one, hh]
def cf (χ : AddChar (AdeleRingProduct F) ℂ) (Φ : G F n → ℂ) (b c : Fin n) (g : G F n) (ξ : IndexBelow c → F) : ℂ :=
  ∫ u in ColumnRadicalFundamentalDomain n F c, conj (ch χ ξ (pc c u.1)) * hh χ Φ b c g (pc c u.1) ∂νV n F c
theorem inv1 (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) (ξ g) : ∀ γ ∈ Γ1 F (Fin n), γ ∈ AdelicColumnRadical n F c →
    ∀ u ∈ AdelicColumnRadical n F c, Φ ((γ * u).1 * g) * conj (ψ' χ b c ξ (γ * u)) = Φ (u.1 * g) * conj (ψ' χ b c ξ u) :=
  fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 a
  rw [Subgroup.coe_mul, mul_assoc, hΦ.2 _ (rat_N d), ψ'_mul hbc _ d hu, ψ'_rat h, one_mul]
theorem integral_eq_integral_partialWhittakerCoefficient_succ (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) (g ξ) :
    ∫ u in ColumnRadicalFundamentalDomain n F c, Φ (u.1.1 * g) * conj (ψ' χ b c ξ u.1) ∂νV n F c =
      ∫ u in ColumnRadicalFundamentalDomain n F c, PartialWhittakerCoefficient χ (c + 1) Φ (u.1.1 * g) * conj (ψ' χ b c ξ u.1) ∂νV n F c := by
  rw [LocalHarmonicAnalysis.Four.avg (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _) (adelicColumnRadical_anti (Nat.le_succ c)) (fun x hx u hu => (inR_V hx).conj hu)
    (qV (c + 1)) (qV c) (D := fun z => Φ (z.1 * g) * conj (ψ' χ b c ξ z))
    ((hΦ.1.comp (continuous_subtype_val.mul continuous_const)).mul (Complex.continuous_conj.comp (ψ'_cont h ξ)))
    (inv1 h hΦ hbc ξ g)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : ∀ e : AdelicColumnRadical n F (c + 1), Φ ((e.1 * z.1).1 * g) * conj (ψ' χ b c ξ (e.1 * z.1)) =
      Φ (e.1.1 * (z.1.1 * g)) * conj (χ (sA e.1)) * conj (ψ' χ b c ξ z.1) := fun e => by
    rw [ψ'_mul hbc _ (adelicColumnRadical_anti (Nat.le_succ _) e.2) z.2, ψ'_succ hbc _ e.2, map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc]
  simp only [e]
  rw [integral_mul_const]; rfl
theorem fac' (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) {u} (hu : u ∈ AdelicColumnRadical n F c) (g ξ) :
    PartialWhittakerCoefficient χ (c + 1) Φ (u.1 * g) * conj (ψ' χ b c ξ u) = conj (ch χ ξ (pc c u)) * hh χ Φ b c g (pc c u) := by
  rw [fac h hΦ hbc hu g]
  have k : χ (sA u - en u b c) * conj (χ (sA u - en u b c)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  simp only [ψ', dualCharacter_zero, map_mul]
  linear_combination (hh χ Φ b c g (pc c u) * conj (ch χ ξ (pc c u))) * k
theorem coef_eq (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) (g ξ) :
    ∫ u in ColumnRadicalFundamentalDomain n F c, Φ (u.1.1 * g) * conj (ψ' χ b c ξ u.1) ∂νV n F c = cf χ Φ b c g ξ := by
  rw [integral_eq_integral_partialWhittakerCoefficient_succ h hΦ hbc]
  exact integral_congr_ae (.of_forall fun z => fac' h hΦ hbc z.2 g ξ)
theorem fourierCoeff_row_eq_partialWhittakerCoefficient (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    cf χ Φ b c g (row b c γ) = PartialWhittakerCoefficient χ c Φ ((rG γ : GG F n).1 * g) := by rw [W_coef h hΦ hbc hγ, coef_eq h hΦ hbc]
theorem fourierCoeff_zero_of_isMirabolicCuspidal (h : IsNondegenerateAdeleCharacter χ) (hΦ : IsMirabolicAutomorphic Φ) (h0 : IsMirabolicCuspidal χ Φ) (hbc : (c : ℕ) = b + 1) (g) : cf χ Φ b c g 0 = 0 := by
  rw [← coef_eq h hΦ hbc]; exact h0 b c hbc g
theorem mirabolicCuspidal_of_cusp (h : IsNondegenerateAdeleCharacter χ) (hΦ : Cu Φ) : IsMirabolicCuspidal χ Φ := fun b c hbc g => by
  have a : Aut (AutomorphicRepresentationsGL.res1 (rt g Φ)) := ⟨hΦ.cont.comp (continuous_subtype_val.mul continuous_const), fun γ x =>
    (congrArg Φ (mul_assoc _ _ _)).trans (hΦ.inv γ _)⟩
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.coef_eq h a hbc 1 0).trans (LocalHarmonicAnalysis.StrongMultiplicityOne₂.fourierCoeff_zero_of_vanishingConstantTerms h a (hΦ.cuspidalTranslate g) hbc 1)
  simp only [mul_one] at this
  exact this
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row row_le row_surj row_eq row_ne row_one)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply emb_det emb_sup)
variable {n m : ℕ} {F : Type} [Field F] [NumberField F] {χ : AddChar (AdeleRingProduct F) ℂ} {φ : G F m → ℂ}
theorem toAdelicGL_blockEmbedding (h : n ≤ m) (g : G F n) : jG (em h g) = emb h (jG g) := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
theorem em_rat (h : n ≤ m) (γ : GL (Fin n) F) : em h (rationalToAdelicGL₄ F _ γ) = rationalToAdelicGL₄ F _ (emb h γ) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext (Matrix.ext fun a b => by
    rw [toAdelicGL_blockEmbedding, emb_val, upperLeftEmbedMatrix_apply]
    show _ = φK F ((emb h γ).val a b)
    rw [emb_val, upperLeftEmbedMatrix_apply]
    split_ifs
    · rfl
    · rw [one_apply, one_apply]; split_ifs <;> simp))
theorem em_cont (h : n ≤ m) : Continuous (em h : G F n → _) := by
  have c : Continuous (upperLeftEmbedMatrix m : Matrix (Fin n) (Fin n) (AdeleRingProduct F) → _) := by unfold upperLeftEmbedMatrix; fun_prop
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact c.comp LocalHarmonicAnalysis.FlathNumberField.continuous_vG
  · refine (c.comp (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_inv)).congr fun g => ?_
    show _ = ((jG (em h g))⁻¹).val
    rw [← map_inv, ← map_inv]; rfl
theorem det_em (h : n ≤ m) (g : G F n) : AutomorphicRepresentationsGL.adelicDet (em h g) = AutomorphicRepresentationsGL.adelicDet g :=
  LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, toAdelicGL_blockEmbedding, emb_det])
theorem emb_row {A : Type} [CommRing A] (h : n ≤ m) {k} {γ : GL (Fin n) A} (hγ : γ ∈ rowGrp n k A) :
    emb h γ ∈ rowGrp m k A := fun i j hi hj => by
  show (emb h γ).val i j = _
  rw [emb_val, upperLeftEmbedMatrix_apply]
  split_ifs with e e' e'
  · exact (hγ _ _ hi hj).trans (if_pos (by simp [e']))
  · exact (hγ _ _ hi hj).trans (if_neg fun c => e' (Fin.ext (by simpa using c)))
  · rw [e', one_apply_eq]
  · exact one_apply_ne (Ne.symm e')
theorem emb_col {A : Type} [CommRing A] (h : n ≤ m) {k} {γ : GL (Fin n) A} (hγ : Col k γ) :
    Col k (emb h γ) := fun i j hi => by
  show (emb h γ).val i j = _
  rw [emb_val, upperLeftEmbedMatrix_apply]
  split_ifs with e e' e'
  · exact (hγ _ _ hi).trans (if_pos (by simp [e']))
  · exact (hγ _ _ hi).trans (if_neg fun c => e' (Fin.ext (by simpa using c)))
  · rw [e', one_apply_eq]
  · exact one_apply_ne (Ne.symm e')
def eH (h : n ≤ m) : GG F n →* GG F m := ((em h).comp (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype).codRestrict _ fun g =>
  AutomorphicRepresentationsGL.mem_normOneSubgroup.2 ((congrArg AutomorphicRepresentationsGL.abI (det_em h g.1)).trans (AutomorphicRepresentationsGL.mem_normOneSubgroup.1 g.2))
theorem subgroupBlockEmbedding_val (h : n ≤ m) (u : GG F n) : (eH h u).1 = em h u.1 := rfl
theorem jH_eH_eq_emb (h : n ≤ m) (u : GG F n) : jH (eH h u) = emb h (jH u) := toAdelicGL_blockEmbedding h u.1
theorem eH_mem_VV (h : n ≤ m) {k} {u : GG F n} (hu : u ∈ AdelicColumnRadical n F k) : eH h u ∈ AdelicColumnRadical m F k :=
  mem_adelicColumnRadical.2 (jH_eH_eq_emb h u ▸ emb_col h (mem_adelicColumnRadical.1 hu))
theorem superdiagonalSum_blockEmbedding (h : n ≤ m) (u : GG F n) : sA (eH h u) = sA u := by rw [sA, jH_eH_eq_emb, emb_sup, sA]
theorem en_eH_of_lt (h : n ≤ m) (u : GG F n) (a b : Fin m) (ha : a.val < n) (hb : b.val < n) :
    en (eH h u) a b = en u ⟨a, ha⟩ ⟨b, hb⟩ := by rw [en, jH_eH_eq_emb, emb_val, upperLeftEmbedMatrix_apply, dif_pos ⟨ha, hb⟩]; rfl
theorem symmetricIndexPair_blockEmbedding (h : n ≤ m) {b c : Fin n} (hbc : (c : ℕ) = b + 1) :
    IsRationalAdditiveSurjection (Γ1 F (Fin n)) (AdelicColumnRadical n F c) fun u => pc (c.castLE h) (eH h u.1) := by
  have e : ∀ u : GG F n, pc (c.castLE h) (eH h u) = fun i => pc c u ⟨⟨i.1, lt_trans i.2 c.2⟩, i.2⟩ := fun u =>
    funext fun i => en_eH_of_lt h u _ _ _ c.2
  have P := isRationalAdditiveSurjection_columnCoord (F := F) hbc
  simp only [e]
  refine ⟨continuous_pi fun i => (continuous_apply (⟨⟨i.1, lt_trans i.2 c.2⟩, i.2⟩ : IndexBelow c)).comp P.cont, fun u v => funext fun i => congrFun (P.add u v) _,
    fun γ a => ?_, fun x => ?_⟩
  · obtain ⟨q, hq⟩ := P.rat γ a
    exact ⟨_, funext fun i => congrFun hq _⟩
  · obtain ⟨u, hu⟩ := P.surj fun i => x ⟨i.1.castLE h, i.2⟩
    exact ⟨u, funext fun i => congrFun hu _⟩
theorem ψ'_one {b c : Fin n} (hbc : (c : ℕ) = b + 1) {u : GG F n} (hu : u ∈ AdelicColumnRadical n F c) :
    ψ' χ b c (row b c 1) u = χ (sA u) := by
  have := sA_conj hbc (one_mem _) hu
  rw [map_one, one_mul, inv_one, mul_one] at this
  conv_rhs => rw [this, AddChar.map_add_eq_mul]
  rfl
theorem fourierCoeff_row_one (h : IsNondegenerateAdeleCharacter χ) {Φ : G F n → ℂ} (hΦ : IsMirabolicAutomorphic Φ) {b c : Fin n} (hbc : (c : ℕ) = b + 1) (g) :
    cf χ Φ b c g (row b c 1) = PartialWhittakerCoefficient χ c Φ g := by
  rw [fourierCoeff_row_eq_partialWhittakerCoefficient h hΦ hbc (one_mem _), map_one]; exact congrArg _ (one_mul g)
theorem fourierCoeff_blockEmbedding (h : IsNondegenerateAdeleCharacter χ) (hφ : IsMirabolicAutomorphic φ) (l : n ≤ m) {A : G F n → ℂ} (hA : IsMirabolicAutomorphic A) {b c : Fin n} (hbc : (c : ℕ) = b + 1)
    (ih : ∀ x, PartialWhittakerCoefficient χ (c + 1) A x = PartialWhittakerCoefficient χ (c + 1) φ (em l x)) {ξ ξ'}
    (hξ : ∀ u ∈ AdelicColumnRadical n F c, ψ' χ b c ξ u = ψ' χ (b.castLE l) (c.castLE l) ξ' (eH l u)) (g) :
    cf χ A b c g ξ = cf χ φ (b.castLE l) (c.castLE l) (em l g) ξ' := by
  have hbc' : (c.castLE l : ℕ) = (b.castLE l) + 1 := hbc
  have p := periodic_whittakerCoefficientTranslate h hφ hbc' (em l g)
  rw [← coef_eq h hA hbc, integral_eq_integral_partialWhittakerCoefficient_succ h hA hbc, cf, ← periodic_mean_eq (qV c) (symmetricIndexPair_blockEmbedding l hbc) (qV (c.castLE l)) (isRationalAdditiveSurjection_columnCoord hbc')
    (f := fun x => conj (ch χ ξ' x) * hh χ φ (b.castLE l) (c.castLE l) (em l g) x)
    ⟨(Complex.continuous_conj.comp (h.continuous_dualCharacter _)).mul p.1, fun q x => by simp only [p.2, (h.per _).2]⟩]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have := fac' h hφ hbc' (eH_mem_VV l u.2) (em l g) ξ'
  refine Eq.trans ?_ this
  simp only [ih, hξ _ u.2, map_mul, subgroupBlockEmbedding_val, Fin.val_castLE]
theorem mirabolicAutomorphic_whittaker_blockEmbedding (h : IsNondegenerateAdeleCharacter χ) (hφ : IsMirabolicAutomorphic φ) (hn : 0 < n) (l : n < m) : IsMirabolicAutomorphic fun x => PartialWhittakerCoefficient χ n φ (em l.le x) := by
  refine ⟨(W_cont h hφ.1 n).comp (em_cont _), fun γ a g => ?_⟩
  have := W_row h hφ (k := n - 1) (by omega) (emb_row l.le a) (em l.le g)
  rw [show n - 1 + 1 = n by omega] at this
  simp only
  rw [map_mul, ← this]
  exact congrArg (fun x => PartialWhittakerCoefficient χ n φ (x * _)) (em_rat l.le γ)
theorem W_em (h : IsNondegenerateAdeleCharacter χ) (hφ : IsMirabolicAutomorphic φ) (l : n < m) (d : ℕ) : ∀ k, k + 1 + d = n → ∀ x,
    PartialWhittakerCoefficient χ (k + 1) (fun x => PartialWhittakerCoefficient χ n φ (em l.le x)) x = PartialWhittakerCoefficient χ (k + 1) φ (em l.le x) := by
  induction d with
  | zero => intro k hk x; rw [show k + 1 = n from hk, W_top]
  | succ d ih =>
    intro k hk x
    have hA := mirabolicAutomorphic_whittaker_blockEmbedding h hφ (by omega) l
    let b : Fin n := ⟨k, by omega⟩
    let c : Fin n := ⟨k + 1, by omega⟩
    have hbc : (c : ℕ) = b + 1 := rfl
    have hbc' : (c.castLE l.le : ℕ) = (b.castLE l.le) + 1 := rfl
    have := fourierCoeff_blockEmbedding h hφ l.le hA hbc (ih (k + 1) (by omega)) (ξ := row b c 1) (ξ' := LocalHarmonicAnalysis.Four.row _ _ 1)
      (fun u hu => by rw [ψ'_one hbc hu, ψ'_one hbc' (eH_mem_VV l.le hu), superdiagonalSum_blockEmbedding]) x
    rw [fourierCoeff_row_one h hA hbc, fourierCoeff_row_one h hφ hbc'] at this
    exact this
theorem isMirabolicCuspidal_whittaker_blockEmbedding (h : IsNondegenerateAdeleCharacter χ) (hφ : Cu φ) (l : n < m) : IsMirabolicCuspidal χ fun x => PartialWhittakerCoefficient χ n φ (em l.le x) := fun b c hbc g => by
  have p := pa_of_au hφ.toAu
  have hA := mirabolicAutomorphic_whittaker_blockEmbedding h p (by omega) l
  have hbc' : (c.castLE l.le : ℕ) = (b.castLE l.le) + 1 := hbc
  rw [coef_eq h hA hbc, fourierCoeff_blockEmbedding h p l.le hA hbc (W_em h p l (n - (c + 1)) c (by omega)) (ξ' := 0) fun u hu => by
    rw [ψ', ψ', dualCharacter_zero, dualCharacter_zero, superdiagonalSum_blockEmbedding, en_eH_of_lt l.le u _ _ b.2 c.2]; rfl]
  exact fourierCoeff_zero_of_isMirabolicCuspidal h p (mirabolicCuspidal_of_cusp h hφ) hbc' _
theorem expand (h : IsNondegenerateAdeleCharacter χ) (hφ : Cu φ) (hn : 0 < n) (l : n < m) {γ : {ξ : Fin n → F // ξ ≠ 0} → GL (Fin n) F}
    (hγ : ∀ ξ i, (γ ξ).val ⟨n - 1, by omega⟩ i = ξ.1 i) (g)
    (hs : Summable fun ξ => PartialWhittakerCoefficient χ n φ (em l.le (rationalToAdelicGL₄ F _ (γ ξ) * g))) :
    ∑' ξ, PartialWhittakerCoefficient χ n φ (em l.le (rationalToAdelicGL₄ F _ (γ ξ) * g)) = PartialWhittakerCoefficient χ (n + 1) φ (em l.le g) := by
  have p := pa_of_au hφ.toAu
  let b : Fin m := ⟨n - 1, by omega⟩
  let c : Fin m := ⟨n, l⟩
  have hbc : (c : ℕ) = b + 1 := by simp only [b, c]; omega
  let j : {ξ : Fin n → F // ξ ≠ 0} → IndexBelow c → F := fun ξ i => ξ.1 ⟨i.1, i.2⟩
  have ji : Function.Injective j := fun x y e => Subtype.ext (funext fun i => congrFun e ⟨i.castLE l.le, i.2⟩)
  have z : ∀ η ∉ Set.range j, cf χ φ b c (em l.le g) η = 0 := fun η e => by
    rw [show η = 0 from by_contra fun k => e ⟨⟨fun i => η ⟨i.castLE l.le, i.2⟩, fun k' =>
      k (funext fun i => congrFun k' ⟨i.1, i.2⟩)⟩, rfl⟩]
    exact fourierCoeff_zero_of_isMirabolicCuspidal h p (mirabolicCuspidal_of_cusp h hφ) hbc _
  have e : ∀ ξ, PartialWhittakerCoefficient χ n φ (em l.le (rationalToAdelicGL₄ F _ (γ ξ) * g)) = cf χ φ b c (em l.le g) (j ξ) := fun ξ => by
    have r : row b c (emb l.le (γ ξ)) = j ξ := funext fun i => by
      rw [LocalHarmonicAnalysis.Four.row, emb_val, upperLeftEmbedMatrix_apply, dif_pos ⟨by simp only [b]; omega, i.2⟩]; exact hγ ξ _
    rw [← r, fourierCoeff_row_eq_partialWhittakerCoefficient h p hbc (emb_row l.le fun i j hi => absurd i.2 (by simp only [c] at hi; omega)), map_mul, em_rat]
    rfl
  simp only [e] at hs ⊢
  have := inversion h (qV c) (isRationalAdditiveSurjection_columnCoord hbc) (periodic_whittakerCoefficientTranslate h p hbc (em l.le g)) ((ji.summable_iff z).1 hs)
  rw [whittakerCoefficientTranslate_zero] at this
  exact ((ji.hasSum_iff z).2 this).tsum_eq
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row row_le row_surj row_eq row_ne row_one)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {b c : Fin n} {χ : AddChar (AdeleRingProduct F) ℂ} {A B : G F n → ℂ}
  {μ : Measure (G F n)} [μ.IsHaarMeasure] {D D' : Set (G F n)}
theorem rationalGL_injective₂ : Function.Injective (rationalToAdelicGL₄ F (Fin n)) := fun x y e => Units.ext (Matrix.ext fun i j =>
  (φK F).injective (congrArg (fun g => (jG g).val i j) e))
theorem mem_ΓR {k} {γ : GL (Fin n) F} : rationalToAdelicGL₄ F _ γ ∈ ΓR F n k ↔ γ ∈ rowGrp n k F := Subgroup.mem_map_iff_mem rationalGL_injective₂
theorem ΓR_le {k k'} (h : k ≤ k') : ΓR F n k ≤ ΓR F n k' := Subgroup.map_mono (row_le h)
theorem reps (hbc : (c : ℕ) = b + 1) : ∃ γ : {ξ : IndexBelow c → F // ξ ≠ 0} → GL (Fin n) F,
    (∀ ξ, γ ξ ∈ rowGrp n c F ∧ row b c (γ ξ) = ξ.1) ∧ RepsOf (ΓR F n c) (ΓR F n b) fun ξ => rationalToAdelicGL₄ F _ (γ ξ) := by
  choose γ h1 h2 using fun ξ : {ξ : IndexBelow c → F // ξ ≠ 0} => row_surj hbc ξ.2
  refine ⟨γ, fun ξ => ⟨h1 ξ, h2 ξ⟩, fun ξ => mem_ΓR.2 (h1 ξ), ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  simp only [← map_inv, ← map_mul, mem_ΓR, fun ξ => (row_eq hbc hδ (h1 ξ)).symm, h2]
  exact ⟨⟨_, row_ne hbc hδ⟩, rfl, fun y e => Subtype.ext e.symm⟩
theorem integral_fundamentalDomain_map_eq (k : ℕ) : ∃ ν' E', IsQ (ΓR F n k) ((AdelicColumnRadical n F k).map (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype) ν' E' ∧
    (∀ f : G F n → ℝ≥0∞, ∫⁻ e in E', f e.1 ∂ν' = ∫⁻ e in ColumnRadicalFundamentalDomain n F k, f e.1.1 ∂νV n F k) ∧
    ∀ f : G F n → ℂ, ∫ e in E', f e.1 ∂ν' = ∫ e in ColumnRadicalFundamentalDomain n F k, f e.1.1 ∂νV n F k :=
  isQ_map (qV k) fun u hu => ⟨fun ⟨γ, _, e⟩ => LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.2 ⟨γ, Subtype.ext e⟩, fun a =>
    let ⟨δ, e⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 a; ⟨δ, rat_N (e ▸ hu), congrArg Subtype.val e⟩⟩
theorem mem_unipotent_iff_conj_mem (k : ℕ) : ∀ δ ∈ ΓR F n k, ∀ u, u ∈ (AdelicColumnRadical n F k).map (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype ↔
    δ * u * δ⁻¹ ∈ (AdelicColumnRadical n F k).map (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype := by
  have k1 : ∀ δ ∈ ΓR F n k, ∀ u, u ∈ (AdelicColumnRadical n F k).map (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype →
      δ * u * δ⁻¹ ∈ (AdelicColumnRadical n F k).map (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype := by
    rintro _ ⟨γ, a, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨_, (inR_rat a).conj hu, rfl⟩
  exact fun δ a u => ⟨k1 δ a u, fun e => by simpa [mul_assoc] using k1 _ (inv_mem a) _ e⟩
instance (k : ℕ) : LocallyCompactSpace ((AdelicColumnRadical n F k).map (AutomorphicRepresentationsGL.G1 F (Fin n)).subtype) :=
  locallyCompactSpace_closed_subgroup (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isClosedMap _ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _))
theorem lintegral_unipotent_average {k} (hD : IsRationalFundamentalDomain k μ D) {f : G F n → ℝ≥0∞} (hm : Measurable f) (hf : ∀ δ ∈ ΓR F n k, ∀ z, f (δ * z) = f z) :
    ∫⁻ z in D, ∫⁻ e in ColumnRadicalFundamentalDomain n F k, f (e.1.1 * z) ∂νV n F k ∂μ = ∫⁻ z in D, f z ∂μ := by
  obtain ⟨ν, E, q, e, -⟩ := integral_fundamentalDomain_map_eq (F := F) (n := n) k
  rw [← LocalHarmonicAnalysis.Four.lintegral_average_fundamentalDomain hD q (mem_unipotent_iff_conj_mem k) hm hf]
  exact lintegral_congr fun z => (e fun x => f (x * z)).symm
theorem integral_unipotent_average {k} (hD : IsRationalFundamentalDomain k μ D) {f : G F n → ℂ} (hm : Measurable f) (hf : ∀ δ ∈ ΓR F n k, ∀ z, f (δ * z) = f z)
    (hi : IntegrableOn f D μ) :
    ∫ z in D, ∫ e in ColumnRadicalFundamentalDomain n F k, f (e.1.1 * z) ∂νV n F k ∂μ = ∫ z in D, f z ∂μ := by
  obtain ⟨ν, E, q, -, e⟩ := integral_fundamentalDomain_map_eq (F := F) (n := n) k
  rw [← integral_left_average_fundamentalDomain hD q (mem_unipotent_iff_conj_mem k) hm hf hi]
  exact integral_congr_ae (.of_forall fun z => (e fun x => f (x * z)).symm)
theorem W_inv (h : IsNondegenerateAdeleCharacter χ) (hA : IsMirabolicAutomorphic A) {k} (hk : k + 1 ≤ n) : ∀ δ ∈ ΓR F n k, ∀ z,
    PartialWhittakerCoefficient χ (k + 1) A (δ * z) = PartialWhittakerCoefficient χ (k + 1) A z := by
  rintro _ ⟨γ, a, rfl⟩ z; exact W_row h hA hk a z
theorem apply_VV_mul_of_nInv {X : Type} {w : G F n → X} (hw : IsAdelicUnipotentInvariant w) {k} (u : AdelicColumnRadical n F k) (z) : w (u.1.1 * z) = w z :=
  hw _ (LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 u.2)) z
theorem lintegral_sq_partialWhittakerCoefficient_le_succ (h : IsNondegenerateAdeleCharacter χ) (hA : IsMirabolicAutomorphic A) {k} (hk : k + 2 ≤ n) (hD : IsRationalFundamentalDomain (k + 1) μ D) (hD' : IsRationalFundamentalDomain k μ D') {w : G F n → ℝ≥0∞}
    (hm : Measurable w) (hP : IsMirabolicRationalInvariant w) (hN : IsAdelicUnipotentInvariant w) :
    ∫⁻ g in D', ‖PartialWhittakerCoefficient χ (k + 1) A g‖ₑ ^ 2 * w g ∂μ ≤ ∫⁻ g in D, ‖PartialWhittakerCoefficient χ (k + 1 + 1) A g‖ₑ ^ 2 * w g ∂μ := by
  let b : Fin n := ⟨k, by omega⟩
  let c : Fin n := ⟨k + 1, by omega⟩
  have hbc : (c : ℕ) = b + 1 := rfl
  obtain ⟨γ, h1, hr⟩ := reps (F := F) hbc
  have m : ∀ j, Measurable fun g => ‖PartialWhittakerCoefficient χ j A g‖ₑ ^ 2 * w g := fun j =>
    ((W_cont h hA.1 j).measurable.enorm.pow_const 2).mul hm
  have l1 : ΓR F n (k + 1) ≤ ΓR F n (n - 1) := ΓR_le (by omega)
  rw [lintegral_unfolding_fundamentalDomain hD hD' (ΓR_le (Nat.le_succ k)) hr (m _) fun δ a z => by
      rw [W_inv h hA (by omega) δ a, hP δ (ΓR_le (by omega) a)],
    ← lintegral_unipotent_average hD (m _) fun δ a z => by rw [W_inv h hA hk δ a, hP δ (l1 a)]]
  refine lintegral_mono fun g => ?_
  simp only [apply_VV_mul_of_nInv hN, fun ξ => hP _ (l1 (hr.1 ξ)) g]
  rw [ENNReal.tsum_mul_right, lintegral_mul_const _ (f := fun u : AdelicColumnRadical n F (k + 1) => ‖PartialWhittakerCoefficient χ (k + 1 + 1) A (u.1.1 * g)‖ₑ ^ 2)
    (((W_cont h hA.1 _).comp (by fun_prop)).measurable.enorm.pow_const 2)]
  refine mul_le_mul_left ?_ _
  have := bessel h (qV c) (isRationalAdditiveSurjection_columnCoord hbc) (periodic_whittakerCoefficientTranslate h hA hbc g).1
  refine le_trans ?_ (this.trans_eq (lintegral_congr fun u => ?_))
  · refine le_trans (le_of_eq (tsum_congr fun ξ => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun ξ : IndexBelow c → F => ‖cf χ A b c g ξ‖ₑ ^ 2)
    rw [← (h1 ξ).2, fourierCoeff_row_eq_partialWhittakerCoefficient h hA hbc (h1 ξ).1]; rfl
  · rw [show PartialWhittakerCoefficient χ (k + 1 + 1) A (u.1.1 * g) = _ from fac h hA hbc u.2 g, ← ofReal_norm, ← ofReal_norm, norm_mul, ψ',
      norm_mul, h.nrm, h.norm_dualCharacter, one_mul, one_mul]
theorem integral_mul_partialWhittakerCoefficient_eq_succ (h : IsNondegenerateAdeleCharacter χ) (hA : IsMirabolicAutomorphic A) (hB : IsMirabolicAutomorphic B) (h0 : IsMirabolicCuspidal χ A ∨ IsMirabolicCuspidal χ⁻¹ B) {k} (hk : k + 2 ≤ n) (hD : IsRationalFundamentalDomain (k + 1) μ D)
    (hD' : IsRationalFundamentalDomain k μ D') {ρ : G F n → ℂ} (hm : Measurable ρ) (hP : IsMirabolicRationalInvariant ρ) (hN : IsAdelicUnipotentInvariant ρ)
    (i1 : IntegrableOn (fun g => PartialWhittakerCoefficient χ (k + 1) A g * PartialWhittakerCoefficient χ⁻¹ (k + 1) B g * ρ g) D' μ)
    (i2 : IntegrableOn (fun g => PartialWhittakerCoefficient χ (k + 1 + 1) A g * PartialWhittakerCoefficient χ⁻¹ (k + 1 + 1) B g * ρ g) D μ) :
    ∫ g in D', PartialWhittakerCoefficient χ (k + 1) A g * PartialWhittakerCoefficient χ⁻¹ (k + 1) B g * ρ g ∂μ =
      ∫ g in D, PartialWhittakerCoefficient χ (k + 1 + 1) A g * PartialWhittakerCoefficient χ⁻¹ (k + 1 + 1) B g * ρ g ∂μ := by
  let b : Fin n := ⟨k, by omega⟩
  let c : Fin n := ⟨k + 1, by omega⟩
  have hbc : (c : ℕ) = b + 1 := rfl
  have h' := ps_inv h
  obtain ⟨γ, h1, hr⟩ := reps (F := F) hbc
  have m : ∀ j, Measurable fun g => PartialWhittakerCoefficient χ j A g * PartialWhittakerCoefficient χ⁻¹ j B g * ρ g := fun j =>
    ((W_cont h hA.1 j).mul (W_cont h' hB.1 j)).measurable.mul hm
  have l1 : ΓR F n (k + 1) ≤ ΓR F n (n - 1) := ΓR_le (by omega)
  rw [setIntegral_eq_setIntegral_tsum hD hD' (ΓR_le (Nat.le_succ k)) hr (m _) (fun δ a z => by
      rw [W_inv h hA (by omega) δ a, W_inv h' hB (by omega) δ a, hP δ (ΓR_le (by omega) a)]) i1,
    ← integral_unipotent_average hD (m _) (fun δ a z => by rw [W_inv h hA hk δ a, W_inv h' hB hk δ a, hP δ (l1 a)]) i2]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [apply_VV_mul_of_nInv hN, fun ξ => hP _ (l1 (hr.1 ξ)) g]
  rw [tsum_mul_right, integral_mul_const]
  congr 1
  have := parseval h (qV c) (isRationalAdditiveSurjection_columnCoord hbc) (periodic_whittakerCoefficientTranslate h hA hbc g).1 (periodic_whittakerCoefficientTranslate h' hB hbc g)
  have z : cf χ A b c g 0 * cf χ⁻¹ B b c g 0 = 0 :=
    h0.elim (fun a => by rw [fourierCoeff_zero_of_isMirabolicCuspidal h hA a hbc, zero_mul]) fun a => by rw [fourierCoeff_zero_of_isMirabolicCuspidal h' hB a hbc, mul_zero]
  have s := (Subtype.val_injective (p := fun ξ : IndexBelow c → F => ξ ≠ 0)).tsum_eq
    (f := fun ξ => cf χ A b c g ξ * cf χ⁻¹ B b c g ξ) fun ξ e => ⟨⟨ξ, fun e' => e (by rw [e']; exact z)⟩, rfl⟩
  refine (tsum_congr fun ξ => ?_).trans (s.trans (this.tsum_eq.trans (integral_congr_ae (.of_forall fun u => ?_))))
  · rw [← (h1 ξ).2, fourierCoeff_row_eq_partialWhittakerCoefficient h hA hbc (h1 ξ).1, fourierCoeff_row_eq_partialWhittakerCoefficient h' hB hbc (h1 ξ).1]; rfl
  · have k : χ (sA u.1 - en u.1 b c) * conj (χ (sA u.1 - en u.1 b c)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
    have e1 := fac h hA hbc u.2 g
    have e2 := fac h' hB hbc u.2 g
    refine Eq.trans ?_ (congrArg₂ (· * ·) e1 e2).symm
    simp only [ψ', dualCharacter_zero, inv_ap h]
    linear_combination (-hh χ A b c g (pc c u.1) * hh χ⁻¹ B b c g (pc c u.1)) * k
theorem cs {X : Type} [MeasurableSpace X] {μ : Measure X} {A B ρ : X → ℂ} {w₁ w₂ : X → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) (hρ : Measurable ρ) (m1 : Measurable w₁) (h : ∀ g, ‖ρ g‖ₑ ^ 2 ≤ w₁ g * w₂ g)
    (i1 : ∫⁻ g, ‖A g‖ₑ ^ 2 * w₁ g ∂μ ≠ ∞) (i2 : ∫⁻ g, ‖B g‖ₑ ^ 2 * w₂ g ∂μ ≠ ∞) :
    Integrable (fun g => A g * B g * ρ g) μ := by
  refine ⟨((hA.mul hB).mul hρ).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono (g := fun g =>
    ‖A g‖ₑ ^ 2 * w₁ g + ‖B g‖ₑ ^ 2 * w₂ g) fun g => ?_) ?_⟩
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    calc ‖A g * B g * ρ g‖ₑ ^ 2 = ‖A g‖ₑ ^ 2 * ‖B g‖ₑ ^ 2 * ‖ρ g‖ₑ ^ 2 := by rw [enorm_mul, enorm_mul]; ring
      _ ≤ ‖A g‖ₑ ^ 2 * ‖B g‖ₑ ^ 2 * (w₁ g * w₂ g) := mul_le_mul_right (h g) _
      _ = (‖A g‖ₑ ^ 2 * w₁ g) * (‖B g‖ₑ ^ 2 * w₂ g) := by ring
      _ ≤ _ := by rw [sq (_ + _)]; exact mul_le_mul' le_self_add le_add_self
  · rw [lintegral_add_left (f := fun g => ‖A g‖ₑ ^ 2 * w₁ g) ((hA.enorm.pow_const 2).mul m1)]
    exact ENNReal.add_lt_top.2 ⟨i1.lt_top, i2.lt_top⟩
theorem chainL (h : IsNondegenerateAdeleCharacter χ) (hA : IsMirabolicAutomorphic A) (hD : IsRationalFundamentalDomain (n - 1) μ D) {w : G F n → ℝ≥0∞}
    (hm : Measurable w) (hP : IsMirabolicRationalInvariant w) (hN : IsAdelicUnipotentInvariant w) (d : ℕ) : ∀ k, k + 1 + d = n → ∀ D', IsRationalFundamentalDomain k μ D' →
    ∫⁻ g in D', ‖PartialWhittakerCoefficient χ (k + 1) A g‖ₑ ^ 2 * w g ∂μ ≤ ∫⁻ g in D, ‖A g‖ₑ ^ 2 * w g ∂μ := by
  induction d with
  | zero =>
    intro k hk D' hD'
    obtain rfl : k = n - 1 := by omega
    rw [show n - 1 + 1 = n from hk, W_top]
    exact (IsFundamentalDomain.setLIntegral_eq hD' hD _ fun ⟨_, γ, a, rfl⟩ x =>
      congrArg₂ (fun x y => ‖x‖ₑ ^ 2 * y) (hA.2 γ a x) (hP _ ⟨γ, a, rfl⟩ x)).le
  | succ d ih =>
    intro k hk D' hD'
    obtain ⟨D1, h1⟩ := L2.exists_FD (k + 1) μ
    exact (lintegral_sq_partialWhittakerCoefficient_le_succ h hA (by omega) h1 hD' hm hP hN).trans (ih _ (by omega) _ h1)
theorem chain : Chain := by
  intro F _ _ n χ μ DP DN A B w₁ w₂ ρ hn h hμ hP hN cA cB pA pB h0 m1 m2 mρ p1 p2 pρ n1 n2 nρ hρ i1 i2
  have hA := mirabolicAutomorphic_of_continuous_of_invariant cA pA
  have hB := mirabolicAutomorphic_of_continuous_of_invariant cB pB
  have h' := ps_inv h
  have I : ∀ k, k + 1 ≤ n → ∀ D, IsRationalFundamentalDomain k μ D →
      IntegrableOn (fun g => PartialWhittakerCoefficient χ (k + 1) A g * PartialWhittakerCoefficient χ⁻¹ (k + 1) B g * ρ g) D μ := fun k hk D hD =>
    cs (W_cont h cA _).measurable (W_cont h' cB _).measurable mρ m1 hρ
      (ne_top_of_le_ne_top i1 (chainL h hA hP m1 p1 n1 (n - (k + 1)) k (by omega) D hD))
      (ne_top_of_le_ne_top i2 (chainL h' hB hP m2 p2 n2 (n - (k + 1)) k (by omega) D hD))
  have J : ∀ k, k + 1 ≤ n → ∀ D, IsRationalFundamentalDomain k μ D → ∫ g in D, PartialWhittakerCoefficient χ (k + 1) A g * PartialWhittakerCoefficient χ⁻¹ (k + 1) B g * ρ g ∂μ =
      ∫ g in DN, PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * ρ g ∂μ := fun k => by
    induction k with
    | zero =>
      intro hk D hD
      refine IsFundamentalDomain.setIntegral_eq hD hN fun γ x => ?_
      show PartialWhittakerCoefficient χ (0 + 1) A (γ.1 * x) * PartialWhittakerCoefficient χ⁻¹ (0 + 1) B (γ.1 * x) * ρ (γ.1 * x) = _
      rw [W_inv h hA hk _ γ.2, W_inv h' hB hk _ γ.2, pρ _ (ΓR_le (Nat.zero_le _) γ.2)]
    | succ k ih =>
      intro hk D hD
      obtain ⟨D1, h1⟩ := L2.exists_FD k μ
      rw [← ih (by omega) D1 h1]
      exact (integral_mul_partialWhittakerCoefficient_eq_succ h hA hB h0 hk hD h1 mρ pρ nρ (I _ (by omega) _ h1) (I _ hk _ hD)).symm
  refine ⟨chainL h hA hP m1 p1 n1 (n - 1) 0 (by omega) DN hN, I 0 hn DN hN, ?_⟩
  have := J (n - 1) (by omega) DP hP
  rwa [show n - 1 + 1 = n by omega, W_top, W_top] at this
end RankinSelbergTheory.C2
end
end
