import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Smoothing
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ComplexBorelSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Compactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}
section sc
variable {F : Type} [NormedField F]
theorem scal_eq {R : Type} [CommRing R] (u : Rˣ) : GeneralLinearGroup.scalar (Fin N) u = u • (1 : GL (Fin N) R) := by
  ext a b; simp [GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Units.smul_def]
theorem minorNorm_scalar_mul_inv (u : Fˣ) (g : GL (Fin N) F) (A : Matrix (Fin N) (Fin k) F) :
    muF (((GeneralLinearGroup.scalar (Fin N) u * g)⁻¹).val * A) = ‖((u⁻¹ : Fˣ) : F)‖ ^ k * muF ((g⁻¹).val * A) := by
  have e0 : ((GeneralLinearGroup.scalar (Fin N) u)⁻¹).val = ((u⁻¹ : Fˣ) : F) • (1 : Matrix (Fin N) (Fin N) F) := by
    rw [← map_inv, scal_eq]; rfl
  have e : ((GeneralLinearGroup.scalar (Fin N) u * g)⁻¹).val * A =
      ((u⁻¹ : Fˣ) : F) • ((g⁻¹).val * A) := by
    rw [_root_.mul_inv_rev, Units.val_mul, e0, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  unfold muF
  rw [e, Real.mul_iSup_of_nonneg (by positivity)]
  refine iSup_congr fun s => ?_
  show ‖(((u⁻¹ : Fˣ) : F) • ((g⁻¹).val * A).submatrix s id).det‖ = _
  rw [Matrix.det_smul, norm_mul, norm_pow, Fintype.card_fin]
end sc
def LL (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) : ℝ := (∑ w, Real.log ‖(c.1.1 w : ℝ)‖) + 2 * (∑ w, Real.log ‖(c.1.2 w : ℂ)‖) +
  ∑ᶠ v : Pl K, Real.log ‖AutomorphicRepresentationsGL.ev v c.2.val‖
theorem basisDegree_scalar_mul (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (b : Matrix (Fin N) (Fin k) K) (hb : HasNonzeroMaximalMinor b) (hk : k ≠ 0) :
    degB (AutomorphicRepresentationsGL.scA c * x) b = degB x b + k * LL c := by
  have hR : ∀ w, Real.log (nuR w ((AutomorphicRepresentationsGL.scA c * x).1.1 w) b) / 2 =
      -(k * Real.log ‖(c.1.1 w : ℝ)‖) + Real.log (nuR w (x.1.1 w) b) / 2 := by
    intro w
    rw [nuR_eq_gramDet, nuR_eq_gramDet]
    have := AntidiagonalForm.log_grm_scalar_mul_inv (c.1.1 w) (x.1.1 w) (b.map (AutomorphicRepresentationsGL.reE w)) (nz_map _ hb)
    show Real.log (auxiliaryConstruction₅ (((GeneralLinearGroup.scalar (Fin N) (c.1.1 w) * x.1.1 w)⁻¹).val * _)) / 2 = _
    rw [scal_eq, this]; ring
  have hC : ∀ w, Real.log (nuC w ((AutomorphicRepresentationsGL.scA c * x).1.2 w) b) =
      -(2 * (k * Real.log ‖(c.1.2 w : ℂ)‖)) + Real.log (nuC w (x.1.2 w) b) := by
    intro w
    rw [nuC_eq_gramDet, nuC_eq_gramDet]
    have := AntidiagonalForm.log_grm_scalar_mul_inv (c.1.2 w) (x.1.2 w) (b.map (AutomorphicRepresentationsGL.coE w)) (nz_map _ hb)
    show Real.log (auxiliaryConstruction₅ (((GeneralLinearGroup.scalar (Fin N) (c.1.2 w) * x.1.2 w)⁻¹).val * _)) = _
    rw [scal_eq, this]; ring
  have hF : ∀ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (AutomorphicRepresentationsGL.scA c * x).2) b) =
      -(k * Real.log ‖AutomorphicRepresentationsGL.ev v c.2.val‖) + Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) b) := by
    intro v
    have e : GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (AutomorphicRepresentationsGL.scA c * x).2 =
        GeneralLinearGroup.scalar (Fin N) (Units.map (AutomorphicRepresentationsGL.ev v).toMonoidHom c.2) * GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2 := by
      have e1 : (AutomorphicRepresentationsGL.scA c * x).2 = GeneralLinearGroup.scalar (Fin N) c.2 * x.2 := rfl
      rw [e1, map_mul]
      congr 1
      ext a b'
      simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    have hu : AutomorphicRepresentationsGL.ev v c.2.val ≠ 0 := (Units.map (AutomorphicRepresentationsGL.ev v).toMonoidHom c.2).ne_zero
    rw [e, nuF_eq_maxMinorNorm, nuF_eq_maxMinorNorm, minorNorm_scalar_mul_inv, Real.log_mul (by simp [hu]) (maxMinorNorm_inv_mul_pos _ _ (nz_map _ hb)).ne', Real.log_pow]
    simp
  have hf := finite_support_log_nuF x.2 b hb
  have hg := finite_support_log_nuF (AutomorphicRepresentationsGL.scA c * x).2 b hb
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hL : (Function.support fun v : Pl K => Real.log ‖AutomorphicRepresentationsGL.ev v c.2.val‖).Finite := by
    refine (hf.union hg).subset fun v hv => ?_
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
    have := hF v
    rw [hn.1, hn.2] at this
    exact hv (by simpa [hk'] using this)
  have hs : ∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (AutomorphicRepresentationsGL.scA c * x).2) b) =
      -(k * ∑ᶠ v : Pl K, Real.log ‖AutomorphicRepresentationsGL.ev v c.2.val‖) + ∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) b) := by
    have h1 : (Function.support fun v : Pl K => -(k * Real.log ‖AutomorphicRepresentationsGL.ev v c.2.val‖)).Finite := hL.subset fun v hv => by
      simp only [Function.mem_support] at hv ⊢
      intro h; exact hv (by simp [h])
    rw [finsum_congr hF, finsum_add_distrib h1 hf, finsum_neg_distrib, mul_finsum]
  unfold degB LL
  simp only [hR, hC, hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring
theorem nz_basis (W : Submodule K (Fin N → K)) : HasNonzeroMaximalMinor (columnMatrix₄ fun j => ((Module.finBasis K W j : W) : Fin N → K)) :=
  AntidiagonalForm.nz_columnMatrix_of_linearIndependent ((Module.finBasis K W).linearIndependent.map' W.subtype (Submodule.ker_subtype W))
theorem deg_scalar_mul (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)) (hW : finrank K W ≠ 0) :
    deg (AutomorphicRepresentationsGL.scA c * x) W = deg x W + finrank K W * LL c :=
  basisDegree_scalar_mul c x _ (nz_basis W) hW
variable (K) in
def l0 : Submodule K (Fin 2 → K) := Submodule.span K {Pi.single 0 1}
def bL (x : AutomorphicRepresentationsGL.GA K (Fin 2)) (W : Submodule K (Fin 2 → K)) : ℝ := 2 * deg x W - deg x ⊤
def bG (x : AutomorphicRepresentationsGL.GA K (Fin 2)) : ℝ := bL x (l0 K)
theorem rk_l0 : finrank K (l0 K) = 1 := finrank_span_singleton (by
  intro h; simpa using congrFun h 0)
theorem rk_top : finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by simp
theorem bL_scA_mul (c : AutomorphicRepresentationsGL.IdeleGroup₃ K) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) {W : Submodule K (Fin 2 → K)} (hW : finrank K W = 1) :
    bL (AutomorphicRepresentationsGL.scA c * x) W = bL x W := by
  unfold bL
  rw [deg_scalar_mul c x W (by omega), deg_scalar_mul c x ⊤ (by rw [rk_top]; omega), rk_top, hW]
  push_cast; ring
theorem bL_sc2_mul (z : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) {W : Submodule K (Fin 2 → K)} (hW : finrank K W = 1) :
    bL (sc2 K z * x) W = bL x W := by
  unfold bL
  rw [AntidiagonalForm.deg_sc, AntidiagonalForm.deg_sc, rk_top, hW]
  push_cast; ring
theorem bL_mul_of_mem_KA (d1 : DegreeInvariance) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) {k} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K 2) (W) : bL (x * k) W = bL x W := by
  unfold bL
  rw [(d1 K 2 x).2.2.1 k hk, (d1 K 2 x).2.2.1 k hk]
theorem top_map (η : GL (Fin 2) K) : (⊤ : Submodule K (Fin 2 → K)).map (Matrix.toLin' η.val) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  intro y
  refine ⟨Matrix.toLin' (η⁻¹).val y, ?_⟩
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one]; rfl
theorem bL_ratG_mul_map (d1 : DegreeInvariance) (η : GL (Fin 2) K) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) (W) :
    bL (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * x) (W.map (Matrix.toLin' η.val)) = bL x W := by
  unfold bL
  have h1 := (d1 K 2 x).2.1 η W
  have h2 := (d1 K 2 x).2.1 η ⊤
  rw [top_map] at h2
  rw [h1, h2]
theorem lineHeight_add_nonpos (d2 : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) {W W' : Submodule K (Fin 2 → K)} (h1 : finrank K W = 1)
    (h2 : finrank K W' = 1) (hne : W ≠ W') : bL x W + bL x W' ≤ 0 := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq W W'
  have hi : finrank K (W ⊓ W' : Submodule K (Fin 2 → K)) = 0 := by
    by_contra hn
    have l1 : finrank K (W ⊓ W' : Submodule K (Fin 2 → K)) ≤ finrank K W := Submodule.finrank_mono inf_le_left
    have e1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : W ⊓ W' ≤ W) (by omega)
    have e2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right : W ⊓ W' ≤ W') (by
      have : finrank K (W ⊓ W' : Submodule K (Fin 2 → K)) = 1 := by omega
      omega)
    exact hne (e1.symm.trans e2)
  have i0 : W ⊓ W' = ⊥ := Submodule.finrank_eq_zero.1 hi
  have u0 : W ⊔ W' = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fin_fun]; omega)
  have := (d2 K 2 x).2.1 W W'
  rw [i0, u0, (d2 K 2 x).1] at this
  unfold bL; linarith
theorem lipschitz_exists_bound_bL_mul_sub_of_isCompact (d1 : DegreeInvariance) {Q : Set (AutomorphicRepresentationsGL.GA K (Fin 2))} (hQ : IsCompact Q) : ∃ C : ℝ, ∀ z ∈ Q, ∀ (x : AutomorphicRepresentationsGL.GA K (Fin 2)) (W : Submodule K (Fin 2 → K)),
    finrank K W = 1 → |bL (x * z) W - bL x W| ≤ C := by
  obtain ⟨B, B0, hB⟩ := Ch.lip_cpt d1 (hQ.union hQ.inv)
  refine ⟨4 * B, fun z hz x W hW => ?_⟩
  have a1 := hB z (.inl hz) x W
  have a2 := hB z (.inl hz) x ⊤
  have a3 := hB z⁻¹ (.inr (by simpa using hz)) (x * z) W
  have a4 := hB z⁻¹ (.inr (by simpa using hz)) (x * z) ⊤
  rw [mul_inv_cancel_right] at a3 a4
  rw [hW] at a1 a3
  rw [rk_top] at a2 a4
  push_cast at a1 a2 a3 a4
  unfold bL
  rw [abs_le]; constructor <;> linarith
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K SimpleTraceFormula.CuspFormSmoothing
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL (Fin 2) (R × B)} {Γ : Subgroup H}
def fundamentalDomainL2Norm (μ : Measure H) (S : Set H) (φ : H → ℂ) : ℝ := (eLpNorm φ 2 (μ.restrict S)).toReal
theorem l2L {μ : Measure H} [μ.IsHaarMeasure] [Countable Γ] {S : Set H} (hD : IsFundamentalDomain Γ S μ) {ht : H → ℝ}
    (h1 : ∀ g, 1 ≤ ht g) {Ω : Set H} (hΩ : IsCompact Ω)
    (h : ∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * ht g ^ (1 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : H → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) → MemLp φ 2 (μ.restrict S) → ∀ g,
      ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (C * fundamentalDomainL2Norm μ S φ * ht g ^ (1 / 2 : ℝ)) := by
  set m := (μ Ω).toReal
  refine ⟨m ^ (1 / 2 : ℝ), by positivity, fun φ hc hf h2 g => ?_⟩
  have hm : Measurable fun x => ‖φ x‖ₑ ^ 2 := hc.measurable.enorm.pow_const 2
  have hS : MeasurableSet ((g⁻¹ * ·) ⁻¹' Ω) := hΩ.measurableSet.preimage (measurable_const_mul _)
  have k : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (ht g) * ∫⁻ x in S, ‖φ x‖ₑ ^ 2 ∂μ := by
    have e0 : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ = ∫⁻ x, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) x ∂μ := by
      rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_mul_left_eq_self (((g⁻¹ * ·) ⁻¹' Ω).indicator _) g]
      exact lintegral_congr fun x => by by_cases hx : x ∈ Ω <;> simp [hx]
    rw [e0, hD.lintegral_eq_tsum'', ← lintegral_tsum, ← lintegral_const_mul' _ _ (by simp)]
    · refine lintegral_mono fun x => ?_
      have e : ∀ γ : Γ, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ • x) =
          {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.indicator (fun _ => ‖φ x‖ₑ ^ 2) γ := fun γ => by
        show ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ.1 * x) = _
        by_cases hx : g⁻¹ * (γ.1 * x) ∈ Ω <;> simp [hx, mul_assoc, hf _ γ.2]
      simp only [e]
      rw [← tsum_subtype, ENNReal.tsum_set_const]
      refine mul_le_mul_left ?_ _
      rw [← (h g x).1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by simpa using (h g x).2)
    · exact fun γ => ((hm.indicator hS).comp (measurable_const_mul γ.1)).aemeasurable
  have hf' : AEMeasurable (fun x => ‖φ (g * x)‖ₑ) (μ.restrict Ω) :=
    (hc.comp (continuous_const_mul g)).measurable.enorm.aemeasurable
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict Ω) Real.HolderConjugate.two_two hf'
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul] at H
  have eN : eLpNorm φ 2 (μ.restrict S) = (∫⁻ x in S, ‖φ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (MemLp.aestronglyMeasurable h2)]
    simp [ENNReal.rpow_two]
  have hN : eLpNorm φ 2 (μ.restrict S) ≠ ⊤ := MemLp.eLpNorm_ne_top h2
  have hmm : μ Ω = ENNReal.ofReal m := (ENNReal.ofReal_toReal hΩ.measure_lt_top.ne).symm
  have h10 : 0 ≤ ht g := zero_le_one.trans (h1 g)
  calc ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤ (∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ Ω ^ (1 / 2 : ℝ) := H
    _ ≤ (ENNReal.ofReal (ht g) * ∫⁻ x in S, ‖φ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Ω ^ (1 / 2 : ℝ) := by
        gcongr
        simpa [ENNReal.rpow_two] using k
    _ = ENNReal.ofReal (ht g ^ (1 / 2 : ℝ)) * eLpNorm φ 2 (μ.restrict S) * ENNReal.ofReal (m ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eN, hmm,
          ENNReal.ofReal_rpow_of_nonneg h10 (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    _ = _ := by
        rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        unfold fundamentalDomainL2Norm
        congr 1; ring
theorem mul_div_pow_succ_mul (b c a A : ℝ) (ha : 0 < a) (J : ℕ) : b * (c / a) ^ (J + 1) * A * a = (b * c) * (c / a) ^ J * A := by
  rw [pow_succ]; field_simp
set_option maxHeartbeats 1000000 in
theorem exists_decay_bound_linear_L2_norm (P : KD D (Fin 2)) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) {𝒩 : Set (Subgroup H)} (h𝒩 : ∀ c, (∃ b, c < b) → ComapUnipotentRadical j c ∈ 𝒩)
    (emb : IsClosedEmbedding j) {ω : Set (GL (Fin 2) (R × B))} {E : Set (Fin 2 → (R × B)ˣ)} (c r : ℝ)
    (hω : IsCompact ω) (hE : IsCompact E) (hU : ∀ u ∈ ω, IsUpperUnitriangularGL u)
    (count : ∀ {Ω : Set H}, IsCompact Ω → ∀ {ω Y : Set (GL (Fin 2) (R × B))}, IsCompact ω → IsCompact Y →
      ∃ (N : H → ℝ) (b : ℝ) (p : ℕ), 0 ≤ b ∧ (∀ g, 1 ≤ N g) ∧
      (∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * N g ^ (1 : ℝ)) ∧
      ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → j g = υ * aT τ * k → N g ≤ b * Real.exp h ^ p)
    (isQ : ∀ (c : Fin 2) [LocallyCompactSpace (ComapUnipotentRadical j c)], ∃ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E)
    (mk : ∀ (c : Fin 2) (u : GL (Fin 2) (R × B)), Rad (wc c) u.val → ∃ h, j h = u)
    (rat : ∀ η, ∃ h ∈ Γ, j h = D.rat η)
    {a : H → ℂ} (ka : Ker (Fin 2 → Fin 2 → R) (pF.comp j).ker (fun g => dL (j g)) a)
    (aw : ∀ᶠ w in 𝓝 (1 : GL (Fin 2) (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z) :
    ∃ M : ℝ, ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g, ∀ υ ∈ ω, ∀ t, ∀ d ∈ E, ∀ k ∈ P.K, -c ≤ t 0 - t 1 → |t 0 + t 1| ≤ r →
      j g = υ * aT t * (dU d * k) → ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * Real.exp (max 0 (t 0 - t 1)) ≤ M * fundamentalDomainL2Norm μ S φ := by
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL (Fin 2) (R × B)))
  obtain ⟨K2, hK2, Hc⟩ := core (μ := μ) ka (MonoidHom.id H) continuous_id
  obtain ⟨N, B1, p, B10, N1, Nc, hB1⟩ := count hK2 hω hΩ
  obtain ⟨C0, C00, hC⟩ := l2L hS N1 hK2 Nc
  set n := Fintype.card (Fin 2)
  set D' := |r| + |c|
  obtain ⟨J, hJ⟩ := exists_nat_ge ((p : ℝ) * ((1 / 2 : ℝ) + (0 : ℕ)))
  obtain ⟨b, b0, Hc⟩ := Hc J
  have hc0 : ∃ b : Fin 2, (0 : Fin 2) < b := ⟨1, Fin.zero_lt_one⟩
  have : LocallyCompactSpace (ComapUnipotentRadical j 0) := locallyCompactSpace_closed_subgroup ((isClosed_unipotentRadicalGL _).preimage emb.continuous)
  obtain ⟨ν, E', q⟩ := isQ 0
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  obtain ⟨T, hT, hTN, hred⟩ := reduce D (0 : Fin 2) (hK.image (emb.continuous.comp continuous_subtype_val))
    (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
  obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
    (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
  obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
  set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
  have c30 : 0 ≤ c3 := by positivity
  have key : ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k → 0 ≤ s → s ≤ τ 0 - τ 1 →
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ b * (c3 / Real.exp s) ^ (J + 1) * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) := by
    intro φ hφ g υ hυ k hk τ s eg s0 hs'
    have hs : ∀ a b : Fin 2, a ≤ 0 → 0 < b → s ≤ τ a - τ b := fun a b ha hb => by
      have e1 : a = 0 := le_antisymm ha (Fin.zero_le _)
      have e2 : b = 1 := by omega
      rw [e1, e2]; exact hs'
    have Hg := Hc φ hφ.1 g _ (mul_nonneg (mul_nonneg C00 ENNReal.toReal_nonneg) (Real.rpow_nonneg (zero_le_one.trans (N1 g)) _))
      (hC φ hφ.1 hφ.2.1 hφ.2.2.1 g)
    refine Hg.2 Γ (ComapUnipotentRadical j 0) ν E' {Y | j Y.1 ∈ T} (c3 / Real.exp s) q
        (by positivity) hφ.2.1 (hφ.2.2.2 _ (h𝒩 0 hc0) ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_
    · show pF (j (g⁻¹ * Y.1 * g)) = 1
      simp [(hTN _ hY).2]
    · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc (0 : Fin 2)) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ LocalHarmonicAnalysis.FlathNumberField.d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
        rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [eg]; group]
        calc _ ≤ _ := d1_conj k _
          _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      simp only [MonoidHom.id_apply, map_inv, map_mul, dL, inv_inv]
      refine max_le ?_ (k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2))
      simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      have mkN : ∀ u, Rad (wc (0 : Fin 2)) u.val → ∃ y : ComapUnipotentRadical j 0, j y.1 = u := fun u hu =>
        let ⟨h, e⟩ := mk 0 u hu; ⟨⟨h, by rw [Subgroup.mem_comap, e]; exact mem_unipotentRadicalGL.2 hu⟩, e⟩
      obtain ⟨y1, y1Γ, e1⟩ := rat η
      obtain ⟨yY, eY⟩ := mkN Y (hTN Y h2).1
      obtain ⟨yw, ew⟩ := mkN w h4
      refine ⟨⟨y1, by rw [Subgroup.mem_comap, e1]; exact mem_unipotentRadicalGL.2 h1⟩, y1Γ, yY, by rwa [mem_setOf_eq, eY], yw,
        fun Y' hY' => Subtype.ext (emb.injective ?_), fun z => ?_, Subtype.ext (emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, eY, ew]; exact fin_comm (hTN _ hY').2 h5
      · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine h3 υ hυ k hk (by simp [h5]) _ z ?_
        simp only [MonoidHom.id_apply, map_inv, map_mul, ew]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
          fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, e1, eY, ew]; exact h6
  have Bp : ∀ s : ℝ, 0 ≤ s → ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ, j g = υ * aT τ * k → (∀ i, |τ i| ≤ D' + s) →
      N g ≤ (B1 * Real.exp D' ^ p) * Real.exp s ^ p := by
    intro s s0 φ _ g υ hυ k hk τ eg h
    have hD0 : 0 ≤ D' := by positivity
    refine (hB1 g υ hυ k hk τ _ (by positivity) h eg).trans_eq ?_
    rw [Real.exp_add, mul_pow, mul_assoc]
  set B2 := B1 * Real.exp D' ^ p with hB2
  have B20 : 0 ≤ B2 := by positivity
  refine ⟨b * C0 * B2 ^ (1 / 2 : ℝ) + b * c3 * c3 ^ J * C0 * B2 ^ ((1 / 2 : ℝ) + (0 : ℕ)) *
      (1 : ℝ) ^ ((p : ℝ) * ((1 / 2 : ℝ) + (0 : ℕ)) - J), fun φ hφ g υ hυ t d hd k hk ht hr eg => ?_⟩
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  have L0 : 0 ≤ fundamentalDomainL2Norm μ S φ := ENNReal.toReal_nonneg
  have a1 := le_abs_self r
  have a2 := neg_abs_le r
  have a3 := le_abs_self c
  have a4 := abs_le.1 hr
  have m0 : 0 ≤ b * C0 * B2 ^ (1 / 2 : ℝ) := by positivity
  have m1 : 0 ≤ b * c3 * c3 ^ J * C0 * B2 ^ ((1 / 2 : ℝ) + (0 : ℕ)) *
      (1 : ℝ) ^ ((p : ℝ) * ((1 / 2 : ℝ) + (0 : ℕ)) - J) := by positivity
  have N0 : 0 ≤ N g := zero_le_one.trans (N1 g)
  rcases le_total (t 0 - t 1) 0 with h0 | h0
  · rw [max_eq_left h0, Real.exp_zero, mul_one]
    have hb : ∀ i, |t i| ≤ D' + 0 := by
      rw [Fin.forall_fin_two]
      constructor <;> (rw [abs_le]; constructor <;> simp only [D', add_zero] <;> linarith [abs_nonneg r, abs_nonneg c])
    have Nb := Bp 0 le_rfl φ hφ g υ hυ _ kΩ t eg hb
    rw [Real.exp_zero, one_pow, mul_one] at Nb
    have Hg := (Hc φ hφ.1 g _ (mul_nonneg (mul_nonneg C00 L0) (Real.rpow_nonneg N0 _)) (hC φ hφ.1 hφ.2.1 hφ.2.2.1 g)).1
    have e1 : N g ^ (1 / 2 : ℝ) ≤ B2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow N0 Nb (by norm_num)
    have e2 : b * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) ≤ b * (C0 * fundamentalDomainL2Norm μ S φ * B2 ^ (1 / 2 : ℝ)) := by gcongr
    have e3 := mul_nonneg m1 L0
    have e4 : ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ b * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) := Hg
    rw [add_mul]
    nlinarith
  · rw [max_eq_right h0]
    set s := t 0 - t 1 with hs
    have hb : ∀ i, |t i| ≤ D' + s := by
      rw [Fin.forall_fin_two]
      constructor <;> (rw [abs_le]; constructor <;> simp only [D', hs] <;> linarith [abs_nonneg r, abs_nonneg c])
    have Nb := Bp s h0 φ hφ g υ hυ _ kΩ t eg hb
    have kq := key φ hφ g υ hυ _ kΩ t s eg h0 le_rfl
    have ep := Real.exp_pos s
    have hX : ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * Real.exp s ≤ (b * c3) * (c3 / Real.exp s) ^ J * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) := by
      calc _ ≤ b * (c3 / Real.exp s) ^ (J + 1) * (C0 * fundamentalDomainL2Norm μ S φ * N g ^ (1 / 2 : ℝ)) * Real.exp s := by gcongr
        _ = _ := mul_div_pow_succ_mul _ _ _ _ ep _
    have ar := arith (t := 1) (a := Real.exp s) (r := 1 / 2) (C := C0 * fundamentalDomainL2Norm μ S φ) (c3 := c3) (c := p) (J := J) (N := 0)
      (B1 := B2) one_pos (Real.one_le_exp h0) (N1 g) Nb (by positivity) c30 (by positivity) (by norm_num) hJ hX
    rw [pow_zero, mul_one] at ar
    have e3 := mul_nonneg m0 L0
    rw [add_mul]
    refine ar.trans ?_
    have : b * c3 * c3 ^ J * (C0 * fundamentalDomainL2Norm μ S φ) * B2 ^ ((1 / 2 : ℝ) + (0 : ℕ)) * 1 ^ ((p : ℝ) * ((1 / 2 : ℝ) + (0 : ℕ)) - J) =
        b * c3 * c3 ^ J * C0 * B2 ^ ((1 / 2 : ℝ) + (0 : ℕ)) * 1 ^ ((p : ℝ) * ((1 / 2 : ℝ) + (0 : ℕ)) - J) * fundamentalDomainL2Norm μ S φ := by ring
    linarith
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG isClosedEmbedding_jG aT)
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
variable {K : Type} [Field K] [NumberField K]
def b1 (K : Type) [Field K] : Fin 1 → Fin 2 → K := fun _ => Pi.single 0 1
theorem deg_l0 (d1 : DegreeInvariance) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) : deg x (l0 K) = degB x (columnMatrix₄ (b1 K)) := by
  refine ((d1 K 2 x).1 (l0 K) 1 (b1 K) ?_ ?_).symm
  · refine (LinearIndependent.of_subsingleton (0 : Fin 1) ?_)
    intro h; simpa [b1] using congrFun h 0
  · have : Set.range (b1 K) = {Pi.single 0 1} := Set.range_const
    rw [this]; rfl
theorem eE (t : ℝ) : ((Real.exp t : ℝ) : ℂ) * ((Real.exp (-t) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
theorem eE' (t : ℝ) : ((Real.exp (-t) : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) = 1 := by rw [mul_comm, eE]
theorem det_mul_diagonalFlow (x a : AutomorphicRepresentationsGL.GA K (Fin 2)) (t : ℝ) (ha1 : a.1.1 = 1) (ha2 : a.2 = 1)
    (ha : ∀ w, (a.1.2 w).val = diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)]) : AutomorphicRepresentationsGL.adelicDet (x * a) = AutomorphicRepresentationsGL.adelicDet x := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · show GeneralLinearGroup.det (x.1.1 w * a.1.1 w) = _
    rw [ha1]; simp; rfl
  · show GeneralLinearGroup.det (x.1.2 w * a.1.2 w) = _
    rw [map_mul]
    have : GeneralLinearGroup.det (a.1.2 w) = 1 := Units.ext (by
      show (a.1.2 w).val.det = 1
      rw [ha w, Matrix.det_diagonal]
      simp [Fin.prod_univ_two, -Complex.ofReal_exp, eE])
    rw [this, mul_one]; rfl
  · show GeneralLinearGroup.det (x.2 * a.2) = _
    rw [ha2]; simp; rfl
theorem basisDegree_mul_diagonalFlow (x a : AutomorphicRepresentationsGL.GA K (Fin 2)) (t : ℝ) (hx : ∀ w, (x.1.2 w).val 1 0 = 0) (ha1 : a.1.1 = 1) (ha2 : a.2 = 1)
    (ha : ∀ w, (a.1.2 w).val = diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)]) :
    degB (x * a) (columnMatrix₄ (b1 K)) = degB x (columnMatrix₄ (b1 K)) + 2 * t * Fintype.card (AutomorphicRepresentationsGL.CP K) := by
  have hnz : HasNonzeroMaximalMinor (columnMatrix₄ (b1 K)) := ⟨fun _ => 0, by simp [columnMatrix₄, b1, Matrix.det_unique]⟩
  have hC : ∀ w, Real.log (nuC w ((x * a).1.2 w) (columnMatrix₄ (b1 K))) = -(2 * t) + Real.log (nuC w (x.1.2 w) (columnMatrix₄ (b1 K))) := by
    intro w
    rw [nuC_eq_gramDet, nuC_eq_gramDet]
    set y := x.1.2 w
    set B' := (columnMatrix₄ (b1 K)).map (AutomorphicRepresentationsGL.coE w)
    set M := (y⁻¹).val * B' with hM
    have hy : (y⁻¹).val 1 0 = 0 := lowerLeft_eq_zero_of_mul_eq_one _ _ (hx w) (Units.mul_inv y)
    have hB : ∀ j, B' 0 j = 1 ∧ B' 1 j = 0 := fun j => by simp [B', columnMatrix₄, b1]
    have hM1 : ∀ j, M 1 j = 0 := fun j => by
      rw [hM, Matrix.mul_apply, Fin.sum_univ_two, hy, (hB j).2]; simp
    have hi : ((a.1.2 w)⁻¹).val = diagonal ![(Real.exp (-t) : ℂ), (Real.exp t : ℂ)] := by
      symm
      refine Units.eq_inv_of_mul_eq_one_left ?_
      rw [ha w, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_exp, eE, eE']
    have e : (((x * a).1.2 w)⁻¹).val * B' = M * (((Real.exp (-t) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      show ((y * a.1.2 w)⁻¹).val * B' = _
      rw [_root_.mul_inv_rev, Units.val_mul, hi, Matrix.mul_assoc, ← hM]
      ext i j
      fin_cases i
      · simp [Matrix.diagonal_mul, Matrix.mul_smul]
      · simp [Matrix.diagonal_mul, Matrix.mul_smul, hM1]
    have : ‖(((Real.exp (-t) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ = Real.exp (-t) := by
      simp [Matrix.det_smul, Matrix.det_one, abs_of_pos (Real.exp_pos _), -Complex.ofReal_exp]
    rw [e, gramDet_mul_right, this, Real.log_mul (by positivity) (gramDet_inv_mul_pos _ _ (nz_map _ hnz)).ne', Real.log_pow, Real.log_exp]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; linarith
  have hR : ∀ w, nuR w ((x * a).1.1 w) (columnMatrix₄ (b1 K)) = nuR w (x.1.1 w) (columnMatrix₄ (b1 K)) := fun w => by
    have : (x * a).1.1 w = x.1.1 w * a.1.1 w := rfl
    rw [this, ha1]; simp
  have hF : (x * a).2 = x.2 := by
    have : (x * a).2 = x.2 * a.2 := rfl
    rw [this, ha2, mul_one]
  unfold degB
  simp only [hC, hR, hF, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
theorem bG_mul_diagonal_exp (d1 : DegreeInvariance) (x a : AutomorphicRepresentationsGL.GA K (Fin 2)) (t : ℝ) (hx : ∀ w, (x.1.2 w).val 1 0 = 0) (ha1 : a.1.1 = 1) (ha2 : a.2 = 1)
    (ha : ∀ w, (a.1.2 w).val = diagonal ![(Real.exp t : ℂ), (Real.exp (-t) : ℂ)]) :
    bG (x * a) = bG x + 4 * t * Fintype.card (AutomorphicRepresentationsGL.CP K) := by
  unfold bG bL
  have e := (d1 K 2 (x * a)).2.2.2.2.2
  rw [det_mul_diagonalFlow x a t ha1 ha2 ha, ← (d1 K 2 x).2.2.2.2.2] at e
  rw [e, deg_l0 d1, deg_l0 d1, basisDegree_mul_diagonalFlow x a t hx ha1 ha2 ha]
  ring
open LocalHarmonicAnalysis.FlathNumberField (eC)
theorem adelicGL2Map_mul (x y : GL (Fin 2) (AdeleRingProduct K)) : tG (x * y) = tG x * tG y := by
  apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
  rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
theorem aT_split (t : Fin 2 → ℝ) : (aT t : GL (Fin 2) (AdeleRingProduct K)) =
    jG (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI ((t 0 + t 1) / 2)) : AutomorphicRepresentationsGL.GA K (Fin 2)) * aT ![(t 0 - t 1) / 2, -((t 0 - t 1) / 2)] := by
  rw [UnitaryTraceComparison.ConstantTermAnalysis.C.embedding_real_scalar_fin_eq_torus_const, ← LocalHarmonicAnalysis.FlathNumberField.aT_add]
  congr 1
  funext i; fin_cases i <;> simp <;> ring
theorem tG_aT_snd_eq_one (s : Fin 2 → ℝ) : (tG (aT s : GL (Fin 2) (AdeleRingProduct K))).2 = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((aT s : GL (Fin 2) (AdeleRingProduct K)).val a b).2 = _
  by_cases h : a = b
  · subst h; simp [LocalHarmonicAnalysis.FlathNumberField.aT, dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [LocalHarmonicAnalysis.FlathNumberField.aT, dU, Matrix.one_apply, h]
theorem tG_aT_val_eq_diagonal_exp (τ : ℝ) (w : AutomorphicRepresentationsGL.CP K) : ((tG (aT ![τ, -τ] : GL (Fin 2) (AdeleRingProduct K))).1.2 w).val =
    diagonal ![(Real.exp τ : ℂ), (Real.exp (-τ) : ℂ)] := by
  ext a b
  show eC w ((aT ![τ, -τ] : GL (Fin 2) (AdeleRingProduct K)).val a b) = _
  fin_cases a <;> fin_cases b <;> simp [LocalHarmonicAnalysis.FlathNumberField.aT, dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, eC, -Complex.ofReal_exp]
theorem height_sub_bounded_on_siegel_set [IsEmpty (AutomorphicRepresentationsGL.RP K)] (d1 : DegreeInvariance) {ω Y : Set (GL (Fin 2) (AdeleRingProduct K))} (hω : IsCompact ω) (hU : ∀ u ∈ ω, IsUpperUnitriangularGL u)
    (hY : IsCompact Y) : ∃ C : ℝ, ∀ (x : AutomorphicRepresentationsGL.GA K (Fin 2)), ∀ u ∈ ω, ∀ y ∈ Y, ∀ t : Fin 2 → ℝ, jG x = u * aT t * y →
      |bG x - 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) * (t 0 - t 1)| ≤ C := by
  obtain ⟨C1, hC1⟩ := lipschitz_exists_bound_bL_mul_sub_of_isCompact d1 (isClosedEmbedding_jG.isCompact_preimage hY)
  obtain ⟨C2, hC2⟩ := lipschitz_exists_bound_bL_mul_sub_of_isCompact d1 (isClosedEmbedding_jG.isCompact_preimage hω)
  refine ⟨C1 + C2 + |bG (1 : AutomorphicRepresentationsGL.GA K (Fin 2))|, fun x u hu y hy t e => ?_⟩
  set τ := (t 0 - t 1) / 2 with hτ
  set A : AutomorphicRepresentationsGL.GA K (Fin 2) := tG (aT ![τ, -τ]) with hA
  set c := AutomorphicRepresentationsGL.aI (K := K) ((t 0 + t 1) / 2)
  have ex : x = AutomorphicRepresentationsGL.scA c * (tG u * A) * tG y := by
    apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
    rw [e, aT_split, map_mul, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
    have := SimpleTraceFormula.CuspFormSmoothing.aT_c ((t 0 + t 1) / 2) u
    rw [UnitaryTraceComparison.ConstantTermAnalysis.C.embedding_real_scalar_fin_eq_torus_const, ← mul_assoc (aT _) u, this]
    simp only [mul_assoc]
    rfl
  have hx : ∀ w, ((tG u).1.2 w).val 1 0 = 0 := fun w => by
    have := hU u hu 1 0 (Fin.zero_le _)
    show eC w (u.val 1 0) = 0
    rw [this]; simp
  have hfl := bG_mul_diagonal_exp d1 (tG u) A τ hx (Subsingleton.elim _ _) (tG_aT_snd_eq_one _) (tG_aT_val_eq_diagonal_exp τ)
  have h1 := hC1 (tG y) (by simpa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self] using hy) (AutomorphicRepresentationsGL.scA c * (tG u * A)) (l0 K) rk_l0
  have h2 := hC2 (tG u) (by simpa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self] using hu) 1 (l0 K) rk_l0
  rw [one_mul] at h2
  have h3 : bL (AutomorphicRepresentationsGL.scA c * (tG u * A)) (l0 K) = bL (tG u * A) (l0 K) := bL_scA_mul c _ rk_l0
  rw [← ex, h3] at h1
  have h4 : bG x - 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) * (t 0 - t 1) = (bL x (l0 K) - bL (tG u * A) (l0 K)) +
      (bL (tG u) (l0 K) - bL (1 : AutomorphicRepresentationsGL.GA K (Fin 2)) (l0 K)) + bG (1 : AutomorphicRepresentationsGL.GA K (Fin 2)) := by
    have : bL (tG u * A) (l0 K) = bL (tG u) (l0 K) + 4 * τ * Fintype.card (AutomorphicRepresentationsGL.CP K) := hfl
    rw [this, hτ]; unfold bG; ring
  rw [h4]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) le_rfl)
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
open NumberField Matrix Module MeasureTheory
open AdelicSymplecticBasics (Pl Fv toV)
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms SimpleTraceFormula
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG isClosedEmbedding_jG aT)
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
variable {K : Type} [Field K] [NumberField K]
theorem bL_scA_zpow_mul (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) {W : Submodule K (Fin 2 → K)} (hW : finrank K W = 1) :
    bL ((AutomorphicRepresentationsGL.scA z : AutomorphicRepresentationsGL.GA K (Fin 2)) ^ m * x) W = bL x W := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih => rw [_root_.zpow_add_one, mul_assoc, ih, bL_scA_mul z x hW]
  | pred m ih =>
    rw [_root_.zpow_sub_one, mul_assoc, ih]
    have := bL_scA_mul z ((AutomorphicRepresentationsGL.scA z : AutomorphicRepresentationsGL.GA K (Fin 2))⁻¹ * x) hW
    rwa [mul_inv_cancel_left, eq_comm] at this
theorem map_inv_map (η : GL (Fin 2) K) (W : Submodule K (Fin 2 → K)) :
    (W.map (Matrix.toLin' (η⁻¹).val)).map (Matrix.toLin' η.val) = W := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one, Submodule.map_id]
theorem map_inv_map' (η : GL (Fin 2) K) (W : Submodule K (Fin 2 → K)) :
    (W.map (Matrix.toLin' η.val)).map (Matrix.toLin' (η⁻¹).val) = W := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one, Submodule.map_id]
theorem rk_map (η : GL (Fin 2) K) {W : Submodule K (Fin 2 → K)} (hW : finrank K W = 1) :
    finrank K (W.map (Matrix.toLin' η.val)) = 1 := by
  have a := Submodule.finrank_map_le (Matrix.toLin' η.val) W
  have b := Submodule.finrank_map_le (Matrix.toLin' (η⁻¹).val) (W.map (Matrix.toLin' η.val))
  rw [map_inv_map' η W] at b
  omega
def lG (η : GL (Fin 2) K) : Submodule K (Fin 2 → K) := (l0 K).map (Matrix.toLin' (η⁻¹).val)
theorem finrank_rationalLine (η : GL (Fin 2) K) : finrank K (lG η) = 1 := rk_map _ rk_l0
theorem bG_ratG_mul_eq_bL_lG (d1 : DegreeInvariance) (η : GL (Fin 2) K) (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) :
    bG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * (AutomorphicRepresentationsGL.scA z) ^ m * x) = bL x (lG η) := by
  have := bL_ratG_mul_map d1 η ((AutomorphicRepresentationsGL.scA z) ^ m * x) (lG η)
  rw [lG, map_inv_map, ← mul_assoc] at this
  show bL _ (l0 K) = _
  rw [this]; exact bL_scA_zpow_mul z m x (finrank_rationalLine η)
theorem bG_le_abs_bG_ratG_mul (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (η : GL (Fin 2) K) (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (m : ℤ) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) :
    bG x ≤ |bG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * (AutomorphicRepresentationsGL.scA z) ^ m * x)| := by
  rw [bG_ratG_mul_eq_bL_lG d1]
  by_cases h : l0 K = lG η
  · rw [← h]; exact le_abs_self _
  · have := lineHeight_add_nonpos d2 x rk_l0 (finrank_rationalLine η) h
    exact (by unfold bG; linarith : bG x ≤ -bL x (lG η)).trans (neg_le_abs _)
theorem fin_arith {X m M L b C ε : ℝ} (hX : X * Real.exp m ≤ M * L) (X0 : 0 ≤ X) (m0 : 0 ≤ m) (L0 : 0 ≤ L)
    (hb : ε * b ≤ |C| + m) : X ≤ (|M| * Real.exp |C|) * L ∧ X ≤ (|M| * Real.exp |C|) * L * Real.exp (-ε * b) := by
  have e1 : 1 ≤ Real.exp m := Real.one_le_exp m0
  have e2 : 1 ≤ Real.exp |C| := Real.one_le_exp (abs_nonneg _)
  have hM : M * L ≤ |M| * L := mul_le_mul_of_nonneg_right (le_abs_self _) L0
  have hML : 0 ≤ |M| * L := by positivity
  constructor
  · calc X ≤ X * Real.exp m := le_mul_of_one_le_right X0 e1
      _ ≤ |M| * L := hX.trans hM
      _ ≤ |M| * L * Real.exp |C| := le_mul_of_one_le_right hML e2
      _ = _ := by ring
  · have e5 : Real.exp (-m) ≤ Real.exp |C| * Real.exp (-ε * b) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e6 : X = X * Real.exp m * Real.exp (-m) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [e6]
    calc _ ≤ (|M| * L) * Real.exp (-m) := mul_le_mul_of_nonneg_right (hX.trans hM) (Real.exp_pos _).le
      _ ≤ (|M| * L) * (Real.exp |C| * Real.exp (-ε * b)) := mul_le_mul_of_nonneg_left e5 hML
      _ = _ := by ring
theorem cusp_convolution_exp_decay [IsEmpty (AutomorphicRepresentationsGL.RP K)] (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (s : SimpleTraceFormula.Soft K 2) {c : ℝ} (hc : 0 < c) [LG (AutomorphicRepresentationsGL.GA K (Fin 2))]
    [Countable (Gam K 2 c)] (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin 2))) [IsTwoSidedHaarMeasure μ] (D : Set (AutomorphicRepresentationsGL.GA K (Fin 2)))
    (hD : IsFundamentalDomain (Gam K 2 c) D μ) (a : ArchimedeanGL₄ K 2 → ℂ) (f : GF K 2 → ℂ) (ha : SmI a) (hf : IsLocallyConstantCompactSupport₂ f) :
    ∃ B ε : ℝ, 0 < ε ∧ ∀ φ ∈ SymplecticTransfer.C2 (Gam K 2 c) (AdelicUnipotentRadicals K 2) μ D, ∀ g,
      ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ B * fundamentalDomainL2Norm μ D φ ∧
      ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ B * fundamentalDomainL2Norm μ D φ * Real.exp (-ε * bG g) := by
  haveI := s.lgF
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin 2)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin 2) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have hn : 0 < 2 := two_pos
  have hmem : ∀ γ ∈ Gam K 2 c, ∃ (η : GL (Fin 2) K) (m : ℤ), γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ m :=
    fun γ h => let ⟨p, hp, _⟩ := (s.mem hn c hc γ).1 h; ⟨p.1, p.2, hp⟩
  obtain ⟨ω, E, c', r, hω, hE, hU, h4⟩ := CuspFormSmoothing.exists_siegel_decomposition_adelic hn χ P hc
  have g3 := fun c0 (_ : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin 2)) c0)) =>
    CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := Gam K 2 c) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc hn c hc) (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) c0
  have g4 := CuspFormSmoothing.kernel_smooth_testFunction_adelic (s.smoothInverse a ha).1 ha hf
  have g5 := CuspFormSmoothing.awA (A := a) s.tdF hf
  have g2 : ∀ {Ω : Set (AutomorphicRepresentationsGL.GA K (Fin 2))}, IsCompact Ω → ∀ {ω Y : Set (GL (Fin 2) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K))},
      IsCompact ω → IsCompact Y → _ := fun {_} hΩ {_ _} hω hY => CuspFormSmoothing.countA hn χ hc hmem hΩ hω hY
  obtain ⟨M, hM⟩ := exists_decay_bound_linear_L2_norm (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) (j := LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin 2)) P μ hD
    (fun c0 hc0 => CuspFormSmoothing.nh_jG_of_exists_lt c0 hc0) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG c' r hω hE hU g2 (fun c0 _ => g3 c0 inferInstance) CuspFormSmoothing.mkA (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) g4 g5
  obtain ⟨C, hC⟩ := height_sub_bounded_on_siegel_set (K := K) d1 hω hU ((hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt)
  set d : ℝ := ((Fintype.card (AutomorphicRepresentationsGL.CP K) : ℕ) : ℝ) with hd
  have d0 : 0 < d := by
    rcases LocalHarmonicAnalysis.FlathNumberField.nonempty_realPlace_or_complexPlace₂ K with h | h
    · exact absurd h (not_nonempty_iff.2 inferInstance)
    · rw [hd]; exact_mod_cast Fintype.card_pos_iff.2 h
  refine ⟨|M| * Real.exp |(1 / (2 * d)) * (C + 2 * d * |c'|)|, 1 / (2 * d), by positivity, fun φ hφ g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, t, dd, hdd, k, hk, ht, hr, e1⟩ := h4 g
  obtain ⟨η, m, rfl⟩ := hmem γ hγ
  set γ := AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ m with hγd
  have eφ : ∫ x, a x.1 * f x.2 * φ (g * x) ∂μ = LocalHarmonicAnalysis.CuspFormDecay.cv μ (fun x => a x.1 * f x.2) φ (γ * g) := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, hφ.2.1 γ hγ]
  have h0 := ht 0 1 (Fin.zero_le _)
  have hr' : |t 0 + t 1| ≤ r := by rwa [Fin.sum_univ_two] at hr
  have hB := hM φ hφ (γ * g) υ hυ t dd hdd k hk h0 hr' e1
  rw [← eφ] at hB
  have hS := hC (γ * g) υ hυ _ ⟨_, ⟨dd, hdd, rfl⟩, k, hk, rfl⟩ t e1
  have hle := bG_le_abs_bG_ratG_mul d1 d2 η (AutomorphicRepresentationsGL.aI c) m g
  have hb : (1 / (2 * d)) * bG g ≤ |(1 / (2 * d)) * (C + 2 * d * |c'|)| + max 0 (t 0 - t 1) := by
    have a1 : bG g ≤ C + 2 * d * |t 0 - t 1| := by
      have := abs_sub_abs_le_abs_sub (bG (γ * g)) (2 * d * (t 0 - t 1))
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * d)] at this
      linarith
    have a2 : |t 0 - t 1| ≤ max 0 (t 0 - t 1) + |c'| := by
      rw [abs_le]
      have := le_max_left 0 (t 0 - t 1)
      have := le_max_right 0 (t 0 - t 1)
      have := le_abs_self c'
      have := abs_nonneg c'
      constructor <;> linarith
    have a3 : bG g ≤ (C + 2 * d * |c'|) + 2 * d * max 0 (t 0 - t 1) := by nlinarith
    have a4 : 0 < 1 / (2 * d) := by positivity
    calc _ ≤ (1 / (2 * d)) * ((C + 2 * d * |c'|) + 2 * d * max 0 (t 0 - t 1)) := mul_le_mul_of_nonneg_left a3 a4.le
      _ = (1 / (2 * d)) * (C + 2 * d * |c'|) + max 0 (t 0 - t 1) := by field_simp
      _ ≤ _ := add_le_add (le_abs_self _) le_rfl
  exact fin_arith hB (norm_nonneg _) (le_max_left _ _) ENNReal.toReal_nonneg hb
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
variable {K : Type} [Field K] [NumberField K]
theorem map_l0 (η : GL (Fin 2) K) : (l0 K).map (Matrix.toLin' η.val) = Submodule.span K {fun a => η.val a 0} := by
  rw [l0, Submodule.map_span, Set.image_singleton]
  congr 2
  funext a
  simp [Matrix.toLin'_apply, Matrix.mulVec_single]
theorem mem_l0 {v : Fin 2 → K} (h : v 1 = 0) : v ∈ l0 K := by
  refine Submodule.mem_span_singleton.2 ⟨v 0, ?_⟩
  funext a; fin_cases a <;> simp [h]
theorem of_mem_l0 {v : Fin 2 → K} (h : v ∈ l0 K) : v 1 = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  simp
theorem lG_eq_l0_iff {η : GL (Fin 2) K} : lG η = l0 K ↔ η.val 1 0 = 0 := by
  constructor
  · intro h
    have e : (l0 K).map (Matrix.toLin' η.val) = l0 K := by
      have := map_inv_map η (l0 K)
      rwa [← lG, h] at this
    rw [map_l0] at e
    have : (fun a => η.val a 0) ∈ l0 K := e ▸ Submodule.mem_span_singleton_self _
    exact of_mem_l0 this
  · intro h
    have e : (l0 K).map (Matrix.toLin' η.val) = l0 K := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [rk_map η rk_l0, rk_l0])
      rw [map_l0, Submodule.span_le, Set.singleton_subset_iff]
      exact mem_l0 h
    show (l0 K).map _ = _
    conv_lhs => rw [← e]
    exact map_inv_map' η _
theorem exists_rationalLine_eq {W : Submodule K (Fin 2 → K)} (hW : finrank K W = 1) : ∃ η : GL (Fin 2) K, lG η = W := by
  obtain ⟨v, v0, hv⟩ := finrank_eq_one_iff'.1 hW
  have sp : W = Submodule.span K {(v : Fin 2 → K)} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, e⟩ := hv ⟨w, hw⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val e⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact v.2
  have key : ∃ η : GL (Fin 2) K, ∀ a, η.val a 0 = (v : Fin 2 → K) a := by
    by_cases h : (v : Fin 2 → K) 0 = 0
    · have h1 : (v : Fin 2 → K) 1 ≠ 0 := fun h1 => v0 (Subtype.ext (by
        funext a; fin_cases a <;> simp [h, h1]))
      refine ⟨GeneralLinearGroup.mkOfDetNeZero !![(v : Fin 2 → K) 0, 1; (v : Fin 2 → K) 1, 0] (by simp [Matrix.det_fin_two, h, h1]), fun a => ?_⟩
      fin_cases a <;> simp [GeneralLinearGroup.mkOfDetNeZero]
    · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![(v : Fin 2 → K) 0, 0; (v : Fin 2 → K) 1, 1] (by simp [Matrix.det_fin_two, h]), fun a => ?_⟩
      fin_cases a <;> simp [GeneralLinearGroup.mkOfDetNeZero]
  obtain ⟨η, hη⟩ := key
  refine ⟨η⁻¹, ?_⟩
  show (l0 K).map (Matrix.toLin' ((η⁻¹)⁻¹).val) = W
  rw [inv_inv, map_l0, sp]
  congr 2
  exact funext hη
theorem polygon_one_le_max (d2 : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) {T : ℝ} (hT : ∀ η, bL x (lG η) ≤ T) : pol d2 x 1 ≤ max 0 (T / 2) := by
  have fr : finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  obtain ⟨h0, h2, hw, -, -⟩ := hn1 K _ (adelicDegreeFunction d2 x)
  rw [fr] at h2
  have e2 : (adelicDegreeFunction d2 x).deg ⊤ = deg x ⊤ := rfl
  rw [e2] at h2
  have gp : (adelicDegreeFunction d2 x).gap 1 = 2 * (adelicDegreeFunction d2 x).p 1 - deg x ⊤ := by
    show 2 * (adelicDegreeFunction d2 x).p 1 - (adelicDegreeFunction d2 x).p 0 - (adelicDegreeFunction d2 x).p 2 = _
    rw [h0, h2]; ring
  have pl : pol d2 x 1 = (adelicDegreeFunction d2 x).p 1 - deg x ⊤ / 2 := by
    unfold pol; push_cast; ring
  rw [pl]
  by_cases hg : 0 < (adelicDegreeFunction d2 x).gap 1
  · have e := (hn2 K _ (adelicDegreeFunction d2 x)).2.1 1 le_rfl (by rw [fr]; norm_num) hg
    obtain ⟨W, hW, e'⟩ := hw 1 (by rw [fr]; norm_num)
    obtain ⟨η, rfl⟩ := exists_rationalLine_eq hW
    have := hT η
    have e3 : (adelicDegreeFunction d2 x).deg (lG η) = deg x (lG η) := rfl
    rw [← e, ← e', e3]
    unfold bL at this
    exact (by linarith : _ ≤ T / 2).trans (le_max_right _ _)
  · rw [gp] at hg
    exact (by linarith : _ ≤ (0 : ℝ)).trans (le_max_left _ _)
theorem continuous_complexLocalNorm (w : AutomorphicRepresentationsGL.CP K) {k : ℕ} (b : Matrix (Fin 2) (Fin k) K) : Continuous fun g : GL (Fin 2) ℂ => nuC w g b := by
  unfold nuC
  have c0 : Continuous fun g : GL (Fin 2) ℂ => (g⁻¹).val := Units.continuous_val.comp continuous_inv
  have c1 : Continuous fun g : GL (Fin 2) ℂ => (g⁻¹).val * b.map (AutomorphicRepresentationsGL.coE w) := c0.matrix_mul continuous_const
  exact Complex.continuous_re.comp ((c1.matrix_conjTranspose.matrix_mul c1).matrix_det)
theorem zero_lt_dK : 0 < AntidiagonalForm.dK K := by
  have a0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.RP K) := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP K) := Nat.cast_nonneg _
  have l := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold AntidiagonalForm.dK
  refine mul_pos ?_ l
  rcases LocalHarmonicAnalysis.FlathNumberField.nonempty_realPlace_or_complexPlace₂ K with hne | hne
  · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.RP K) := by exact_mod_cast Fintype.card_pos_iff.2 hne
    linarith
  · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP K) := by exact_mod_cast Fintype.card_pos_iff.2 hne
    linarith
theorem exists_compact_of_height_le (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) (T : ℝ) : ∃ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin 2)), IsCompact Ω ∧ ∀ x : AutomorphicRepresentationsGL.GA K (Fin 2),
    (∀ η, bL x (lG η) ≤ T) → ∃ (η : GL (Fin 2) K) (z : ℤ), AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * (sc2 K z * x) ∈ Ω := by
  have dp : 0 < AntidiagonalForm.dK K := zero_lt_dK
  set L : ℝ := 2 * AntidiagonalForm.dK K with hL
  have Lp : 0 < L := by positivity
  have m0 : 0 ≤ max 0 (T / 2) := le_max_left _ _
  obtain ⟨Ω, hΩ, hc⟩ := cpt d1 K 2 d2 (max 0 (T / 2) + L) one_le_two
  refine ⟨Ω, hΩ, fun x hx => ?_⟩
  set z : ℤ := -⌊deg x ⊤ / L⌋ with hz
  have d : deg (sc2 K z * x) ⊤ = L * Int.fract (deg x ⊤ / L) := by
    rw [AntidiagonalForm.deg_sc, rk_top, Int.fract, hz, mul_sub, mul_div_cancel₀ _ Lp.ne', hL]
    push_cast
    ring
  have f0 := Int.fract_nonneg (deg x ⊤ / L)
  have f1 := Int.fract_lt_one (deg x ⊤ / L)
  obtain ⟨γ, hγ⟩ := hc (sc2 K z * x) (fun k h1 h2' => by
      obtain rfl : k = 1 := by omega
      have := polygon_one_le_max d2 (sc2 K z * x) (T := T) fun η => by rw [bL_sc2_mul z x (finrank_rationalLine η)]; exact hx η
      linarith) (by rw [d]; positivity) (by rw [d]; nlinarith)
  exact ⟨γ, z, hγ⟩
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix Module
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum TwistedTraceFormula.C
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0 eH)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem wI0 (i : AutomorphicRepresentationsGL.CP E) : wI (A0 E 1) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
theorem sw0 (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (1 + 1)) ℂ) : sw (A0 E 1) i g = g := by
  have : (A0 E 1).φ i = AutomorphicRepresentationsGL.coE (wI (A0 E 1) i) := by
    rw [show wI (A0 E 1) i = i from wI0 i]; rfl
  unfold sw
  rw [if_pos this]
  rfl
instance rpE : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)⟩
theorem card_complexPlaces_pos₄ : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  rcases LocalHarmonicAnalysis.FlathNumberField.nonempty_realPlace_or_complexPlace₂ E with h | h
  · exact absurd h (not_nonempty_iff.2 inferInstance)
  · exact Fintype.card_pos_iff.2 h
theorem archimedean_component_eq (x : AutomorphicRepresentationsGL.GA E (Fin (1 + 1))) (i : AutomorphicRepresentationsGL.CP E) : (eH E 1 x).1 i = x.1.2 i := by
  refine (UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply (A0 E 1) 1 x.1 i).trans ?_
  show 1 * _ * 1⁻¹ = _
  rw [one_mul, inv_one, mul_one, sw0, wI0]
theorem inf_symm (y : (A0 E 1).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) (i : AutomorphicRepresentationsGL.CP E) : ((eH E 1).symm y).1.2 i = y.1 i := by
  rw [← archimedean_component_eq]; simp
theorem fin_symm (y : (A0 E 1).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) : ((eH E 1).symm y).2 = e0 E (1 + 1) y.2 := rfl
def bC (y : (A0 E 1).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) : ℝ := bG ((eH E 1).symm y)
theorem bC_eH_eq_bG (x : AutomorphicRepresentationsGL.GA E (Fin 2)) : bC (eH E 1 x) = bG x := by simp [bC]
theorem lipschitz_exists_bound_bC_mul_sub_of_isCompact (d1 : DegreeInvariance) (Q : Set ((A0 E 1).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1)))) (hQ : IsCompact Q) : ∃ C : ℝ, ∀ x, ∀ q ∈ Q, |bC (x * q) - bC x| ≤ C := by
  obtain ⟨C, hC⟩ := lipschitz_exists_bound_bL_mul_sub_of_isCompact d1 (hQ.image (eH E 1).symm.continuous)
  exact ⟨C, fun x q hq => by
    have := hC ((eH E 1).symm q) ⟨q, hq, rfl⟩ ((eH E 1).symm x) (l0 E) rk_l0
    show |bL ((eH E 1).symm (x * q)) (l0 E) - _| ≤ C
    rw [map_mul]; exact this⟩
theorem meas_deg [LG (GiTwo E)] (y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) {k : ℕ} (b : Matrix (Fin 2) (Fin k) E) :
    Measurable fun x : (A0 E 1).ArchimedeanGLProduct => degB ((eH E 1).symm (x, y)) b := by
  unfold degB
  simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_sub, inf_symm, fin_symm]
  refine Measurable.sub_const (Measurable.neg (Finset.measurable_sum _ fun w _ => ?_)) _
  have hc : Continuous fun x : (A0 E 1).ArchimedeanGLProduct => nuC w (x w) b :=
    (continuous_complexLocalNorm w b).comp (show Continuous fun x : (A0 E 1).ArchimedeanGLProduct => x w from continuous_apply _)
  exact Real.measurable_log.comp hc.measurable
theorem measurable_height_archimedean [LG (GiTwo E)] (y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) : Measurable fun x : (A0 E 1).ArchimedeanGLProduct => bC (x, y) := by
  unfold bC bG bL deg
  exact ((meas_deg y _).const_mul 2).sub (meas_deg y _)
theorem Kf_split (u : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) (hu : u ∈ KfTwo E) : ∃ κ ∈ ArithmeticGroupCohomology.prodGL fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2), ∃ z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ,
    e0 E (1 + 1) u = κ * GeneralLinearGroup.scalar _ z := by
  obtain ⟨κ, hκ, e⟩ := Subgroup.mem_map.1 (show projPGLTwo E u ∈ ArithmeticGroupCohomology.prodSubgroupPGL fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2) from hu)
  have h := QuotientGroup.eq.1 e
  rw [GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨κ, hκ, z, by
    show _ = κ * GeneralLinearGroup.scalar _ z
    rw [hz]
    simp [projPGLTwo]
    rfl⟩
theorem bC_mul_right_invariant (d1 : DegreeInvariance) {k : (A0 E 1).ArchimedeanGLProduct} (hk : ∀ i, (k i).valᴴ * (k i).val = 1) {u : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))} (hu : u ∈ KfTwo E)
    (x : (A0 E 1).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) : bC (x.1 * k, x.2 * u) = bC x := by
  obtain ⟨κf, hκ, z, e⟩ := Kf_split u hu
  set q := (eH E 1).symm (k, u) with hq
  let κ : AutomorphicRepresentationsGL.GA E (Fin 2) := (q.1, κf)
  let c : AutomorphicRepresentationsGL.IdeleGroup₃ E := ((1, 1), z)
  have eq : q = κ * AutomorphicRepresentationsGL.scA c := by
    refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)) ?_
    · show _ = q.1.2 w * GeneralLinearGroup.scalar _ 1
      simp
    · show e0 E (1 + 1) u = _
      rw [e]; rfl
  have hκK : κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E 2 := Subgroup.subset_closure ⟨fun w => isEmptyElim w, fun w => by
      show q.1.2 w ∈ _
      rw [hq, inf_symm]
      exact Subgroup.subset_closure (hk w), fun v => by
      have := (Subgroup.mem_iInf.1 hκ) v
      exact this⟩
  have hm : (x.1 * k, x.2 * u) = x * (k, u) := rfl
  show bL _ (l0 E) = bL _ (l0 E)
  rw [hm, map_mul, ← hq, eq, ← mul_assoc]
  have hc : ∀ y : AutomorphicRepresentationsGL.GA E (Fin 2), y * AutomorphicRepresentationsGL.scA c = AutomorphicRepresentationsGL.scA c * y := fun y => by
    first | exact AutomorphicRepresentationsGL.adelicScalar_comm c y | exact (AutomorphicRepresentationsGL.adelicScalar_comm c y).symm
  rw [hc, bL_scA_mul c _ rk_l0, bL_mul_of_mem_KA d1 _ hκK]
abbrev gE (η : GL (Fin 2) E) (m : ℤ) : AutomorphicRepresentationsGL.GA E (Fin 2) := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ m
theorem bC_eH_gE_mul_eq_bL (d1 : DegreeInvariance) (η : GL (Fin 2) E) (m : ℤ) (x : (A0 E 1).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (1 + 1))) :
    bC (eH E 1 (gE η m) * x) = bL ((eH E 1).symm x) (lG η) := by
  show bG ((eH E 1).symm (eH E 1 (gE η m) * x)) = _
  rw [map_mul, ContinuousMulEquiv.symm_apply_apply]
  exact bG_ratG_mul_eq_bL_lG d1 η _ m _
theorem gam_ent (η : GL (Fin 2) E) (m : ℤ) (i : AutomorphicRepresentationsGL.CP E) :
    ((eH E 1 (gE η m)).1 i).val 1 0 = AutomorphicRepresentationsGL.coE i (η.val 1 0) * (2 : ℂ) ^ m := by
  rw [map_mul, UnitaryTraceFormula.adelicEquiv_rational, UnitaryTraceFormula.MatrixAlgebraLatticeDatum.adelicEquiv_scalar_two_zpow]
  show ((A0 E 1).gl i η * GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ m).val 1 0 = _
  have hz : (GeneralLinearGroup.scalar (Fin (1 + 1)) (Units.mk0 (2 : ℂ) two_ne_zero)) ^ m =
      GeneralLinearGroup.scalar (Fin (1 + 1)) ((Units.mk0 (2 : ℂ) two_ne_zero) ^ m) := (map_zpow _ _ _).symm
  rw [hz, Units.val_mul]
  have hv : ∀ v : ℂˣ, (GeneralLinearGroup.scalar (Fin (1 + 1)) v).val = diagonal fun _ => (v : ℂ) := fun v => rfl
  rw [hv, Matrix.mul_diagonal, Units.val_zpow_eq_zpow_val]
  rfl
theorem gam_P (η : GL (Fin 2) E) (m : ℤ) : (∀ i : AutomorphicRepresentationsGL.CP E, ((eH E 1 (gE η m)).1 i).val 1 0 = 0) ↔ η.val 1 0 = 0 := by
  constructor
  · intro h
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 (card_complexPlaces_pos₄ (E := E))
    have := h i
    rw [gam_ent] at this
    exact (mul_eq_zero.1 this).elim (fun h => (map_eq_zero _).1 h) (fun h => absurd h (zpow_ne_zero _ two_ne_zero))
  · intro h i
    rw [gam_ent, h]; simp
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix Module
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum TwistedTraceFormula.C
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0 eH)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.UpperTriangularParabolicGL2
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem sc2_eq (z : ℤ) : sc2 E (N := 2) z = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ z := by
  have e : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)) ?_
  · have e1 : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin 2)).1.2 w =
        GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℂ) two_ne_zero) := by
      exact congrArg (GeneralLinearGroup.scalar (Fin 2)) (Units.ext e)
    show (Units.mk0 (2 : ℂ) two_ne_zero ^ z) • (1 : GL (Fin 2) ℂ) = ((AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin 2)).1.2 w) ^ z
    rw [e1, ← map_zpow, scal_eq]
  · show (1 : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = ((AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin 2)).2) ^ z
    have e2 : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) : AutomorphicRepresentationsGL.GA E (Fin 2)).2 = 1 := map_one (GeneralLinearGroup.scalar (Fin 2))
    rw [e2, _root_.one_zpow]
theorem iwG {ι κ : Type} {I : Type} [Fintype I] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace (G2 I)] [LG (G2 I)]
    {S : Sym (G2 I) (I → M2) ι κ} (h : Hyp S) (x : G2 I) : ∃ p ∈ pB I, ∃ k ∈ S.K, x = p * k := by
  choose b k hk hb he using fun i => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (x i)
  refine ⟨b, fun i => hb i (show (0 : Fin 2) < 1 from Fin.zero_lt_one), k, (h.K k).2 fun i => ?_, funext he⟩
  exact AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (hk i)
variable [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E)
theorem hypU : @Hyp (AutomorphicRepresentationsGL.CP E) _ u.ι u.κ _ _ _ _ (instMeasurableSpaceHI (A0 E 1)) ‹LG (GiTwo E)› u.S :=
  @Hyp.mk (AutomorphicRepresentationsGL.CP E) _ u.ι u.κ _ _ _ _ (instMeasurableSpaceHI (A0 E 1)) ‹LG (GiTwo E)› u.S u.K u.r u.top u.lie
def parabolicDataOf : ParabolicData u.S := @para (AutomorphicRepresentationsGL.CP E) _ u.ι u.κ _ _ _ _ (instMeasurableSpaceHI (A0 E 1)) ‹LG (GiTwo E)› u.S (hypU u)
  (@iwG u.ι u.κ (AutomorphicRepresentationsGL.CP E) _ _ _ _ _ (instMeasurableSpaceHI (A0 E 1)) ‹LG (GiTwo E)› u.S (hypU u))
theorem bC_add_le_bC_flow (d1 : DegreeInvariance) (x : GiTwo E × GLTwoFiniteAdelic E) (t : ℝ) (ht : 0 ≤ t) : bC x + t ≤ bC ((parabolicDataOf u).flow t x) := by
  have hs := ((parabolicDataOf u).iw x.1).choose_spec
  set p0 := ((parabolicDataOf u).iw x.1).choose
  have h2 := hs.2.choose_spec
  set kk := (parabolicDataOf u).kk x.1 with hkk
  have hk : kk ∈ u.S.K := h2.1
  have e0 : x.1 = p0 * kk := h2.2
  have hkU := (u.K kk).1 hk
  have e1 : x.1 * kk⁻¹ = p0 := by rw [e0, mul_inv_cancel_right]
  set a := u.S.ex (parabolicDataOf u).A0 t with ha
  have f1 : (parabolicDataOf u).flow t x = ((p0 * a) * kk, x.2 * 1) := by
    show (x.1 * kk⁻¹ * a * kk, x.2) = _
    rw [e1, mul_one]
  have f2 : x = (p0 * kk, x.2 * 1) := by rw [mul_one, ← e0]
  have one_mem : (1 : GLTwoFiniteAdelic E) ∈ KfTwo E := one_mem _
  rw [f1]
  conv_lhs => rw [f2]
  rw [bC_mul_right_invariant d1 hkU one_mem (p0, x.2), bC_mul_right_invariant d1 hkU one_mem (p0 * a, x.2)]
  have e2 : ((p0 * a, x.2) : GiTwo E × GLTwoFiniteAdelic E) = (p0, x.2) * (a, 1) := by simp
  have hfl := bG_mul_diagonal_exp (K := E) d1 ((eH E 1).symm (p0, x.2)) ((eH E 1).symm (a, 1)) t
    (fun w => by rw [inf_symm]; exact hs.1 w) (Subsingleton.elim _ _) (by rw [fin_symm]; exact map_one _)
    (fun w => by
      rw [inf_symm]
      exact @ex_A0 (AutomorphicRepresentationsGL.CP E) _ u.ι u.κ _ _ _ _ (instMeasurableSpaceHI (A0 E 1)) ‹LG (GiTwo E)› u.S (hypU u) t w)
  have c1 : (1 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := by exact_mod_cast card_complexPlaces_pos₄ (E := E)
  show _ ≤ bG ((eH E 1).symm (p0 * a, x.2))
  rw [e2, map_mul, hfl]
  show bG _ + t ≤ _
  nlinarith
theorem gam_cases {γ : GiTwo E × GLTwoFiniteAdelic E} (hγ : γ ∈ u.Γ) : ∃ (η : GL (Fin 2) E) (m : ℤ), γ = eH E 1 (gE η m) := by
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hγ
  obtain ⟨p, rfl⟩ := Soft.mem_Gam.1 hh
  exact ⟨p.1, p.2, rfl⟩
theorem gE_mem (η : GL (Fin 2) E) (m : ℤ) : eH E 1 (gE η m) ∈ u.Γ :=
  Subgroup.mem_map.2 ⟨gE η m, Soft.mem_Gam.2 ⟨(η, m), rfl⟩, rfl⟩
def cU (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) : Cusps u.S u.Γ (KfTwo E) 1 where
  par := fun _ => parabolicDataOf u
  b := fun _ => bC
  ctr := fun j t ht y y' Z hZ h1 h2 => @ctr (AutomorphicRepresentationsGL.CP E) _ u.ι u.κ _ _ _ _ (instMeasurableSpaceHI (A0 E 1)) ‹LG (GiTwo E)› u.S (hypU u) t ht y y' Z hZ h1 h2
  inv := fun j γ hγ hP x => by
    obtain ⟨η, m, rfl⟩ := gam_cases u hγ
    have h0 := (gam_P η m).1 hP
    rw [bC_eH_gE_mul_eq_bL d1, lG_eq_l0_iff.2 h0]
    rfl
  uniq := fun j γ hγ x h1 h2 => by
    obtain ⟨η, m, rfl⟩ := gam_cases u hγ
    rw [bC_eH_gE_mul_eq_bL d1] at h2
    refine (gam_P η m).2 (lG_eq_l0_iff.1 ?_)
    by_contra hn
    have := lineHeight_add_nonpos d2 ((eH E 1).symm x) (finrank_rationalLine η) rk_l0 hn
    have h1' : 0 < bL ((eH E 1).symm x) (l0 E) := h1
    linarith
  right := fun j k hk v hv x => bC_mul_right_invariant d1 ((u.K k).1 hk) hv x
  meas := fun j y => measurable_height_archimedean y
  lip := fun Q hQ => by
    obtain ⟨C, hC⟩ := lipschitz_exists_bound_bC_mul_sub_of_isCompact d1 Q hQ
    exact ⟨C, fun j x q hq => hC x q hq⟩
  up := fun j x t ht => bC_add_le_bC_flow u d1 x t ht
  cmp := fun j j' hj => absurd (Subsingleton.elim j j') hj
  cpt := fun T => by
    obtain ⟨Ω, hΩ, hc⟩ := exists_compact_of_height_le (K := E) d1 d2 T
    refine ⟨eH E 1 '' Ω, hΩ.image (eH E 1).continuous, fun x hx => ?_⟩
    obtain ⟨η, z, hm⟩ := hc ((eH E 1).symm x) fun η => by
      have := hx 0 _ (gE_mem u η 0)
      rwa [bC_eH_gE_mul_eq_bL d1] at this
    rw [sc2_eq, ← mul_assoc] at hm
    refine ⟨(eH E 1 (gE η z))⁻¹, inv_mem (gE_mem u η z), _, ⟨_, hm, rfl⟩, ?_⟩
    have e : eH E 1 (gE η z * (eH E 1).symm x) = eH E 1 (gE η z) * x := by
      rw [map_mul _ (gE η z), ContinuousMulEquiv.apply_symm_apply]
    show x = (eH E 1 (gE η z))⁻¹ * eH E 1 (gE η z * (eH E 1).symm x)
    rw [e, inv_mul_cancel_left]
def matrixOfEntriesLinear (I : Type) : (I → Fin (1 + 1) → Fin (1 + 1) → ℂ) →ₗ[ℝ] (I → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) where
  toFun M i := Matrix.of (M i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
set_option maxHeartbeats 2000000 in
theorem decU (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) : SmoothedCuspFormDecay u.d.g (cU u d1 d2) := by
  intro a f hc ha hf
  have hL : ContDiff ℝ (⊤ : ℕ∞) (matrixOfEntriesLinear (AutomorphicRepresentationsGL.CP E)) := (LinearMap.toContinuousLinearMap (matrixOfEntriesLinear (AutomorphicRepresentationsGL.CP E))).contDiff
  have sa : SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E (1 + 1) => a (UnitaryBaseChange.MatrixLatticeDatum.eI (A0 E 1) 1 x) := by
    refine UnitaryBaseChange.SmoothedCuspFormBound.smooth_comp_archCoordinates (A0 E 1) 1 hc fun x => ?_
    obtain ⟨F, hF, ev⟩ := ha x
    exact ⟨F ∘ matrixOfEntriesLinear (AutomorphicRepresentationsGL.CP E), hF.comp hL, ev.mono fun y hy => by
      rw [hy]
      show F _ = F _
      congr 1
      funext i
      exact u.r y i⟩
  have sf : IsLocallyConstantCompactSupport₂ fun x => f ((e0 E (1 + 1)).symm x) :=
    ⟨hf.1.comp_continuous (e0 E (1 + 1)).symm.continuous, hf.2.comp_homeomorph (e0 E (1 + 1)).symm.toHomeomorph⟩
  have := u.d.hS.lgA
  have := u.d.cnt
  have := u.d.uh
  obtain ⟨B, ε, e0', H⟩ := cusp_convolution_exp_decay (K := E) d1 d2 u.d.hS (c := Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos u.d.μ u.d.D (u.d.hD _) _ _ sa sf
  refine ⟨B, ε, e0', fun φ y => ?_⟩
  obtain ⟨h1, h2⟩ := H φ.1 φ.2 y
  rw [EisensteinContinuation.N.norm_hilbertEmbedding]
  exact ⟨h1, fun j => by
    have : (cU u d1 d2).b j (u.d.g.e y) = bG y := bC_eH_eq_bG y
    rw [this]; exact h2⟩
theorem isCuspData_of_degree_properties (d1 : DegreeInvariance) (d2 : DegreeSupermodularNorthcott) : u.IsCuspGL2 (cU u d1 d2) where
  dec := decU u d1 d2
  par := fun x => Iff.rfl
  dir := fun i => rfl
  lp := fun Z => Iff.rfl
  ht := ⟨0, fun x => by
    show bC (eH E 1 x) = _
    rw [bC_eH_eq_bG, sub_zero]
    rfl⟩
end LocallySymmetricDeRham.UpperTriangularParabolicGL2
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
theorem cusp2_holds : CuspsExistGLTwo := fun d1 d2 E _ _ _ _ u => ⟨UpperTriangularParabolicGL2.cU u d1 d2, UpperTriangularParabolicGL2.isCuspData_of_degree_properties u d1 d2⟩
end LocallySymmetricDeRham
end
end
