import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure zI IsUnipotentEquivariant₂)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
open BaseChangeAndInduction (MeromorphicEq rankinSelbergGammaFactor gC)
def SelfDualEulerProduct : Prop := AllK fun K _ _ n => IsTotallyComplex K → ∀ (μ : Measure (G K n)) D (ν : Measure (ArchimedeanGL₃ K n)), μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
  IsSec ν → ∃ c : ℂ, c ≠ 0 ∧ ∀ (σ τ : Cusp K (Fin n)) φ φ' w w' W W' (P Pd : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv χ l t z, σ.Unitary → τ.Unitary →
    Pure true σ φ w W → Pure false τ φ' w' W' → AdmΦ Φv → (⇑Pd = fun y => (RankinSelbergTheory.D.cS K n : ℂ)⁻¹ * RankinSelbergTheory.ArchimedeanFourierTransform₂ P y) → IsCh χ l t z → ∃ x : ℝ, ∀ s : ℂ, x < s.re →
    (∀ a, HasProd (fun v => PsiE (W v) (W' v) (Φv v) (s + z v)) a →
      Zad χ μ D (PartialWhittakerCoefficient (χb K true) 1 φ) (PartialWhittakerCoefficient (χb K false) 1 φ') (RankinSelbergTheory.pureTensor₃ P (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s = c * TwistedArchimedeanZetaIntegral ν w w' P l t s * a) ∧
    ∀ a, HasProd (fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φv v)) (s + (-z) v)) a →
      Zad χ⁻¹ μ D (dualWhittaker₃ (PartialWhittakerCoefficient (χb K true) 1 φ)) (dualWhittaker₃ (PartialWhittakerCoefficient (χb K false) 1 φ')) (FT (RankinSelbergTheory.pureTensor₃ P (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) s =
        c * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l) (-t) s * a
def SelfDualArchFunctionalEquation : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (ν : Measure (ArchimedeanGL₃ k n)) (σ τ : Cusp k (Fin n)) φ φ' w w' W W'
  (P Pd : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) e u l z e' u' l' z' l₀ t, 0 < n → IsSec ν → σ.Unitary → τ.Unitary → Pure true σ φ w W →
  Pure false τ φ' w' W' → φ ≠ 0 → φ' ≠ 0 → Gd w → Gd w' → (⇑Pd = fun y => (RankinSelbergTheory.D.cS k n : ℂ)⁻¹ * RankinSelbergTheory.ArchimedeanFourierTransform₂ P y) → RankinSelbergTheory.Ind σ e u l z → RankinSelbergTheory.Ind τ e' u' l' z' →
  (∀ v a, (z v a).re = 0 ∧ (z' v a).re = 0) → ∀ s : ℂ, 0 < s.re → s.re < 1 →
  sg τ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l₀) (-t) (1 - s) = gI l l' z z' l₀ t s * TwistedArchimedeanZetaIntegral ν w w' P l₀ t s
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
namespace FinitePlaceEulerFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AdelicSymplecticBasics (Fv Pl)
variable {K : Type} [Field K] [NumberField K]
def lu (v : Pl K) (y : (FiniteAdeles₄ K)ˣ) : (Fv K v)ˣ := Units.map (ev v).toMonoidHom y
def tr (T : Finset (Pl K)) (y : (FiniteAdeles₄ K)ˣ) : (FiniteAdeles₄ K)ˣ := ∏ v ∈ T, (localIdeleEmbedding₂ v (lu v y)).2
theorem eval_localIdele_self₃ (v : Pl K) (x : (Fv K v)ˣ) : ev v (localIdeleEmbedding₂ v x).2.val = x.val := by simp [localIdeleEmbedding₂, ev_update_self]
theorem eval_localIdele_of_ne₄ {v w : Pl K} (h : w ≠ v) (x : (Fv K v)ˣ) : ev w (localIdeleEmbedding₂ v x).2.val = 1 := by simp [localIdeleEmbedding₂, ev_update_ne h]
theorem ev_tr_mem {T : Finset (Pl K)} (y : (FiniteAdeles₄ K)ˣ) {w} (h : w ∈ T) : ev w (tr T y).val = ev w y.val := by
  rw [tr, Units.coe_prod, map_prod, Finset.prod_eq_single w (fun v _ hv => eval_localIdele_of_ne₄ hv.symm _) (fun e => (e h).elim),
    eval_localIdele_self₃]
  rfl
theorem ev_tr_not {T : Finset (Pl K)} (y : (FiniteAdeles₄ K)ˣ) {w} (h : w ∉ T) : ev w (tr T y).val = 1 := by
  rw [tr, Units.coe_prod, map_prod]
  exact Finset.prod_eq_one fun v hv => eval_localIdele_of_ne₄ (fun e => h (by rw [e]; exact hv)) _
theorem lim_tr {y : (FiniteAdeles₄ K)ˣ} (hy : y ∈ IntegralFiniteAdeleUnits K) : Tendsto (fun T => tr T y) atTop (𝓝 y) := by
  refine isCompact_UO.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun T => ?_) fun x _ hx => ?_
  · refine mem_integralFiniteAdeleUnits_iff.2 fun v => ?_
    by_cases h : v ∈ T
    · rw [ev_tr_mem y h]; exact mem_integralFiniteAdeleUnits_iff.1 hy v
    · rw [ev_tr_not y h]; simp
  · refine Units.ext (ext_ev fun v => ?_)
    have c : Continuous fun a : (FiniteAdeles₄ K)ˣ => ev v a.val := (ev_cont v).comp Units.continuous_val
    have a := hx.continuousAt_comp c.continuousAt
    have b : Tendsto ((fun a : (FiniteAdeles₄ K)ˣ => ev v a.val) ∘ fun T => tr T y) atTop (𝓝 (ev v y.val)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({v} : Finset (Pl K))] with T hT
      exact (ev_tr_mem y (hT (Finset.mem_singleton_self v))).symm
    exact eq_of_nhds_neBot (a.clusterPt.mono b)
def io : (FiniteAdeles₄ K)ˣ →* IdeleGroup₃ K := MonoidHom.inr _ _
theorem io_jI_snd (v : Pl K) (x : (Fv K v)ˣ) : io (localIdeleEmbedding₂ v x).2 = localIdeleEmbedding₂ v x := rfl
theorem continuous_finiteIdeleInclusion : Continuous (io (K := K)) := continuous_const.prodMk continuous_id
theorem character_truncation_eq_prod {χ : IdeleGroup₃ K →* ℂˣ} (T : Finset (Pl K)) (y : (FiniteAdeles₄ K)ˣ) :
    χ (io (tr T y)) = ∏ v ∈ T, χ (localIdeleEmbedding₂ v (lu v y)) := by
  rw [tr, map_prod, map_prod]
  rfl
theorem character_io_eq_one_of_mem_UO {χ : IdeleGroup₃ K →* ℂˣ} (c : Continuous χ) (h : ∀ v (x : (Fv K v)ˣ), ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ v x) = 1)
    {y : (FiniteAdeles₄ K)ˣ} (hy : y ∈ IntegralFiniteAdeleUnits K) : χ (io y) = 1 := by
  have t := ((c.comp continuous_finiteIdeleInclusion).tendsto y).comp (lim_tr hy)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun T => ?_)
  simp only [Function.comp]
  rw [character_truncation_eq_prod]
  exact (Finset.prod_eq_one fun v hv => h v _ (by
    show ‖ev v y.val‖ = 1
    exact mem_integralFiniteAdeleUnits_iff.1 hy v)).symm
theorem character_finiteIdele_eq_finprod {χ : IdeleGroup₃ K →* ℂˣ} (c : Continuous χ) {z : Pl K → ℂ}
    (h : ∀ v (x : (Fv K v)ˣ), (χ (localIdeleEmbedding₂ v x) : ℂ) = (‖x.val‖ : ℂ) ^ z v) (y : (FiniteAdeles₄ K)ˣ) :
    (χ (io y) : ℂ) = ∏ᶠ v, (‖ev v y.val‖ : ℂ) ^ z v := by
  set S := (finite_mulSupport_norm_ev y).toFinset with hS
  have m : ∀ v, v ∉ S → ‖ev v y.val‖ = 1 := fun v hv => by
    by_contra e
    exact hv ((Set.Finite.mem_toFinset _).2 e)
  have hu : y * (tr S y)⁻¹ ∈ IntegralFiniteAdeleUnits K := mem_integralFiniteAdeleUnits_iff.2 fun v => by
    have e : ev v (y * (tr S y)⁻¹).val * ev v (tr S y).val = ev v y.val := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel_right]
    by_cases hv : v ∈ S
    · rw [ev_tr_mem y hv] at e
      have : ev v y.val ≠ 0 := (lu v y).ne_zero
      rw [mul_right_cancel₀ this (e.trans (one_mul _).symm)]; simp
    · rw [ev_tr_not y hv, mul_one] at e
      rw [e]; exact m v hv
  have u1 : χ (io (y * (tr S y)⁻¹)) = 1 := character_io_eq_one_of_mem_UO c (fun v x hx => Units.ext (by
    rw [h v x, hx]; simp)) hu
  have e : y = (y * (tr S y)⁻¹) * tr S y := by simp
  have e2 : (χ (io y) : ℂ) = ∏ v ∈ S, (χ (localIdeleEmbedding₂ v (lu v y)) : ℂ) := by
    conv_lhs => rw [e, map_mul, map_mul, u1, one_mul, character_truncation_eq_prod]
    rw [Units.coe_prod]
  rw [e2, finprod_eq_prod_of_mulSupport_subset (s := S)]
  · exact Finset.prod_congr rfl fun v _ => h v _
  · intro v hv
    by_contra e3
    refine hv ?_
    show (‖ev v y.val‖ : ℂ) ^ z v = 1
    rw [show ‖ev v y.val‖ = 1 from m v e3]
    simp
theorem ty (hT : IsTotallyComplex K) : IsEmpty (RP K) :=
  ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (hT.isComplex w.1)) w.2⟩
variable {χ : IdeleGroup₃ K →* ℂˣ} {l : CP K → ℤ} {t : CP K → ℝ} {z : Pl K → ℂ}
theorem character_eq_prod_mul_finprod (hT : IsTotallyComplex K) (h : IsCh χ l t z) (x : IdeleGroup₃ K) :
    (χ x : ℂ) = (∏ w, chC (l w) (t w * Complex.I) (x.1.2 w)) * ∏ᶠ v, (‖ev v x.2.val‖ : ℂ) ^ z v := by
  have := ty hT
  have e : x = ((1, x.1.2), 1) * io x.2 := by
    refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) ?_) ?_ <;> simp [io]
  rw [← h.2.1 x.1.2, ← character_finiteIdele_eq_finprod h.1 (fun v y => (h.2.2 v).2 y) x.2, ← Units.val_mul, ← map_mul, ← e]
theorem norm_complexCharacter_eq_one (k : ℤ) (r : ℝ) {u : ℂ} (hu : u ≠ 0) : ‖chC k (r * Complex.I) u‖ = 1 := by
  have p : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [chC, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self p.ne', _root_.one_zpow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos p]
  simp
theorem norm_character_eq_one₆ (hT : IsTotallyComplex K) (h : IsCh χ l t z) (x : IdeleGroup₃ K) : ‖(χ x : ℂ)‖ = 1 := by
  rw [character_eq_prod_mul_finprod hT h, norm_mul, norm_prod, Finset.prod_eq_one fun w _ => norm_complexCharacter_eq_one _ _ (x.1.2 w).ne_zero, one_mul]
  refine finprod_induction (fun a : ℂ => ‖a‖ = 1) (by simp) (fun a b p q => by rw [norm_mul, p, q, one_mul]) fun v => ?_
  have : ‖ev v x.2.val‖ ≠ 0 := norm_ne_zero_iff.2 (lu v x.2).ne_zero
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_le_of_ne (norm_nonneg _) this.symm), (h.2.2 v).1]
  simp
theorem complexCharacter_neg_eq_inv (k : ℤ) (r : ℝ) {u : ℂ} (hu : u ≠ 0) :
    chC (-k) ((-r : ℝ) * Complex.I) u = (chC k (r * Complex.I) u)⁻¹ := by
  have p : 0 < ‖u‖ := norm_pos_iff.2 hu
  simp only [chC, _root_.zpow_neg, mul_inv]
  congr 1
  rw [← Complex.cpow_neg]
  congr 1
  push_cast
  ring
theorem hasCharacterComponents_inv (h : IsCh χ l t z) : IsCh χ⁻¹ (-l) (-t) (-z) := by
  refine ⟨h.1.inv, fun x => ?_, fun v => ⟨by simp [(h.2.2 v).1], fun x => ?_⟩⟩
  · simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h.2.1 x, Pi.neg_apply]
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ => (complexCharacter_neg_eq_inv _ _ (x w).ne_zero).symm
  · simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, (h.2.2 v).2 x, Pi.neg_apply, Complex.cpow_neg]
end FinitePlaceEulerFactors
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure zI IsUnipotentEquivariant₂)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
open BaseChangeAndInduction (MeromorphicEq rankinSelbergGammaFactor gC)
def sJ {K : Type} [Field K] (n : ℕ) (l₀ : CP K → ℤ) [Fintype (CP K)] : ℂ := ∏ v, chC (l₀ v) 0 (SymplecticTransfer.Jn n ℂ).val.det
def ArchFunctionalEquation : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (ν : Measure (ArchimedeanGL₃ k n)) (σ τ : Cusp k (Fin n)) φ φ' w w' W W'
  (P Pd : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) e u l z e' u' l' z' l₀ t, 0 < n → IsSec ν → σ.Unitary → τ.Unitary → Pure true σ φ w W →
  Pure false τ φ' w' W' → φ ≠ 0 → φ' ≠ 0 → Gd w → Gd w' → (⇑Pd = fun y => (RankinSelbergTheory.D.cS k n : ℂ)⁻¹ * RankinSelbergTheory.ArchimedeanFourierTransform₂ P y) → RankinSelbergTheory.Ind σ e u l z → RankinSelbergTheory.Ind τ e' u' l' z' →
  (∀ v a, (z v a).re = 0 ∧ (z' v a).re = 0) → ∀ s : ℂ, 0 < s.re → s.re < 1 →
  sg τ * sJ n l₀ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l₀) (-t) (1 - s) = gI l l' z z' l₀ t s * TwistedArchimedeanZetaIntegral ν w w' P l₀ t s
end CyclicBaseChange.E.S
end
end
