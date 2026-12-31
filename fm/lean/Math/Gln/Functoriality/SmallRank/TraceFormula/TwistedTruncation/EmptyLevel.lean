import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LevelData
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonsAlongFlow
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem reverseIndices_eq_conj_antidiagonal {R : Type} [CommRing R] {N : ℕ} (g : GL (Fin N) R) : rvG N R g = w0 R N * g * w0 R N := by
  refine Units.ext ?_
  show (rvG N R g).val = ReversalMatrix₆ R N * g.val * ReversalMatrix₆ R N
  rw [mul_antidiagonal_eq_submatrix, Wm_mul_eq_submatrix_rev]
  ext a b
  rw [FundamentalDomainFolding.reverseIndices_val]; rfl
theorem wI_A0_eq_self₂ (i : AutomorphicRepresentationsGL.CP E) : wI (UnitaryTraceFormula.A0 E n) i = i :=
  Subtype.ext (by show InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1; rw [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding])
theorem sw_A0_eq_self₂ (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (n + 1)) ℂ) : sw (UnitaryTraceFormula.A0 E n) i g = g := by
  unfold sw
  rw [if_pos (by rw [wI_A0_eq_self₂]; rfl)]; rfl
theorem eI_A0_one_eq_snd (x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1)) (i : AutomorphicRepresentationsGL.CP E) : eI (UnitaryTraceFormula.A0 E n) 1 x i = x.2 i := by
  show (1 : GL (Fin (n + 1)) ℂ) * sw (UnitaryTraceFormula.A0 E n) i (x.2 (wI (UnitaryTraceFormula.A0 E n) i)) * (1 : GL (Fin (n + 1)) ℂ)⁻¹ = _
  rw [sw_A0_eq_self₂, wI_A0_eq_self₂, one_mul, inv_one, mul_one]
theorem hermitianInvolution_complexPlace (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (w : AutomorphicRepresentationsGL.CP E) : (UnitaryTraceFormula.thH E n x).1.2 w = (star (x.1.2 w))⁻¹ := by
  have := UnitaryTraceFormula.adelicInvolution_infinite x w
  rwa [eI_A0_one_eq_snd, eI_A0_one_eq_snd] at this
theorem rr0_complexPlace_eq_w0 (w : AutomorphicRepresentationsGL.CP E) : (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n).1.2 w = w0 ℂ (n + 1) := w0_map _
theorem finitePart_eq_antidiagonal : (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n).2 = w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) := w0_map _
theorem hermitianInvolution_eq_conj (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : UnitaryTraceFormula.thH E n x = UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * thJ x * (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n)⁻¹ := by
  refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_
  · rw [hermitianInvolution_complexPlace]
    show _ = (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n).1.2 w * (thJ x).1.2 w * ((UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n).1.2 w)⁻¹
    rw [rr0_complexPlace_eq_w0, w0_inv]
    show _ = _ * rvG (n + 1) ℂ (star (x.1.2 w))⁻¹ * _
    rw [reverseIndices_eq_conj_antidiagonal]
    simp only [mul_assoc, w0_mul_self, mul_one]
    rw [← mul_assoc, w0_mul_self, one_mul]
  · rw [UnitaryTraceFormula.adelicInvolution_snd]
    show _ = (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n).2 * (thJ x).2 * ((UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n).2)⁻¹
    rw [finitePart_eq_antidiagonal, w0_inv]
    show _ = _ * rvG (n + 1) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x.2)⁻¹ * _
    rw [reverseIndices_eq_conj_antidiagonal]
    simp only [mul_assoc, w0_mul_self, mul_one]
    rw [← mul_assoc, w0_mul_self, one_mul]
theorem twoPowScalar_one {N : ℕ} : sc2 E (N := N) 1 = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) := by
  refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_
  · refine Units.ext ?_
    ext a b
    have e : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
    simp [sc2, AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0), Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  · exact (map_one _).symm
theorem twoPowScalar_zpow {N : ℕ} (k : ℤ) : sc2 E (N := N) k = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) ^ k := by
  rw [← twoPowScalar_one]
  induction k using Int.induction_on with
  | zero => simpa using FundamentalDomainFolding.twoPowScalar_zero
  | succ i ih => rw [FundamentalDomainFolding.twoPowScalar_add, ih, _root_.zpow_add_one]
  | pred i ih =>
    have h1 : sc2 E (N := N) (-1) = (sc2 E (N := N) 1)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← FundamentalDomainFolding.twoPowScalar_add]; simpa using FundamentalDomainFolding.twoPowScalar_zero)
    rw [show -(i : ℤ) - 1 = -(i : ℤ) + -1 by ring, FundamentalDomainFolding.twoPowScalar_add, ih, h1, _root_.zpow_add, _root_.zpow_neg_one]
theorem mem_rationalLevi_empty {N : ℕ} (γ : GL (Fin N) E) : γ ∈ RationalLevi E (N := N) ∅ :=
  FundamentalDomainFolding.mem_rationalLevi.2 fun a b h => (h (by simp [bk])).elim
theorem rat_mem (γ : GL (Fin (n + 1)) E) (c : ℝ) : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ ∈ SimpleTraceFormula.Gam E (n + 1) c :=
  Subgroup.mem_sup_left ⟨_, rfl⟩
theorem twoPowScalar_mem_lattice (k : ℤ) : sc2 E (N := n + 1) k ∈ SimpleTraceFormula.Gam E (n + 1) (Real.log 2) := by
  rw [twoPowScalar_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) _
def bj (p : ↥(RationalLevi E (N := n + 1) ∅) × ℤ) : ↥(SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) :=
  ⟨UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2,
    mul_mem (mul_mem (UnitaryTraceFormula.conjugatingElement_mem_lattice _) (rat_mem _ _)) (twoPowScalar_mem_lattice _)⟩
theorem twoPowScalar_inj {N : ℕ} {j k : ℤ} (h : sc2 E (N := N + 1) j = sc2 E k) : j = k := by
  have w : AutomorphicRepresentationsGL.CP E := ⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩
  have h1 : (sc2 E (N := N + 1) j).1.2 w = (sc2 E k).1.2 w := by rw [h]
  have h2 := congrArg (fun g : GL (Fin (N + 1)) ℂ => g.val 0 0) h1
  have e : ∀ m : ℤ, ((sc2 E (N := N + 1) m).1.2 w).val 0 0 = (2 : ℂ) ^ m := fun m => by
    show ((Units.mk0 (2 : ℂ) two_ne_zero ^ m • (1 : GL (Fin (N + 1)) ℂ))).val 0 0 = _
    rw [FundamentalDomainFolding.sc_val]; simp
  have h3 : (2 : ℂ) ^ j = 2 ^ k := by
    have := h2
    simp only [e] at this
    exact this
  have h4 : (2 : ℝ) ^ j = 2 ^ k := by simpa [norm_zpow] using congrArg norm h3
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h4
theorem rat_inj {N : ℕ} {γ γ' : GL (Fin N) E} (h : (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ).2 = (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ').2) : γ = γ' := by
  have h1 : GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ = GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ' := h
  refine Units.ext (Matrix.ext fun a b => (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective ?_)
  simpa using congrArg (fun g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => g.val a b) h1
theorem bj_bijective : Function.Bijective (bj (E := E) (n := n)) := by
  constructor
  · rintro ⟨⟨γ, hγ⟩, j⟩ ⟨⟨γ', hγ'⟩, k⟩ h
    have h1 : UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E j = UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ' * sc2 E k := congrArg Subtype.val h
    have h2 : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E j = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ' * sc2 E k := by
      simpa only [mul_assoc, mul_right_inj] using h1
    have h3 : γ = γ' := rat_inj (by simpa [sc2] using congrArg Prod.snd h2)
    subst h3
    exact Prod.ext rfl (twoPowScalar_inj (mul_left_cancel h2))
  · rintro ⟨g, hg⟩
    obtain ⟨p, rfl⟩ := SimpleTraceFormula.Soft.mem_Gam.1 hg
    refine ⟨(⟨w0 E (n + 1) * p.1, mem_rationalLevi_empty _⟩, p.2), Subtype.ext ?_⟩
    show UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (w0 E (n + 1) * p.1) * sc2 E p.2 = _
    rw [map_mul, twoPowScalar_zpow, ← mul_assoc, show UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (w0 E (n + 1)) from rfl, ← map_mul, w0_mul_self, map_one, one_mul]
theorem kernel_eq_leviKernel_empty (f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) :
    SimpleTraceFormula.AutomorphicKernel (SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) f (UnitaryTraceFormula.thH E n x) x = leviTwistedKernel ∅ (fun y => f (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * y)) x := by
  unfold SimpleTraceFormula.AutomorphicKernel leviTwistedKernel
  rw [← (Equiv.ofBijective _ (bj_bijective (E := E) (n := n))).tsum_eq]
  refine tsum_congr fun p => congrArg f ?_
  show (UnitaryTraceFormula.thH E n x)⁻¹ * (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2) * x = _
  rw [hermitianInvolution_eq_conj]
  group
section glob
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n)
theorem testFunction_prod_apply (a : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ → ℂ) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) :
    TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) φ x = (∏ i, a i (x.1.2 i)) * φ x.2 := by
  show (∏ i, a i (eI (UnitaryTraceFormula.A0 E n) 1 x.1 i)) * φ (UnitaryTraceFormula.e0 E (n + 1) ((UnitaryTraceFormula.e0 E (n + 1)).symm x.2)) = _
  simp only [eI_A0_one_eq_snd, ContinuousMulEquiv.apply_symm_apply]
end glob
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (Γ : Subgroup H) (θ : H ≃ₜ* H) (f : H → ℂ)
def TwistedKernelDiagonal (x : H) : ℂ := SimpleTraceFormula.AutomorphicKernel Γ f (θ x) x
variable {Γ θ f}
theorem continuous_Kd [LocallyCompactSpace H] (hd : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (TwistedKernelDiagonal Γ θ f) := continuous_iff_continuousAt.2 fun x₀ => by
  obtain ⟨C, hC, hx⟩ := exists_compact_mem_nhds x₀
  have hS : IsCompact (((θ '' C) * tsupport f) * C⁻¹) := ((hC.image θ.continuous).mul hc).mul hC.inv
  have hfin := hd _ hS
  have hF : (Subtype.val ⁻¹' (((θ '' C) * tsupport f) * C⁻¹ ∩ Γ) : Set Γ).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  have z : ∀ x ∈ C, ∀ δ : Γ, δ ∉ hF.toFinset → f ((θ x)⁻¹ * δ * x) = 0 := fun x hx δ hδ => by
    by_contra h
    refine hδ (hF.mem_toFinset.2 ⟨?_, δ.2⟩)
    refine Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨θ x, ⟨x, hx, rfl⟩, _, subset_tsupport _ h, rfl⟩, x⁻¹, Set.inv_mem_inv.2 (by simpa using hx), ?_⟩
    group
  refine ContinuousAt.congr (f := fun x => ∑ δ ∈ hF.toFinset, f ((θ x)⁻¹ * δ * x)) ?_ ?_
  · refine Continuous.continuousAt (continuous_finsetSum _ fun δ _ => hf.comp ?_)
    have := θ.continuous
    fun_prop
  · filter_upwards [hx] with x hx
    exact (tsum_eq_sum (z x hx)).symm
theorem Kd_mul_left_of_mem (hθ : ∀ γ, θ γ ∈ Γ ↔ γ ∈ Γ) {γ : H} (hγ : γ ∈ Γ) (x : H) : TwistedKernelDiagonal Γ θ f (γ * x) = TwistedKernelDiagonal Γ θ f x := by
  unfold TwistedKernelDiagonal SimpleTraceFormula.AutomorphicKernel
  have hg : (θ γ)⁻¹ ∈ Γ := Γ.inv_mem ((hθ γ).2 hγ)
  let e : Γ ≃ Γ :=
    { toFun := fun δ => ⟨(θ γ)⁻¹ * δ * γ, Γ.mul_mem (Γ.mul_mem hg δ.2) hγ⟩
      invFun := fun δ => ⟨θ γ * δ * γ⁻¹, Γ.mul_mem (Γ.mul_mem ((hθ γ).2 hγ) δ.2) (Γ.inv_mem hγ)⟩
      left_inv := fun δ => Subtype.ext (by simp [mul_assoc])
      right_inv := fun δ => Subtype.ext (by simp [mul_assoc]) }
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun δ => congrArg f ?_
  show (θ (γ * x))⁻¹ * (θ γ * δ * γ⁻¹) * (γ * x) = (θ x)⁻¹ * δ * x
  rw [map_mul]
  group
theorem bd_of_cpt {Ω : Set H} (hΩ : IsCompact Ω) {K : H → ℂ} (hK : Continuous K) (hi : ∀ γ ∈ Γ, ∀ x, K (γ * x) = K x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (∃ γ ∈ Γ, γ * x ∈ Ω) → ‖K x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hΩ.image hK.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  rintro x ⟨γ, hγ, hx⟩
  rw [← hi γ hγ x]
  exact (hC ⟨_, hx, rfl⟩).trans (le_max_left _ _)
end abs
section wt
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
theorem fd_meas {μ : Measure H} [μ.IsMulLeftInvariant] {D : Set H} (hD : IsFundamentalDomain Γ D μ) :
    ∃ t, MeasurableSet t ∧ t =ᵐ[μ] D ∧ IsFundamentalDomain Γ t μ := by
  obtain ⟨t, hst, htm, hte⟩ := hD.nullMeasurableSet.exists_measurable_superset_ae_eq
  refine ⟨t, htm, hte, IsFundamentalDomain.mk'' htm.nullMeasurableSet
    (hD.ae_covers.mono fun x ⟨g, hg⟩ => ⟨g, hst hg⟩) ?_ fun g => (measurePreserving_smul g μ).quasiMeasurePreserving⟩
  intro g hg
  have h1 : g • t =ᵐ[μ] g • D := by
    have := (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.preimage_ae_eq hte
    simpa [Set.preimage_smul] using this
  have h2 := hD.aedisjoint hg
  simp only [Function.onFun, one_smul] at h2
  exact h2.congr h1 hte
theorem wt_eq {μ : Measure H} [μ.IsHaarMeasure] {D : Set H} (hD : IsFundamentalDomain Γ D μ) (hv : μ D < ⊤)
    {α : H → ℝ} (hαm : Measurable α) (h0 : ∀ m, 0 ≤ α m) (hs : ∀ m, HasSum (fun γ : Γ => α (γ.1 * m)) 1)
    {Φ : H → ℂ} (hΦ : AEStronglyMeasurable Φ μ) {C : ℝ} (hb : ∀ x, ‖Φ x‖ ≤ C) (hi : ∀ γ ∈ Γ, ∀ m, Φ (γ * m) = Φ m) :
    Integrable (fun x => (α x : ℂ) * Φ x) μ ∧ ∫ x in D, Φ x ∂μ = ∫ x, (α x : ℂ) * Φ x ∂μ := by
  obtain ⟨t, htm, hte, htf⟩ := fd_meas hD
  have hvt : μ t ≠ ⊤ := by rw [measure_congr hte]; exact hv.ne
  have hI : IntegrableOn Φ t μ :=
    Measure.integrableOn_of_bounded hvt hΦ (Eventually.of_forall hb)
  have e : (fun x => ((t.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * Φ x) = t.indicator Φ := by
    funext x
    by_cases h : x ∈ t <;> simp [h]
  have hc := weightedIntegralIndependence_holds H Γ μ inferInstance inferInstance (t.indicator fun _ => (1 : ℝ)) α Φ
    (measurable_const.indicator htm) hαm (fun m => Set.indicator_nonneg (fun _ _ => zero_le_one) _) h0
    (fdw H Γ μ inferInstance t htf htm) (Eventually.of_forall hs) hi (by rw [e]; exact hI.integrable_indicator htm)
  refine ⟨hc.1, ?_⟩
  rw [← hc.2, e, integral_indicator htm, setIntegral_congr_set hte]
end wt
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section gen
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
theorem blockDiagonal_empty_level {R : Type} [Zero R] (x : Matrix (Fin N) (Fin N) R) : isBlockDiagonalFor ∅ x := fun a b h => (h (by simp [bk])).elim
theorem mem_MA_empty (x : AdelicGeneralLinear E N) : x ∈ AdelicLevi₂ E (N := N) ∅ :=
  FundamentalDomainFolding.mem_adelicLevi.2 ⟨fun w => blockDiagonal_empty_level _, fun w => blockDiagonal_empty_level _, blockDiagonal_empty_level _⟩
def eM : AdelicGeneralLinear E N ≃ₜ* AdelicLeviType E N ∅ where
  toFun x := ⟨x, mem_MA_empty x⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val
end gen
section gam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem leviLattice_eq : RationalLeviTwoPowerGroup E (N := n + 1) ∅ = SimpleTraceFormula.Gam E (n + 1) (Real.log 2) := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨γ, -, rfl⟩
      exact rat_mem _ _
    · rintro _ ⟨k, rfl⟩
      exact twoPowScalar_mem_lattice k
  · refine sup_le ?_ ?_
    · rintro _ ⟨γ, rfl⟩
      exact Subgroup.subset_closure (Or.inl ⟨γ, mem_rationalLevi_empty γ, rfl⟩)
    · refine (Subgroup.zpowers_le).2 ?_
      rw [← twoPowScalar_one]
      exact Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)
theorem wt_sum {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ} [MeasurableSpace (AdelicGeneralLinear E (n + 1))]
    (h : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀) (x : AdelicGeneralLinear E (n + 1)) :
    HasSum (fun γ : ↥(SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) => α₀ (eM (γ.1 * x))) 1 := by
  let e : ↥(SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) ≃ ↥((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) :=
    { toFun := fun γ => ⟨eM γ.1, Subgroup.mem_subgroupOf.2 ((leviLattice_eq (E := E) (n := n)).ge γ.2)⟩
      invFun := fun γ => ⟨γ.1.1, (leviLattice_eq (E := E) (n := n)).le (Subgroup.mem_subgroupOf.1 γ.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := h.2.2 (eM x)
  rw [← e.hasSum_iff] at this
  exact this
end gam
section glob
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n)
theorem JT_eq_integral_mul_Kd (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) (f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) :
    JT d F f = ∫ x in d.D, (F x : ℂ) * TwistedKernelDiagonal (Gam E (n + 1) (Real.log 2)) (thH E n) f x ∂d.μ := rfl
def μ0 : Measure (AdelicLeviType E (n + 1) ∅) := d.μ.map eM
theorem μ0_haar : (μ0 d).IsHaarMeasure := by
  have := d.hS.lgA
  have := d.haar
  exact (eM (E := E) (N := n + 1)).isHaarMeasure_map _
theorem JT_eq_of_fdW {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ} (hα : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀)
    {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ} {f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} (hFm : Measurable F) {c : ℝ} (hFb : ∀ x, |F x| ≤ c)
    (hFi : ∀ γ ∈ Gam E (n + 1) (Real.log 2), ∀ x, F (γ * x) = F x) {Ω : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1)))} (hΩ : IsCompact Ω)
    (hFs : ∀ x, F x ≠ 0 → ∃ γ ∈ Gam E (n + 1) (Real.log 2), γ * x ∈ Ω) (hf : Continuous f) (hc : HasCompactSupport f) :
    JT d F f = LevelIntegral ∅ (μ0 d) α₀ F (fun y => f (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.rr0 E n * y)) id := by
  have := d.hS.lgA
  have := d.haar
  have := d.cnt
  have hdisc := d.hS.disc (Nat.succ_pos n) (Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  have hvol : d.μ d.D < ⊤ := (d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD _)
  have hK := continuous_Kd (θ := thH E n) hdisc hf hc
  have hinv : ∀ γ ∈ Gam E (n + 1) (Real.log 2), ∀ x, TwistedKernelDiagonal (Gam E (n + 1) (Real.log 2)) (thH E n) f (γ * x) = TwistedKernelDiagonal _ (thH E n) f x :=
    fun γ hγ x => Kd_mul_left_of_mem (adelicInvolution_mem_lattice_iff _) hγ x
  obtain ⟨C, hC0, hC⟩ := bd_of_cpt hΩ hK hinv
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hFb 1)
  let Φ : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ := fun x => (F x : ℂ) * TwistedKernelDiagonal (Gam E (n + 1) (Real.log 2)) (thH E n) f x
  have hΦb : ∀ x, ‖Φ x‖ ≤ c * C := fun x => by
    by_cases h0 : F x = 0
    · simp [Φ, h0]; positivity
    · simp only [Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hFb x) (hC x (hFs x h0)) (norm_nonneg _) hc0
  have hΦm : AEStronglyMeasurable Φ d.μ :=
    (Complex.measurable_ofReal.comp hFm).aestronglyMeasurable.mul hK.aestronglyMeasurable
  have hw := wt_eq (μ := d.μ) (d.hD _) hvol (α := fun x => α₀ (eM x)) (hα.1.comp (eM (E := E) (N := n + 1)).continuous.measurable)
    (fun m => hα.2.1 _) (fun x => wt_sum hα x) hΦm hΦb (fun γ hγ m => by
      simp only [Φ]; rw [hFi γ hγ, hinv γ hγ])
  rw [JT_eq_integral_mul_Kd, hw.2, LevelIntegral, μ0]
  refine Eq.trans ?_ ((eM (E := E) (N := n + 1)).toHomeomorph.measurableEmbedding.integral_map _).symm
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = ((α₀ (eM x) * F x : ℝ) : ℂ) * leviTwistedKernel ∅ _ x
  rw [← kernel_eq_leviKernel_empty]
  simp only [Φ, TwistedKernelDiagonal]
  push_cast
  ring
end glob
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
theorem exists_small_normal_open_subgroup (K J J' : Subgroup G) (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hJ : IsOpen (J : Set G)) (hJ' : IsOpen (J' : Set G)) :
    ∃ J₁ : Subgroup G, IsOpen (J₁ : Set G) ∧ IsCompact (J₁ : Set G) ∧ J₁ ≤ J ∧ J₁ ≤ J' ∧ J₁ ≤ K ∧
      ∀ κ ∈ K, ∀ j ∈ J₁, κ * j * κ⁻¹ ∈ J₁ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let H : Subgroup K := (J ⊓ J').subgroupOf K
  have hHo : IsOpen (H : Set K) := (hJ.inter hJ').preimage continuous_subtype_val
  have : Finite (K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hHc : IsClosed (H : Set K) := H.isClosed_of_isOpen hHo
  have hCc : IsClosed (H.normalCore : Set K) := H.normalCore_isClosed hHc
  have hCo : IsOpen (H.normalCore : Set K) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hCc
  refine ⟨H.normalCore.map K.subtype, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hK.isOpenMap_subtype_val _ hCo
  · exact hCc.isCompact.image continuous_subtype_val
  · rintro _ ⟨j, hj, rfl⟩
    exact (Subgroup.mem_subgroupOf.1 (H.normalCore_le hj)).1
  · rintro _ ⟨j, hj, rfl⟩
    exact (Subgroup.mem_subgroupOf.1 (H.normalCore_le hj)).2
  · rintro _ ⟨j, hj, rfl⟩
    exact j.2
  · rintro κ hκ _ ⟨j, hj, rfl⟩
    let κ' : K := ⟨κ, hκ⟩
    exact ⟨κ' * j * κ'⁻¹, H.normalCore_normal.conj_mem j hj κ', rfl⟩
variable (s : G → G)
def act {Y : Type} (κ : G) (φ : G → Y) (y : G) : Y := φ (s κ * y * κ)
variable {s}
theorem act_act {Y : Type} (hs : ∀ a b, s (a * b) = s b * s a) (a b : G) (φ : G → Y) : act s a (act s b φ) = act s (a * b) φ := by
  funext y
  simp only [act, hs, mul_assoc]
theorem act_one {Y : Type} (h1 : s 1 = 1) (φ : G → Y) : act s 1 φ = φ := by
  funext y
  simp [act, h1]
def orb {Y : Type} (s : G → G) (K : Subgroup G) (φ : G → Y) : Set (G → Y) := (fun κ : K => act s κ.1 φ) '' Set.univ
theorem orb_fin {Y : Type} (hs : ∀ a b, s (a * b) = s b * s a) {K J₁ : Subgroup G} (hKc : IsCompact (K : Set G)) (hJ : IsOpen (J₁ : Set G))
    {φ : G → Y} (hφ : ∀ j ∈ J₁, act s j φ = φ) : (orb s K φ).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let H : Subgroup K := J₁.subgroupOf K
  have hHo : IsOpen (H : Set K) := hJ.preimage continuous_subtype_val
  have : Finite (K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  refine (Set.finite_range (fun q : K ⧸ H => act s (Quotient.out q).1 φ)).subset ?_
  rintro _ ⟨κ, -, rfl⟩
  refine ⟨(κ : K ⧸ H), ?_⟩
  have h1 : (Quotient.out (κ : K ⧸ H))⁻¹ * κ ∈ H := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have e : κ.1 = (Quotient.out (κ : K ⧸ H)).1 * ((Quotient.out (κ : K ⧸ H))⁻¹ * κ).1 := by simp
  show act s (Quotient.out (κ : K ⧸ H)).1 φ = act s κ.1 φ
  rw [e, ← act_act hs, hφ _ (Subgroup.mem_subgroupOf.1 h1)]
theorem orb_act {Y : Type} (hs : ∀ a b, s (a * b) = s b * s a) (h1 : s 1 = 1) {K : Subgroup G} {φ : G → Y} {κ : G} (hκ : κ ∈ K) :
    Set.BijOn (act s κ) (orb s K φ) (orb s K φ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact ⟨⟨κ, hκ⟩ * a, trivial, (act_act hs _ _ _).symm⟩
  · intro a _ b _ e
    have := congrArg (act s κ⁻¹) e
    simpa [act_act hs, act_one h1] using this
  · rintro _ ⟨a, -, rfl⟩
    exact ⟨_, ⟨⟨κ, hκ⟩⁻¹ * a, trivial, rfl⟩, by simp only [act_act hs]; simp⟩
theorem self_orb {Y : Type} (h1 : s 1 = 1) (K : Subgroup G) (φ : G → Y) : φ ∈ orb s K φ := ⟨1, trivial, act_one h1 φ⟩
def avg (O : Finset (G → ℂ)) (y : G) : ℂ := (O.card : ℂ)⁻¹ * ∑ ψ ∈ O, ψ y
theorem avg_act {O : Finset (G → ℂ)} {κ : G} (h : Set.BijOn (act s κ) (O : Set (G → ℂ)) O) : act s κ (avg O) = avg O := by
  funext y
  simp only [avg, act]
  congr 1
  exact Finset.sum_nbij (act s κ) (fun _ h' => h.1 h') h.2.1 h.2.2 (fun _ _ => rfl)
end abs
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange.MatrixLatticeDatum
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section ultra
variable {F : Type} [NormedField F] [IsUltrametricDist F] {N : ℕ}
theorem maxEntry_mul_left_le (A B : Matrix (Fin N) (Fin N) F) (hA : ∀ i j, ‖A i j‖ ≤ 1) : mxE (A * B) ≤ mxE B := by
  refine MatrixEntryBounds₄.maxEntryNorm_le₃ (MatrixEntryBounds₄.zero_le_maxEntryNorm _) fun a b => ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (MatrixEntryBounds₄.zero_le_maxEntryNorm _) fun t _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * mxE B := mul_le_mul (hA _ _) (MinorNorms.norm_apply_le_maxEntryNorm B t b) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
theorem maxEntry_mul_right_le (A B : Matrix (Fin N) (Fin N) F) (hA : ∀ i j, ‖A i j‖ ≤ 1) : mxE (B * A) ≤ mxE B := by
  refine MatrixEntryBounds₄.maxEntryNorm_le₃ (MatrixEntryBounds₄.zero_le_maxEntryNorm _) fun a b => ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (MatrixEntryBounds₄.zero_le_maxEntryNorm _) fun t _ => ?_
  rw [norm_mul]
  calc _ ≤ mxE B * 1 := mul_le_mul (MinorNorms.norm_apply_le_maxEntryNorm B a t) (hA _ _) (norm_nonneg _) (MatrixEntryBounds₄.zero_le_maxEntryNorm _)
    _ = _ := mul_one _
end ultra
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
theorem maxEntry_integralGL_mul_mul {v : Pl E} {a b : GL (Fin N) (Fv E v)} (ha : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (hb : b ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N))
    (X : Matrix (Fin N) (Fin N) (Fv E v)) : mxE (a.val * X * b.val) = mxE X := by
  have h1 := SymplecticTransfer.mem_integralGLSubgroup.1 ha
  have h2 := SymplecticTransfer.mem_integralGLSubgroup.1 hb
  apply le_antisymm
  · exact (maxEntry_mul_right_le _ _ h2.1).trans (maxEntry_mul_left_le _ _ h1.1)
  · have e : X = (a⁻¹).val * (a.val * X * b.val) * (b⁻¹).val := by
      calc X = ((a⁻¹).val * a.val) * X * (b.val * (b⁻¹).val) := by rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [e]
    exact (maxEntry_mul_right_le _ _ h2.2).trans (maxEntry_mul_left_le _ _ h1.2)
abbrev FiniteMaximalCompactSubgroup (E : Type) [Field E] [NumberField E] (N : ℕ) := AutomorphicRepresentationsGL.Loc.Kf E (Fin N)
theorem KF_open : IsOpen (FiniteMaximalCompactSubgroup E N : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :=
  Subgroup.isOpen_of_mem_nhds _ (FiniteTestFunction₂.near_integralGLSubgroup.mono fun u hu => AutomorphicRepresentationsGL.Loc.mem_Kf.2 hu)
theorem lip_KF {a b : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (ha : a ∈ FiniteMaximalCompactSubgroup E N) (hb : b ∈ FiniteMaximalCompactSubgroup E N) (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    lip (((1, 1), a * y * b) : AdelicGeneralLinear E N) = lip (((1, 1), y) : AdelicGeneralLinear E N) := by
  unfold lip
  congr 1
  refine finsum_congr fun v => ?_
  have e : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (a * y * b))⁻¹ = (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) b)⁻¹ *
      (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) y)⁻¹ * (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) a)⁻¹ := by
    simp only [map_mul, _root_.mul_inv_rev, mul_assoc]
  have k1 := inv_mem (AutomorphicRepresentationsGL.Loc.mem_Kf.1 ha v)
  have k2 := inv_mem (AutomorphicRepresentationsGL.Loc.mem_Kf.1 hb v)
  simp only [e, Units.val_mul]
  rw [maxEntry_integralGL_mul_mul k2 k1]
theorem lip_KF_inv {a b : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (ha : a ∈ FiniteMaximalCompactSubgroup E N) (hb : b ∈ FiniteMaximalCompactSubgroup E N) (y : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    lip (((1, 1), a * y * b) : AdelicGeneralLinear E N)⁻¹ = lip (((1, 1), y) : AdelicGeneralLinear E N)⁻¹ := by
  have e : ∀ z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (((1, 1), z) : AdelicGeneralLinear E N)⁻¹ = ((1, 1), z⁻¹) := fun z =>
    Prod.ext (Prod.ext (by simp) (by simp)) rfl
  rw [e, e, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc]
  exact lip_KF (inv_mem hb) (inv_mem ha) _
section cm
variable [IsCMField E]
theorem norm_star (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v : Pl E) : ‖AutomorphicRepresentationsGL.ev v (star x)‖ = ‖AutomorphicRepresentationsGL.ev (AutomorphicRepresentationsGL.plE (sg E) v) x‖ := by
  rw [← congrFun (finiteAdeleConj_eq_star (E := E)) x]
  exact AutomorphicRepresentationsGL.norm_completionTransportEquiv v _
theorem star_KF {κ : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : κ ∈ FiniteMaximalCompactSubgroup E N) : star κ ∈ FiniteMaximalCompactSubgroup E N := by
  refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · have := (SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h (AutomorphicRepresentationsGL.plE (sg E) v))).1 b a
    refine le_trans (le_of_eq ?_) this
    exact norm_star _ v
  · have := (SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h (AutomorphicRepresentationsGL.plE (sg E) v))).2 b a
    refine le_trans (le_of_eq ?_) this
    exact norm_star ((κ⁻¹).val b a) v
theorem w0_KF : w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) N ∈ FiniteMaximalCompactSubgroup E N := by
  refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => ?_
  have e : GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) N) = w0 (Fv E v) N := w0_map _
  show GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) N) ∈ _
  rw [e]
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩ <;>
  · show ‖ReversalMatrix₆ (Fv E v) N a b‖ ≤ 1
    simp only [ReversalMatrix₆, Matrix.submatrix_apply, id, Matrix.one_apply]
    split_ifs <;> simp
end cm
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  {Γ : Subgroup H} {θ : H ≃ₜ* H} {f : H → ℂ}
theorem summable_twisted_conj (hd : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (hc : HasCompactSupport f) (x : H) :
    Summable fun δ : Γ => f ((θ x)⁻¹ * δ * x) := by
  have hS : IsCompact ((({θ x} : Set H) * tsupport f) * ({x} : Set H)⁻¹) :=
    ((isCompact_singleton).mul hc).mul isCompact_singleton.inv
  have hF : (Subtype.val ⁻¹' ((({θ x} : Set H) * tsupport f) * ({x} : Set H)⁻¹ ∩ Γ) : Set Γ).Finite :=
    (hd _ hS).preimage Subtype.val_injective.injOn
  refine summable_of_ne_finset_zero (s := hF.toFinset) fun δ hδ => ?_
  by_contra h
  refine hδ (hF.mem_toFinset.2 ⟨?_, δ.2⟩)
  refine Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨θ x, rfl, _, subset_tsupport _ h, rfl⟩, x⁻¹, Set.inv_mem_inv.2 (by simp), ?_⟩
  group
theorem Kd_twisted_conj_eq_mul_right (k x : H) : TwistedKernelDiagonal Γ θ (fun y => f ((θ k)⁻¹ * y * k)) x = TwistedKernelDiagonal Γ θ f (x * k) := by
  unfold TwistedKernelDiagonal SimpleTraceFormula.AutomorphicKernel
  refine tsum_congr fun δ => congrArg f ?_
  rw [map_mul]
  group
theorem Kd_mul_sum {ι : Type} (hd : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (O : Finset ι) (c : ℂ) (g : ι → H → ℂ)
    (hc : ∀ i ∈ O, HasCompactSupport (g i)) (x : H) :
    TwistedKernelDiagonal Γ θ (fun y => c * ∑ i ∈ O, g i y) x = c * ∑ i ∈ O, TwistedKernelDiagonal Γ θ (g i) x := by
  unfold TwistedKernelDiagonal SimpleTraceFormula.AutomorphicKernel
  rw [← Summable.tsum_finsetSum fun i hi => summable_twisted_conj hd (hc i hi) x, tsum_mul_left]
end abs
section wt
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
theorem fd_right {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H} (hD : IsFundamentalDomain Γ D μ) (hv : μ D < ⊤)
    {α : H → ℝ} (hαm : Measurable α) (h0 : ∀ m, 0 ≤ α m) (hs : ∀ m, HasSum (fun γ : Γ => α (γ.1 * m)) 1)
    {Φ : H → ℂ} (hΦ : Measurable Φ) {C : ℝ} (hb : ∀ x, ‖Φ x‖ ≤ C) (hi : ∀ γ ∈ Γ, ∀ m, Φ (γ * m) = Φ m) (k : H) :
    ∫ x in D, Φ (x * k) ∂μ = ∫ x in D, Φ x ∂μ := by
  have h1 := wt_eq hD hv hαm h0 hs (Φ := fun x => Φ (x * k)) (hΦ.comp (measurable_mul_const k)).aestronglyMeasurable (fun x => hb _)
    (fun γ hγ m => by rw [mul_assoc, hi γ hγ])
  have h2 := wt_eq hD hv (α := fun x => α (x * k⁻¹)) (hαm.comp (measurable_mul_const _)) (fun _ => h0 _)
    (fun m => by simpa only [mul_assoc] using hs (m * k⁻¹)) hΦ.aestronglyMeasurable hb hi
  rw [h1.2, h2.2, ← integral_mul_right_eq_self (μ := μ) (fun x => ((α (x * k⁻¹) : ℝ) : ℂ) * Φ x) k]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp
end wt
section glob
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n)
abbrev LogTwoLattice (E : Type) [Field E] [NumberField E] (n : ℕ) := Gam E (n + 1) (Real.log 2)
structure IsTruncationFunction (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) : Prop where
  meas : Measurable F
  bd : ∃ c, ∀ x, |F x| ≤ c
  inv : ∀ γ ∈ LogTwoLattice E n, ∀ x, F (γ * x) = F x
  cpt : ∃ Ω : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Ω ∧ ∀ x, F x ≠ 0 → ∃ γ ∈ LogTwoLattice E n, γ * x ∈ Ω
  maximalCompactInvariant₂ : ∀ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), ∀ x, F (x * ((1, 1), κ)) = F x
theorem disc (d : UnitaryTraceFormula.LatticeDatumChoices E n) : ∀ Q : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Q → (Q ∩ (LogTwoLattice E n : Set _)).Finite :=
  d.hS.disc (Nat.succ_pos n) (Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
theorem vol (d : UnitaryTraceFormula.LatticeDatumChoices E n) : d.μ d.D < ⊤ := (d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD _)
def WeightedTwistedKernel (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) (f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : ℂ :=
  (F x : ℂ) * TwistedKernelDiagonal (LogTwoLattice E n) (thH E n) f x
variable {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ} {f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ}
theorem truncatedKernel_lattice_mul (hF : IsTruncationFunction F) {γ} (hγ : γ ∈ LogTwoLattice E n) (x) : WeightedTwistedKernel F f (γ * x) = WeightedTwistedKernel F f x := by
  simp only [WeightedTwistedKernel]
  rw [hF.inv γ hγ, Kd_mul_left_of_mem (adelicInvolution_mem_lattice_iff _) hγ x]
theorem measurable_truncatedKernel (d : UnitaryTraceFormula.LatticeDatumChoices E n) (hF : IsTruncationFunction F) (hf : Continuous f) (hc : HasCompactSupport f) : Measurable (WeightedTwistedKernel F f) := by
  have := d.hS.lgA
  exact (Complex.measurable_ofReal.comp hF.meas).mul (continuous_Kd (θ := thH E n) (disc d) hf hc).measurable
theorem exists_norm_Ph_le (d : UnitaryTraceFormula.LatticeDatumChoices E n) (hF : IsTruncationFunction F) (hf : Continuous f) (hc : HasCompactSupport f) : ∃ C, ∀ x, ‖WeightedTwistedKernel F f x‖ ≤ C := by
  have := d.hS.lgA
  obtain ⟨c, hc'⟩ := hF.bd
  obtain ⟨Ω, hΩ, hs⟩ := hF.cpt
  have hK := continuous_Kd (θ := thH E n) (disc d) hf hc
  obtain ⟨C, hC0, hC⟩ := bd_of_cpt (Γ := LogTwoLattice E n) hΩ hK (fun γ hγ x => Kd_mul_left_of_mem (adelicInvolution_mem_lattice_iff _) hγ x)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc' 1)
  refine ⟨c * C, fun x => ?_⟩
  by_cases h0 : F x = 0
  · simp [WeightedTwistedKernel, h0]; positivity
  · simp only [WeightedTwistedKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hc' x) (hC x (hs x h0)) (norm_nonneg _) hc0
theorem integrableOn_truncatedKernel (d : UnitaryTraceFormula.LatticeDatumChoices E n) (hF : IsTruncationFunction F) (hf : Continuous f) (hc : HasCompactSupport f) : IntegrableOn (WeightedTwistedKernel F f) d.D d.μ := by
  have := d.hS.lgA
  obtain ⟨C, hC⟩ := exists_norm_Ph_le d hF hf hc
  exact Measure.integrableOn_of_bounded (vol d).ne (measurable_truncatedKernel d hF hf hc).aestronglyMeasurable (Eventually.of_forall hC)
theorem JT_twisted_action_invariant (d : UnitaryTraceFormula.LatticeDatumChoices E n) (hF : IsTruncationFunction F) (hf : Continuous f) (hc : HasCompactSupport f) {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ}
    (hα : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀) {κ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hκ : κ ∈ FiniteMaximalCompactSubgroup E (n + 1)) :
    JT d F (fun y => f ((thH E n ((1, 1), κ))⁻¹ * y * ((1, 1), κ))) = JT d F f := by
  have := d.hS.lgA
  have := d.haar
  have := d.cnt
  obtain ⟨C, hC⟩ := exists_norm_Ph_le d hF hf hc
  have h := fd_right (Γ := LogTwoLattice E n) (μ := d.μ) (d.hD _) (vol d) (α := fun x => α₀ (eM x))
    (hα.1.comp (eM (E := E) (N := n + 1)).continuous.measurable) (fun m => hα.2.1 _) (fun x => wt_sum hα x)
    (measurable_truncatedKernel d hF hf hc) hC (fun γ hγ m => truncatedKernel_lattice_mul hF hγ m) ((1, 1), κ)
  rw [JT_eq_integral_mul_Kd, JT_eq_integral_mul_Kd]
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [WeightedTwistedKernel]
  rw [hF.maximalCompactInvariant₂ κ hκ, Kd_twisted_conj_eq_mul_right]
theorem continuous_testFunction₂ (d : UnitaryTraceFormula.LatticeDatumChoices E n) (a : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ → ℂ) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) (ha : ∀ i, Continuous (a i)) (hψ : Continuous ψ) :
    Continuous (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) ψ) := by
  have e : TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) ψ = fun x => (∏ i, a i (x.1.2 i)) * ψ x.2 := funext (testFunction_prod_apply d a ψ)
  rw [e]
  refine (continuous_finsetProd _ fun i _ => (ha i).comp ?_).mul (hψ.comp continuous_snd)
  exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
set_option synthInstance.maxHeartbeats 400000 in
theorem hasCompactSupport_testFunction (d : UnitaryTraceFormula.LatticeDatumChoices E n) (a : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ → ℂ) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) (ha : ∀ i, HasCompactSupport (a i)) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) ψ) := by
  have : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨FundamentalDomainFolding.no_real⟩
  have := d.hS.lgA
  refine HasCompactSupport.of_support_subset_isCompact (K := (Set.univ ×ˢ Set.pi Set.univ fun i => tsupport (a i)) ×ˢ tsupport ψ)
    ((isCompact_univ.prod (isCompact_univ_pi fun i => ha i)).prod hψ) ?_
  intro x hx
  rw [Function.mem_support, testFunction_prod_apply] at hx
  refine ⟨⟨trivial, fun i _ => subset_tsupport _ ?_⟩, subset_tsupport _ (right_ne_zero_of_mul hx)⟩
  exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i (Finset.mem_univ _)
theorem testFunction_act (a : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ → ℂ) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) (κ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) (act star κ ψ) = fun y => TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) ψ ((thH E n ((1, 1), κ))⁻¹ * y * ((1, 1), κ)) := by
  funext y
  rw [testFunction_prod_apply, testFunction_prod_apply]
  have e1 : ∀ i, (((thH E n ((1, 1), κ))⁻¹ * y * ((1, 1), κ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))).1.2 i = y.1.2 i := fun i => by
    show ((thH E n ((1, 1), κ)).1.2 i)⁻¹ * y.1.2 i * 1 = _
    rw [hermitianInvolution_complexPlace]
    simp
  have e2 : (((thH E n ((1, 1), κ))⁻¹ * y * ((1, 1), κ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))).2 = star κ * y.2 * κ := by
    show ((thH E n ((1, 1), κ)).2)⁻¹ * y.2 * κ = _
    rw [adelicInvolution_snd]
    simp
  simp only [e1, e2, act]
theorem tf_avg_eq_inv_card_mul_sum (a : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ → ℂ) (O : Finset (SimpleTraceFormula.GF E (n + 1) → ℂ)) :
    TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) (avg O) = fun y => (O.card : ℂ)⁻¹ * ∑ ψ ∈ O, TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) ψ y := by
  funext y
  simp only [testFunction_prod_apply, avg, ← Finset.mul_sum]
  ring
theorem JT_avg_eq_inv_card_mul_sum (d : UnitaryTraceFormula.LatticeDatumChoices E n) (hF : IsTruncationFunction F) (a : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ → ℂ) (ha : ∀ i, Continuous (a i)) (hac : ∀ i, HasCompactSupport (a i))
    (O : Finset (SimpleTraceFormula.GF E (n + 1) → ℂ)) (hO : ∀ ψ ∈ O, Continuous ψ ∧ HasCompactSupport ψ) :
    JT d F (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) (avg O)) = (O.card : ℂ)⁻¹ * ∑ ψ ∈ O, JT d F (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) ψ) := by
  have := d.hS.lgA
  simp only [JT_eq_integral_mul_Kd]
  rw [tf_avg_eq_inv_card_mul_sum, ← integral_finsetSum, ← integral_const_mul]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    rw [Kd_mul_sum (disc d) O _ _ (fun ψ h => hasCompactSupport_testFunction d a ψ hac (hO ψ h).2)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · intro ψ h
    exact integrableOn_truncatedKernel d hF (continuous_testFunction₂ d a ψ ha (hO ψ h).1) (hasCompactSupport_testFunction d a ψ hac (hO ψ h).2)
end glob
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology Pointwise
open UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def starPreimageSubgroup (J : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) where
  carrier := {κ | star κ ∈ J}
  mul_mem' {a b} ha hb := by
    show star (a * b) ∈ J
    rw [star_mul]
    exact J.mul_mem hb ha
  one_mem' := by
    show star (1 : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) ∈ J
    rw [star_one]
    exact J.one_mem
  inv_mem' {a} ha := by
    show star a⁻¹ ∈ J
    rw [star_inv]
    exact J.inv_mem ha
theorem star_cont : Continuous (star : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  have h : Continuous fun κ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => (UnitaryTraceFormula.thH E n ((1, 1), κ)).2 :=
    continuous_snd.comp ((UnitaryTraceFormula.thH E n).continuous.comp (continuous_const.prodMk continuous_id))
  have e : (star : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = fun κ => ((UnitaryTraceFormula.thH E n ((1, 1), κ)).2)⁻¹ := by
    funext κ
    rw [UnitaryTraceFormula.adelicInvolution_snd]
    simp
  rw [e]
  exact h.inv
theorem exists_small_normal_subgroup_star_mem (J : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (hJ : IsOpen (J : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) :
    ∃ J₁ : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), IsOpen (J₁ : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) ∧ IsCompact (J₁ : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) ∧
      J₁ ≤ J ∧ (∀ j ∈ J₁, star j ∈ J) ∧ J₁ ≤ FiniteMaximalCompactSubgroup E (n + 1) ∧ ∀ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), ∀ j ∈ J₁, κ * j * κ⁻¹ ∈ J₁ := by
  obtain ⟨J₁, a, b, c, d, e, f⟩ := exists_small_normal_open_subgroup (FiniteMaximalCompactSubgroup E (n + 1)) J (starPreimageSubgroup J) KF_open AutomorphicRepresentationsGL.Loc.Kf_compact hJ (hJ.preimage star_cont)
  exact ⟨J₁, a, b, c, fun j hj => d hj, e, f⟩
section φ
variable {J J₁ : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {φ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ}
def oO (J₁o : IsOpen (J₁ : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (hφ : ∀ j ∈ J₁, act star j φ = φ) : Finset (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ) :=
  (orb_fin (s := star) (fun a b => star_mul a b) AutomorphicRepresentationsGL.Loc.Kf_compact J₁o hφ).toFinset
theorem act_J (h1 : J₁ ≤ J) (h2 : ∀ j ∈ J₁, star j ∈ J) (hφ : ∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) (j) (hj : j ∈ J₁) :
    act star j φ = φ := by
  funext y
  simp only [act]
  rw [(hφ _ (h1 hj) _).2, (hφ _ (h2 j hj) _).1]
variable {J₁o : IsOpen (J₁ : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))} {hφ : ∀ j ∈ J₁, act star j φ = φ}
theorem mem_orbit_iff_exists_act {ψ} : ψ ∈ oO J₁o hφ ↔ ∃ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), ψ = act star κ φ := by
  simp only [oO, Set.Finite.mem_toFinset, orb]
  constructor
  · rintro ⟨κ, -, rfl⟩
    exact ⟨κ.1, κ.2, rfl⟩
  · rintro ⟨κ, hκ, rfl⟩
    exact ⟨⟨κ, hκ⟩, trivial, rfl⟩
theorem oO_nonempty : (oO J₁o hφ).Nonempty := ⟨φ, mem_orbit_iff_exists_act.2 ⟨1, one_mem _, (act_one (star_one _) φ).symm⟩⟩
theorem avg_inv {κ} (hκ : κ ∈ FiniteMaximalCompactSubgroup E (n + 1)) : act star κ (avg (oO J₁o hφ)) = avg (oO J₁o hφ) := by
  refine avg_act ?_
  have := orb_act (s := star) (K := FiniteMaximalCompactSubgroup E (n + 1)) (φ := φ) (fun a b => star_mul a b) (star_one _) hκ
  simpa [oO] using this
theorem avg_congr {y y' : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : ∀ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), φ (star κ * y * κ) = φ (star κ * y' * κ)) :
    avg (oO J₁o hφ) y = avg (oO J₁o hφ) y' := by
  simp only [avg]
  congr 1
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  obtain ⟨κ, hκ, rfl⟩ := mem_orbit_iff_exists_act.1 hψ
  exact h κ hκ
theorem avg_right (hJ : J₁ ≤ J) (hφ' : ∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) (hn : ∀ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), ∀ j ∈ J₁, κ * j * κ⁻¹ ∈ J₁)
    {j} (hj : j ∈ J₁) (y) : avg (oO J₁o hφ) (y * j) = avg (oO J₁o hφ) y := by
  refine avg_congr fun κ hκ => ?_
  have h := (hφ' _ (hJ (hn _ (inv_mem hκ) j hj)) (star κ * y * κ)).2
  rw [← h]
  congr 1
  group
theorem avg_left (hJ : J₁ ≤ J) (hφ' : ∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) (hn : ∀ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), ∀ j ∈ J₁, κ * j * κ⁻¹ ∈ J₁)
    {j} (hj : j ∈ J₁) (y) : avg (oO J₁o hφ) (j * y) = avg (oO J₁o hφ) y := by
  refine avg_congr fun κ hκ => ?_
  have h := (hφ' _ (hJ (hn _ (star_KF hκ) j hj)) (star κ * y * κ)).1
  rw [← h]
  congr 1
  group
theorem avg_norm {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) (y) : ‖avg (oO J₁o hφ) y‖ ≤ B := by
  have hne := oO_nonempty (J₁o := J₁o) (hφ := hφ)
  have hc : (0 : ℝ) < (oO J₁o hφ).card := by exact_mod_cast hne.card_pos
  simp only [avg, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun ψ hψ => ?_).trans (by simp)
  obtain ⟨κ, hκ, rfl⟩ := mem_orbit_iff_exists_act.1 hψ
  exact hB _
theorem avg_ne {y} (h : avg (oO J₁o hφ) y ≠ 0) : ∃ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), φ (star κ * y * κ) ≠ 0 := by
  by_contra c
  push Not at c
  refine h ?_
  simp only [avg]
  rw [Finset.sum_eq_zero, mul_zero]
  intro ψ hψ
  obtain ⟨κ, hκ, rfl⟩ := mem_orbit_iff_exists_act.1 hψ
  exact c κ hκ
end φ
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology Pointwise
open UnitaryBaseChange.MatrixLatticeDatum
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem JG_eq_w0 {N : ℕ} : AntidiagonalPermGL N = w0 ℂ N := by
  refine Units.ext ?_
  ext a b
  show ((Fin.revPerm : Equiv.Perm (Fin N)).permMatrix ℂ) a b = ReversalMatrix₆ ℂ N a b
  simp [ReversalMatrix₆, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm]
theorem cT_empty_apply {N : ℕ} (f : GC N → ℂ) (m : GC N) : cT ∅ f m = f m := by
  have hE : IsEmpty (Pn N ∅) := ⟨fun p => absurd p.2 (by simp [bk])⟩
  unfold cT
  have e : ∀ u : Pn N ∅ → ℂ, fM f ((m : Matrix (Fin N) (Fin N) ℂ) * nU ∅ u) = f m := fun u => by
    have h1 : nU (N := N) ∅ u = 1 := by
      ext a b
      simp [nU, bk]
    rw [h1, Matrix.mul_one, fM, dif_pos (by simpa using (Matrix.isUnit_iff_isUnit_det _).1 m.isUnit |>.ne_zero)]
    congr 1
    exact Units.ext rfl
  simp only [e]
  rw [volume_pi, Measure.pi_of_empty]
  simp
def tT (a : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ) (b : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ) : ProductTestFunction₄ E (n + 1) :=
  ⟨fun w y => a w (AntidiagonalPermGL (n + 1) * y), fun y => b (w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * y)⟩
section lev
variable {J J₁ : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {φ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ}
  {J₁o : IsOpen (J₁ : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))} {hφ : ∀ j ∈ J₁, act star j φ = φ}
theorem levelData_empty_average (hJ : J₁ ≤ J) (hφ' : ∀ j ∈ J, ∀ y, φ (j * y) = φ y ∧ φ (y * j) = φ y) (hn : ∀ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), ∀ j ∈ J₁, κ * j * κ⁻¹ ∈ J₁)
    (hcs : HasCompactSupport φ) {R B : ℝ} {r : ℕ} (hB : ∀ y, ‖φ y‖ ≤ B)
    (hl : ∀ y, φ y ≠ 0 → lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≤ R ∧ lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ ≤ R)
    (a : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ) (S : Set (AutomorphicRepresentationsGL.CP E)) (Ik : Finset ℕ)
    (hS : ∀ w ∈ S, IsSmoothAlongLevi ∅ (fun y => a w (AntidiagonalPermGL (n + 1) * y)) ∧ HasBoundedLeviDerivs ∅ r (fun y => a w (AntidiagonalPermGL (n + 1) * y)) B ∧
      (∀ y, a w (AntidiagonalPermGL (n + 1) * y) ≠ 0 → memExpEntryBall R y) ∧
      ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ y, a w (AntidiagonalPermGL (n + 1) * ((TwistedTraceFormula.thJ g)⁻¹ * y * g)) = a w (AntidiagonalPermGL (n + 1) * y)) :
    LeviLevelData ∅ Ik J₁ R r B S (tT a (avg (oO J₁o hφ))) := by
  have hw : w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) ∈ FiniteMaximalCompactSubgroup E (n + 1) := w0_KF
  have hws : ∀ j ∈ J₁, w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * j * w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) ∈ J₁ := fun j hj => by
    have := hn _ hw j hj
    rwa [w0_inv] at this
  have hww : ∀ y : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * (w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * y) = y := fun y => by
    rw [← mul_assoc, w0_mul_self, one_mul]
  refine ⟨fun w h => (hS w h).1, fun w h => (hS w h).2.1, fun w h y _ e => (hS w h).2.2.1 y e,
    fun w h g hg _ y _ => (hS w h).2.2.2 g hg y, fun j hj _ y _ => ⟨?_, ?_⟩,
    ⟨(FiniteMaximalCompactSubgroup E (n + 1) : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) * tsupport φ * (FiniteMaximalCompactSubgroup E (n + 1) : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), ?_, fun y _ e => ?_⟩,
    fun y _ => avg_norm hB _, fun y _ e => ?_, fun k hk y _ => ?_⟩
  · show avg _ (w0 _ _ * (j * y)) = avg _ (w0 _ _ * y)
    have := avg_left (J₁o := J₁o) (hφ := hφ) hJ hφ' hn (hws j hj) (w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * y)
    rw [← this]
    congr 1
    rw [mul_assoc, mul_assoc, hww]
  · show avg _ (w0 _ _ * (y * j)) = avg _ (w0 _ _ * y)
    rw [← mul_assoc]
    exact avg_right hJ hφ' hn hj _
  · exact (AutomorphicRepresentationsGL.Loc.Kf_compact.mul hcs).mul AutomorphicRepresentationsGL.Loc.Kf_compact
  · obtain ⟨κ, hκ, h⟩ := avg_ne e
    refine Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨(star κ * w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1))⁻¹, inv_mem (mul_mem (star_KF hκ) hw), _, subset_tsupport _ h, rfl⟩, κ⁻¹, inv_mem hκ, ?_⟩
    group
  · obtain ⟨κ, hκ, h⟩ := avg_ne e
    have hl' := hl _ h
    have e1 : star κ * (w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * y) * κ = (star κ * w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1)) * y * κ := by group
    rw [e1] at hl'
    have ha := mul_mem (star_KF hκ) hw
    exact ⟨(lip_KF ha hκ y).symm.le.trans hl'.1, (lip_KF_inv ha hκ y).symm.le.trans hl'.2⟩
  · show avg _ (w0 _ _ * ((thJ k).2⁻¹ * y * k.2)) = avg _ (w0 _ _ * y)
    have hk2 : k.2 ∈ FiniteMaximalCompactSubgroup E (n + 1) := (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hk.1).2.2
    have := congrFun (avg_inv (J₁o := J₁o) (hφ := hφ) hk2) (w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * y)
    rw [← this]
    simp only [act]
    congr 1
    show _ * ((rvG (n + 1) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star k.2)⁻¹)⁻¹ * y * k.2) = _
    rw [reverseIndices_eq_conj_antidiagonal]
    simp only [_root_.mul_inv_rev, inv_inv, w0_inv, mul_assoc, hww]
end lev
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem reg_cpt (h2 : DegreeSupermodularNorthcott) (L : ℝ) : ∃ Ω : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Ω ∧
    ∀ x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), (∀ i, halfPolygonVector h2 x i ≤ L) → ∃ γ ∈ LogTwoLattice E n, γ * x ∈ Ω := by
  have hN : 1 ≤ n + 1 := by omega
  have dp : 0 < AntidiagonalForm.dK E := FundamentalDomainFolding.scalarDegreeShift_pos
  have fr : finrank E (Fin (n + 1) → E) = n + 1 := Module.finrank_fin_fun E
  set D : ℝ := ((n + 1 : ℕ) : ℝ) * AntidiagonalForm.dK E with hD
  have Dp : 0 < D := by positivity
  obtain ⟨Ω, hΩ, hc⟩ := cpt deg1 E (n + 1) h2 (|L| + D) hN
  refine ⟨Ω, hΩ, fun x hx => ?_⟩
  set z : ℤ := -⌊deg x ⊤ / D⌋ with hz
  have d : deg (sc2 E z * x) ⊤ = D * Int.fract (deg x ⊤ / D) := by
    rw [AntidiagonalForm.deg_sc, finrank_top, fr, Int.fract, hz, mul_sub, mul_div_cancel₀ _ Dp.ne', hD]
    push_cast
    ring
  have f0 := Int.fract_nonneg (deg x ⊤ / D)
  have f1 := Int.fract_lt_one (deg x ⊤ / D)
  have hb : ∀ k, 1 ≤ k → k < n + 1 → pol h2 x k ≤ L := fun k h1 h2' => by
    rcases le_total (2 * k) (n + 1) with c | c
    · have := hx ⟨k - 1, by omega⟩
      have e : k - 1 + 1 = k := by omega
      simp only [halfPolygonVector, e] at this
      have b := FiniteTestFunction₂.pol_nonneg h2 hN x (k := n + 1 - k) (by omega)
      linarith
    · have := hx ⟨n + 1 - k - 1, by omega⟩
      have e : n + 1 - k - 1 + 1 = n + 1 - k := by omega
      have e' : n + 1 - (n + 1 - k) = k := by omega
      simp only [halfPolygonVector, e, e'] at this
      have b := FiniteTestFunction₂.pol_nonneg h2 hN x (k := n + 1 - k) (by omega)
      linarith
  obtain ⟨γ, hγ⟩ := hc (sc2 E z * x) (fun k h1 h2' => by
      rw [FiniteTestFunction₂.pol_sc h2 hN z x h2'.le]
      have := hb k h1 h2'
      linarith [le_abs_self L, Dp]) (by rw [d]; positivity) (by rw [d]; nlinarith [abs_nonneg L])
  refine ⟨AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * sc2 E z, mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩) (FiniteTestFunction₂.sc_mem z), ?_⟩
  rwa [mul_assoc]
theorem polygonVector_lattice_mul (h2 : DegreeSupermodularNorthcott) {γ} (hγ : γ ∈ LogTwoLattice E n) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : halfPolygonVector h2 (γ * x) = halfPolygonVector h2 x := by
  have s := FiniteTestFunction₂.gam_le (E := E) h2 (by omega : 1 ≤ n + 1) hγ
  funext i
  have := i.2
  simp only [halfPolygonVector]
  rw [s x _ (by omega), s x _ (by omega)]
theorem polygonVector_mul_finiteCompact (h2 : DegreeSupermodularNorthcott) {κ} (hκ : κ ∈ FiniteMaximalCompactSubgroup E (n + 1)) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : halfPolygonVector h2 (x * ((1, 1), κ)) = halfPolygonVector h2 x := by
  have hk : (((1, 1), κ) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E (n + 1) :=
    AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun w => one_mem _, fun w => one_mem _, hκ⟩
  have h : ∀ W, deg (x * ((1, 1), κ)) W = deg x W := fun W => (deg1 E (n + 1) x).2.2.1 _ hk W
  have e : adelicDegreeFunction h2 (x * ((1, 1), κ)) = adelicDegreeFunction h2 x := FundamentalDomainFolding.degreeFunction_ext_apply h
  funext i
  simp only [halfPolygonVector, pol, e, h]
theorem continuous_GP {ρ : Fin ((n + 1) / 2) → ℝ → ℝ} (hρ : ∀ j, Continuous (ρ j)) (T : ℝ) : Continuous (ProfileProduct (n + 1) ρ T) := by
  refine continuous_finsetProd _ fun j _ => (hρ j).comp ?_
  fun_prop
theorem le_mul_of_GP_ne_zero {ρ : Fin ((n + 1) / 2) → ℝ → ℝ} (hs : ∀ j s, 1 / 2 < s → ρ j s = 0) {T : ℝ} (hT : 0 < T) {v : Fin ((n + 1) / 2) → ℝ}
    (h : ProfileProduct (n + 1) ρ T v ≠ 0) (j) : v j ≤ T * (((n + 1 : ℕ) : ℝ) ^ 2 + 1) := by
  have h1 := LevelDataPolygons.factor_ne_zero_of_GP_ne_zero h j
  have h2 : v j / T - LevelDataPolygons.cj (n + 1) j ≤ 1 / 2 := not_lt.1 fun e => h1 (hs j _ e)
  have h3 := LevelDataPolygons.cj_add_half_le (N := n + 1) j
  have h4 : v j / T ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + 1 := by linarith
  calc v j = T * (v j / T) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hT.le
theorem isTruncationFunction_profileProduct (h2 : DegreeSupermodularNorthcott) {ρ : Fin ((n + 1) / 2) → ℝ → ℝ} (hρ : ∀ j, Continuous (ρ j)) {c : ℝ} (hc : ∀ j s, |ρ j s| ≤ c)
    (hs : ∀ j s, 1 / 2 < s → ρ j s = 0) {T : ℝ} (hT : 0 < T) : IsTruncationFunction (fun x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) => ProfileProduct (n + 1) ρ T (halfPolygonVector h2 x)) where
  meas := (continuous_GP hρ T).measurable.comp (FundamentalDomainFolding.measurable_polygonVector deg1 h2)
  bd := ⟨_, fun x => LevelDataPolygons.abs_GP_le_pow hc T _⟩
  inv γ hγ x := by simp only [polygonVector_lattice_mul h2 hγ]
  cpt := by
    obtain ⟨Ω, hΩ, h⟩ := reg_cpt (E := E) (n := n) h2 (T * (((n + 1 : ℕ) : ℝ) ^ 2 + 1))
    exact ⟨Ω, hΩ, fun x hx => h x fun i => le_mul_of_GP_ne_zero hs hT hx i⟩
  maximalCompactInvariant₂ κ hκ x := by simp only [polygonVector_mul_finiteCompact h2 hκ]
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section prof
variable {χ : ℝ → ℝ} {N : ℕ}
def rI (χ : ℝ → ℝ) (N : ℕ) (i : Fin (N / 2)) : Fin (N / 2) → ℝ → ℝ :=
  Function.update (fun _ => χ) i (fun s => (s + LevelDataPolygons.cj N i) * deriv χ s)
theorem d_zero (hχ : IsCutoffProfile χ) {s : ℝ} (h : s < 0 ∨ 1 / 2 < s) : deriv χ s = 0 := by
  rcases h with h | h
  · have : χ =ᶠ[𝓝 s] fun _ => 1 := (gt_mem_nhds h).mono fun t ht => hχ.one t (le_of_lt ht)
    rw [this.deriv_eq]; simp
  · have : χ =ᶠ[𝓝 s] fun _ => 0 := (lt_mem_nhds h).mono fun t ht => hχ.zero t (le_of_lt ht)
    rw [this.deriv_eq]; simp
theorem contDiff_deriv_cutoffProfile (hχ : IsCutoffProfile χ) : ContDiff ℝ ∞ (deriv χ) := by
  have := hχ.sm
  exact ((contDiff_infty_iff_deriv).1 this).2
theorem d_cs (hχ : IsCutoffProfile χ) : HasCompactSupport (deriv χ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)) fun s hs => ?_
  by_contra c
  refine hs (d_zero hχ ?_)
  by_contra c'
  push Not at c'
  exact c ⟨c'.1, c'.2⟩
theorem bd_cs {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (r : ℕ) : ∃ C : ℝ, ∀ m ≤ r, ∀ s, |iteratedDeriv m g s| ≤ C := by
  have h : ∀ m, ∃ C : ℝ, ∀ s, |iteratedDeriv m g s| ≤ C := fun m => by
    have h1 : HasCompactSupport (iteratedDeriv m g) := by
      induction m with
      | zero => simpa using hc
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have h2 : Continuous (iteratedDeriv m g) := hg.continuous_iteratedDeriv m (by exact_mod_cast le_top)
    exact h2.bounded_above_of_compact_support h1
  choose C hC using h
  refine ⟨∑ m ∈ Finset.range (r + 1), |C m|, fun m hm s => ?_⟩
  have := Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  exact (hC m s).trans ((le_abs_self _).trans this)
theorem contDiff_rI (hχ : IsCutoffProfile χ) (i j) : ContDiff ℝ ∞ (rI χ N i j) := by
  by_cases e : j = i
  · subst e
    simp only [rI, Function.update_self]
    exact (contDiff_id.add contDiff_const).mul (contDiff_deriv_cutoffProfile hχ)
  · simp only [rI, Function.update_of_ne e]
    exact hχ.sm
theorem exists_admP_rI (hχ : IsCutoffProfile χ) (r : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ i, IsAdmissibleProfile N {i} r c (rI χ N i) := by
  obtain ⟨C₀, h₀⟩ := bd_cs (contDiff_deriv_cutoffProfile hχ) (d_cs hχ) r
  have h1 : ∀ i : Fin (N / 2), ∃ C : ℝ, ∀ m ≤ r, ∀ s, |iteratedDeriv m (fun s => (s + LevelDataPolygons.cj N i) * deriv χ s) s| ≤ C := fun i =>
    bd_cs ((contDiff_id.add contDiff_const).mul (contDiff_deriv_cutoffProfile hχ)) ((d_cs hχ).mul_left) r
  choose C₁ h₁ using h1
  refine ⟨1 + |C₀| + ∑ i, |C₁ i|, ?_, fun i => ⟨contDiff_rI hχ i, fun j s hs => ?_, fun j hj s hs => ?_, fun j hj s hs => ?_, fun j m hm s => ?_⟩⟩
  · have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => abs_nonneg (C₁ i)
    positivity
  · by_cases e : j = i
    · subst e
      simp only [rI, Function.update_self]
      rw [d_zero hχ (Or.inr hs), mul_zero]
    · simp only [rI, Function.update_of_ne e]
      exact hχ.zero _ hs.le
  · have e : j ≠ i := by simpa using hj
    simp only [rI, Function.update_of_ne e]
    rw [hχ.one s hs, hχ.one 0 le_rfl]
  · have e : j = i := by simpa using hj
    subst e
    simp only [rI, Function.update_self]
    rw [d_zero hχ (Or.inl hs), mul_zero]
  · have hS0 : 0 ≤ ∑ i, |C₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases e : j = i
    · subst e
      simp only [rI, Function.update_self]
      have := Finset.single_le_sum (f := fun i => |C₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have a := (h₁ j m hm s).trans (le_abs_self _)
      linarith [abs_nonneg C₀]
    · simp only [rI, Function.update_of_ne e]
      cases m with
      | zero =>
        have h01 := FiniteTestFunction₂.cutoffProfile_nonneg_le_one hχ s
        rw [iteratedDeriv_zero, abs_of_nonneg h01.1]
        linarith [abs_nonneg C₀]
      | succ m =>
        rw [iteratedDeriv_succ']
        have := (h₀ m (by omega) s).trans (le_abs_self _)
        linarith
theorem hasDerivAt_GP (hχ : IsCutoffProfile χ) (v : Fin (N / 2) → ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s => ProfileProduct N (fun _ => χ) s v) (-T⁻¹ * ∑ i, ProfileProduct N (rI χ N i) T v) T := by
  have hd : Differentiable ℝ χ := hχ.sm.differentiable (by simp)
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin (N / 2))), HasDerivAt (fun s => χ (v j / s - LevelDataPolygons.cj N j))
      (deriv χ (v j / T - LevelDataPolygons.cj N j) * (-(v j) / T ^ 2)) T := fun j _ => by
    have h2 : HasDerivAt (fun s : ℝ => v j / s - LevelDataPolygons.cj N j) (-(v j) / T ^ 2) T := by
      have := ((hasDerivAt_inv hT.ne').const_mul (v j)).sub_const (LevelDataPolygons.cj N j)
      have e : (fun s : ℝ => v j / s - LevelDataPolygons.cj N j) = fun s => v j * s⁻¹ - LevelDataPolygons.cj N j := by
        funext s; rw [div_eq_mul_inv]
      rw [e]
      exact this.congr_deriv (by rw [neg_div, mul_neg, div_eq_mul_inv])
    exact (hd _).hasDerivAt.comp T h2
  have h3 := HasDerivAt.fun_finsetProd h1
  refine h3.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LevelDataPolygons.GP_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have e : ∏ j ∈ Finset.univ.erase i, rI χ N i j (v j / T - LevelDataPolygons.cj N j) = ∏ j ∈ Finset.univ.erase i, χ (v j / T - LevelDataPolygons.cj N j) :=
    Finset.prod_congr rfl fun j hj => by simp only [rI, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e]
  simp only [rI, Function.update_self, sub_add_cancel, smul_eq_mul]
  field_simp
end prof
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
theorem mvt {g g' : ℝ → ℂ} {T T' C : ℝ} (hTT : T ≤ T') (hg : ∀ s, T ≤ s → HasDerivAt g (g' s) s)
    (hb : ∀ s, T ≤ s → ‖g' s‖ ≤ C * Real.exp (-s)) (hC : 0 ≤ C) : ‖g T - g T'‖ ≤ C * Real.exp (-T) := by
  have hB : ∀ s, HasDerivAt (fun s => C * (Real.exp (-T) - Real.exp (-s))) (C * Real.exp (-s)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s := (hasDerivAt_neg s).exp
    have := (h1.const_sub (Real.exp (-T))).const_mul C
    exact this.congr_deriv (by ring)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => g s - g T) (f' := g') (a := T) (b := T')
    (B := fun s => C * (Real.exp (-T) - Real.exp (-s))) (B' := fun s => C * Real.exp (-s))
    (fun s hs => ((hg s hs.1).sub_const _).continuousAt.continuousWithinAt) (fun s hs => ((hg s hs.1).sub_const _).hasDerivWithinAt)
    (by simp) hB (fun s hs => hb s hs.1) ⟨hTT, le_rfl⟩
  rw [norm_sub_rev]
  refine key.trans ?_
  have := Real.exp_pos (-T')
  nlinarith
section der
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n) {h2 : DegreeSupermodularNorthcott} {χ : ℝ → ℝ}
def DerivTruncationFunction (h2 : DegreeSupermodularNorthcott) (χ : ℝ → ℝ) (s : ℝ) (i : Fin ((n + 1) / 2)) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : ℝ :=
  ProfileProduct (n + 1) (rI χ (n + 1) i) s (halfPolygonVector h2 x)
theorem isTruncationFunction_of_isCutoffProfile (hχ : IsCutoffProfile χ) {s : ℝ} (hs : 0 < s) : IsTruncationFunction (FT h2 χ s : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ) :=
  isTruncationFunction_profileProduct (ρ := fun _ => χ) h2 (fun _ => hχ.sm.continuous) (c := 1)
    (fun _ t => by rw [abs_of_nonneg (FiniteTestFunction₂.cutoffProfile_nonneg_le_one hχ t).1]; exact (FiniteTestFunction₂.cutoffProfile_nonneg_le_one hχ t).2) (fun _ t ht => hχ.zero t ht.le) hs
theorem exists_abs_rI_le (hχ : IsCutoffProfile χ) : ∃ c : ℝ, 0 < c ∧ ∀ i j s, |rI χ (n + 1) i j s| ≤ c := by
  obtain ⟨c, hc0, hc⟩ := exists_admP_rI (N := n + 1) hχ 0
  exact ⟨c, hc0, fun i j s => by simpa using (hc i).bd j 0 (Nat.zero_le _) s⟩
theorem isTruncationFunction_deriv (hχ : IsCutoffProfile χ) {s : ℝ} (hs : 0 < s) (i) : IsTruncationFunction (DerivTruncationFunction (E := E) (n := n) h2 χ s i) := by
  obtain ⟨c, hc0, hc⟩ := exists_abs_rI_le (n := n) hχ
  obtain ⟨c', _, hc'⟩ := exists_admP_rI (N := n + 1) hχ 0
  exact isTruncationFunction_profileProduct h2 (fun j => (contDiff_rI hχ i j).continuous) (hc i) (hc' i).supp hs
theorem hasDerivAt_JT_FT (hχ : IsCutoffProfile χ) {f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s => JT d (FT h2 χ s) f) (-T⁻¹ * ∑ i, JT d (DerivTruncationFunction h2 χ T i) f) T := by
  have := d.hS.lgA
  have hfin : IsFiniteMeasure (d.μ.restrict d.D) := ⟨by simpa using vol d⟩
  obtain ⟨c, hc0, hcb⟩ := exists_abs_rI_le (n := n) hχ
  obtain ⟨c', _, hc'⟩ := exists_admP_rI (N := n + 1) hχ 0
  have hKc := continuous_Kd (θ := thH E n) (disc d) hf hc
  obtain ⟨Ω, hΩ, hreg⟩ := reg_cpt (E := E) (n := n) h2 (2 * T * (((n + 1 : ℕ) : ℝ) ^ 2 + 1))
  obtain ⟨CK, hCK0, hCK⟩ := bd_of_cpt (Γ := LogTwoLattice E n) hΩ hKc (fun γ hγ x => Kd_mul_left_of_mem (adelicInvolution_mem_lattice_iff _) hγ x)
  have hPb : ∀ s, T / 2 < s → s < 2 * T → ∀ i x, ‖WeightedTwistedKernel (DerivTruncationFunction h2 χ s i) f x‖ ≤ c ^ ((n + 1) / 2) * CK := fun s h1 h2' i x => by
    have hs : 0 < s := by linarith
    by_cases e : DerivTruncationFunction h2 χ s i x = 0
    · simp only [WeightedTwistedKernel, e]; simp; positivity
    · simp only [WeightedTwistedKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (LevelDataPolygons.abs_GP_le_pow (hcb i) s _) (hCK x (hreg x fun j => ?_)) (norm_nonneg _) (by positivity)
      refine (le_mul_of_GP_ne_zero (hc' i).supp hs e j).trans ?_
      exact mul_le_mul_of_nonneg_right h2'.le (by positivity)
  let F' : ℝ → AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ := fun s x => ((-s⁻¹ : ℝ) : ℂ) * ∑ i, WeightedTwistedKernel (DerivTruncationFunction h2 χ s i) f x
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := d.μ.restrict d.D) (F := fun s => WeightedTwistedKernel (FT h2 χ s) f) (F' := F') (x₀ := T)
    (s := Set.Ioo (T / 2) (2 * T)) (bound := fun _ => (2 / T) * (Fintype.card (Fin ((n + 1) / 2)) * (c ^ ((n + 1) / 2) * CK)))
    (Ioo_mem_nhds (by linarith) (by linarith))
    ((lt_mem_nhds hT).mono fun s hs => (measurable_truncatedKernel d (isTruncationFunction_of_isCutoffProfile hχ hs) hf hc).aestronglyMeasurable)
    (integrableOn_truncatedKernel d (isTruncationFunction_of_isCutoffProfile hχ hT) hf hc)
    (((Finset.measurable_sum _ fun i _ => measurable_truncatedKernel d (isTruncationFunction_deriv hχ hT i) hf hc).const_mul _).aestronglyMeasurable)
    (Eventually.of_forall fun x s hs => ?_) (integrable_const _) (Eventually.of_forall fun x s hs => ?_)
  · have e : ∫ a, F' T a ∂(d.μ.restrict d.D) = -T⁻¹ * ∑ i, JT d (DerivTruncationFunction h2 χ T i) f := by
      simp only [F']
      rw [integral_const_mul, integral_finsetSum _ fun i _ => integrableOn_truncatedKernel d (isTruncationFunction_deriv hχ hT i) hf hc]
      push_cast
      rfl
    rw [← e]
    exact key.2
  · have hs0 : 0 < s := by linarith [hs.1]
    simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a1 : |(-s⁻¹)| ≤ 2 / T := by
      rw [abs_neg, abs_of_pos (inv_pos.2 hs0), inv_le_comm₀ hs0 (by positivity)]
      have := hs.1
      rw [inv_div]
      exact this.le
    refine mul_le_mul a1 ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hPb s hs.1 hs.2 i x).trans (by simp)
  · have hs0 : 0 < s := by linarith [hs.1]
    have h1 := (hasDerivAt_GP (N := n + 1) hχ (halfPolygonVector h2 x) hs0).ofReal_comp.mul_const (TwistedKernelDiagonal (LogTwoLattice E n) (thH E n) f x)
    refine h1.congr_deriv ?_
    simp only [F', WeightedTwistedKernel, DerivTruncationFunction]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
end der
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology Pointwise
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange.MatrixLatticeDatum
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace EmptyLevelBound
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem cont_of_right {J : Subgroup G} (hJ : IsOpen (J : Set G)) {f : G → ℂ} (h : ∀ j ∈ J, ∀ y, f (y * j) = f y) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h1 : ∀ᶠ z in 𝓝 y, f z = f y := by
    have t : Tendsto (fun z => y⁻¹ * z) (𝓝 y) (𝓝 1) := by
      have : Continuous fun z => y⁻¹ * z := continuous_const.mul continuous_id
      simpa using this.tendsto y
    refine (t.eventually (hJ.mem_nhds J.one_mem)).mono fun z hz => ?_
    have := h _ hz y
    rw [mul_inv_cancel_left] at this
    exact this
  exact continuousAt_const.congr (h1.mono fun z hz => hz.symm)
end gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
section fin
variable {J J₁ : Subgroup (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {φ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ}
  {J₁o : IsOpen (J₁ : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))} {hφ : ∀ j ∈ J₁, act star j φ = φ}
theorem avg_cs (hcs : HasCompactSupport φ) : HasCompactSupport (avg (oO J₁o hφ)) := by
  have : RegularSpace (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := IsTopologicalGroup.regularSpace _
  have : R1Space (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := _root_.instR1Space
  refine HasCompactSupport.of_support_subset_isCompact
    ((AutomorphicRepresentationsGL.Loc.Kf_compact (K := E) (ι := Fin (n + 1))).mul hcs |>.mul (AutomorphicRepresentationsGL.Loc.Kf_compact (K := E) (ι := Fin (n + 1)))) fun y e => ?_
  obtain ⟨κ, hκ, h⟩ := avg_ne e
  refine Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨(star κ)⁻¹, inv_mem (star_KF hκ), _, subset_tsupport _ h, rfl⟩, κ⁻¹, inv_mem hκ, ?_⟩
  group
theorem act_cs (hcs : HasCompactSupport φ) (κ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : HasCompactSupport (act star κ φ) :=
  hcs.comp_homeomorph ((Homeomorph.mulLeft (star κ)).trans (Homeomorph.mulRight κ))
theorem act_cont (hc : Continuous φ) (κ : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Continuous (act star κ φ) :=
  hc.comp ((continuous_const.mul continuous_id).mul continuous_const)
theorem JT_average_eq (d : UnitaryTraceFormula.LatticeDatumChoices E n) {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ} (hF : IsTruncationFunction F) {a : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ} (ha : ∀ i, Continuous (a i))
    (hac : ∀ i, HasCompactSupport (a i)) (hc : Continuous φ) (hcs : HasCompactSupport φ) {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ}
    (hα : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀) :
    JT d F (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) (avg (oO J₁o hφ))) = JT d F (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) φ) := by
  have hO : ∀ ψ ∈ oO J₁o hφ, Continuous ψ ∧ HasCompactSupport ψ := fun ψ h => by
    obtain ⟨κ, hκ, rfl⟩ := mem_orbit_iff_exists_act.1 h
    exact ⟨act_cont hc κ, act_cs hcs κ⟩
  rw [JT_avg_eq_inv_card_mul_sum d hF a ha hac _ hO]
  have h1 : ∀ ψ ∈ oO J₁o hφ, JT d F (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) ψ) = JT d F (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) φ) := fun ψ h => by
    obtain ⟨κ, hκ, rfl⟩ := mem_orbit_iff_exists_act.1 h
    rw [testFunction_act]
    exact JT_twisted_action_invariant d hF (continuous_testFunction₂ d a φ ha hc) (hasCompactSupport_testFunction d a φ hac hcs) hα hκ
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast (oO_nonempty (J₁o := J₁o) (hφ := hφ)).card_pos.ne'
end fin
theorem tT_fn (d : UnitaryTraceFormula.LatticeDatumChoices E n) (a : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ) (b : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ) (y : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) :
    (tT a b).fn y = TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) b (MatrixAlgebraLatticeDatum.rr0 E n * y) := by
  rw [testFunction_prod_apply]
  simp only [ProductTestFunction₄.fn, tT]
  have e1 : ∀ i, (MatrixAlgebraLatticeDatum.rr0 E n * y).1.2 i = AntidiagonalPermGL (n + 1) * y.1.2 i := fun i => by
    show (MatrixAlgebraLatticeDatum.rr0 E n).1.2 i * y.1.2 i = _
    rw [rr0_complexPlace_eq_w0, JG_eq_w0]
  have e2 : (MatrixAlgebraLatticeDatum.rr0 E n * y).2 = w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n + 1) * y.2 := by
    show (MatrixAlgebraLatticeDatum.rr0 E n).2 * y.2 = _
    rw [finitePart_eq_antidiagonal]
  simp only [e1, e2]
theorem JT_eq_empty_level_integral (d : UnitaryTraceFormula.LatticeDatumChoices E n) {F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ} (hF : IsTruncationFunction F) {α₀ : AdelicLeviType E (n + 1) ∅ → ℝ}
    (hα : FdW ((RationalLeviTwoPowerGroup E (N := n + 1) ∅).subgroupOf (AdelicLevi₂ E ∅)) α₀) {a : AutomorphicRepresentationsGL.CP E → GC (n + 1) → ℂ} {b : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ}
    (hf : Continuous (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) b)) (hc : HasCompactSupport (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) b)) :
    JT d F (TwistedTraceFormula.tf d (TwistedTraceFormula.complexPlacesProduct a) b) = LevelIntegral ∅ (μ0 d) α₀ F (tT a b).fn id := by
  obtain ⟨c, hc'⟩ := hF.bd
  obtain ⟨Ω, hΩ, hs⟩ := hF.cpt
  rw [JT_eq_of_fdW d hα hF.meas hc' hF.inv hΩ hs hf hc]
  congr 1
  funext y
  rw [tT_fn d]
theorem lip_bdd {Q : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (hQ : IsCompact Q) : ∃ R : ℝ, 1 ≤ R ∧ ∀ y ∈ Q,
    lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≤ R ∧ lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ ≤ R := by
  obtain ⟨t, -, ht⟩ := hQ.elim_nhds_subcover (fun y => y • (FiniteMaximalCompactSubgroup E (n + 1) : Set (GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) fun y _ =>
    ((KF_open (E := E) (N := n + 1)).smul y).mem_nhds (Set.mem_smul_set.2 ⟨1, one_mem _, by simp⟩)
  refine ⟨1 + ∑ y ∈ t, (|lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))| + |lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹|), ?_, fun z hz => ?_⟩
  · have := Finset.sum_nonneg (s := t) fun y (_ : y ∈ t) => add_nonneg (abs_nonneg (lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))))) (abs_nonneg (lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹))
    linarith
  · obtain ⟨y, hy, κ, hκ, rfl⟩ : ∃ y ∈ t, ∃ κ ∈ FiniteMaximalCompactSubgroup E (n + 1), z = y * κ := by
      obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (ht hz)
      obtain ⟨κ, hκ, e⟩ := Set.mem_smul_set.1 h
      exact ⟨y, hy, κ, hκ, e.symm⟩
    have e1 := lip_KF (one_mem _) hκ y
    have e2 := lip_KF_inv (one_mem _) hκ y
    rw [one_mul] at e1 e2
    have hs := Finset.single_le_sum (f := fun y => |lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))| + |lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹|)
      (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hy
    replace hs : |lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))| + |lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹| ≤ _ := hs
    have a1 := le_abs_self (lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))))
    have a2 := le_abs_self (lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹)
    have a3 := abs_nonneg (lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))))
    have a4 := abs_nonneg (lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹)
    exact ⟨by show lip (((1, 1), y * κ) : AdelicGeneralLinear E (n + 1)) ≤ _; rw [e1]; show lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≤ _; linarith,
      by show lip (((1, 1), y * κ) : AdelicGeneralLinear E (n + 1))⁻¹ ≤ _; rw [e2]; show lip ((1, y) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))⁻¹ ≤ _; linarith⟩
end EmptyLevelBound
end C
end TwistedTraceFormula
end
end
