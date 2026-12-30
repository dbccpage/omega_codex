import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.BadPairsStatement
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SharpGaugeVectors
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.FibrewiseSums
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.PureTensorDivisibility
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CentralIntegration
section
open Matrix Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.WhittakerFiniteRank
open AutomorphicRepresentationsGL (Wh)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem exists_finiteDimensional_fixed_whittaker {ρ : Rp (GLv (Fin n) v)} {ψ : AddChar (Fv K v) Circle} (S : RankinSelbergTheory.IsIrreducibleGeneric₂ ρ ψ) (ha : SymplecticTransfer.Admis ρ.π)
    {J : Subgroup (GLv (Fin n) v)} (hJ : IsOpen (J : Set (GLv (Fin n) v))) :
    ∃ V : Submodule ℂ (GLv (Fin n) v → ℂ), FiniteDimensional ℂ V ∧ (∀ W ∈ V, W ∈ Wh ρ ψ) ∧
      ∀ W ∈ Wh ρ ψ, (∀ j ∈ J, ∀ g, W (g * j) = W g) → W ∈ V := by
  obtain ⟨Λ, S⟩ := S
  let L : ρ.Y →ₗ[ℂ] (GLv (Fin n) v → ℂ) :=
    { toFun := fun y => LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y
      map_add' := fun a b => by ext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]
      map_smul' := fun c a => by ext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] }
  have eL : ∀ y g, L y g = Λ (ρ.π g y) := fun _ _ => rfl
  have inj : LinearMap.ker L = ⊥ := by
    refine (S.i.2 (LinearMap.ker L) fun h ξ hξ => ?_).resolve_right fun e => S.ne ?_
    · rw [LinearMap.mem_ker] at hξ ⊢
      ext g
      have := congrFun hξ (g * h)
      rw [eL, map_mul] at this
      rw [eL]
      simpa using this
    · ext y
      have : y ∈ LinearMap.ker L := e ▸ Submodule.mem_top
      have := congrFun (LinearMap.mem_ker.1 this) 1
      rw [eL] at this
      simpa using this
  obtain ⟨W₀, fd, hW⟩ := ha.2 J hJ
  refine ⟨W₀.map L, inferInstance, ?_, fun W hW' hf => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact S.wh.2 ⟨y, rfl⟩
  · obtain ⟨y, rfl⟩ := S.wh.1 hW'
    refine ⟨y, hW y fun j hj => ?_, rfl⟩
    have : L (ρ.π j y) = L y := by
      ext g
      have := hf j hj g
      simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul] at this
      simpa [eL] using this
    have z : ρ.π j y - y ∈ LinearMap.ker L := by simp [LinearMap.mem_ker, this]
    rw [inj, Submodule.mem_bot] at z
    exact sub_eq_zero.1 z
theorem mem_hs {X ι : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] {f : ι → X → ℂ} {F : X → ℂ}
    (hf : ∀ i, f i ∈ V) (hs : ∀ x, HasSum (fun i => f i x) (F x)) : F ∈ V := by
  have h : HasSum f F := Pi.hasSum.2 hs
  exact (Submodule.closed_of_finiteDimensional V).mem_of_tendsto h
    (Filter.Eventually.of_forall fun s => V.sum_mem fun i _ => hf i)
theorem mem_lim {X : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] {F : X → ℂ}
    (h : ∀ ε > (0 : ℝ), ∃ f ∈ V, ∀ x, ‖F x - f x‖ ≤ ε) : F ∈ V := by
  choose f hf hb using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  refine (Submodule.closed_of_finiteDimensional V).mem_of_tendsto (f := f) (b := Filter.atTop)
    (tendsto_pi_nhds.2 fun x => ?_) (Filter.Eventually.of_forall hf)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]
  exact hb k x
theorem fin2 {X Y : Type} (V₁ : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V₁] (V₂ : Submodule ℂ (Y → ℂ)) (P : X → Y → ℂ)
    (h1 : ∀ y, (fun x => P x y) ∈ V₁) (h2 : ∀ x, P x ∈ V₂) : ∃ (m : ℕ) (W : Fin m → X → ℂ) (W' : Fin m → Y → ℂ),
      (∀ c, W c ∈ V₁ ∧ W' c ∈ V₂) ∧ ∀ x y, P x y = ∑ c, W c x * W' c y := by
  let B := Module.finBasis ℂ V₁
  let ev : X → Module.Dual ℂ V₁ := fun x => (LinearMap.proj x) ∘ₗ V₁.subtype
  have top : Submodule.span ℂ (Set.range ev) = ⊤ := by
    have e : (Submodule.span ℂ (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      rw [Submodule.mem_dualCoannihilator] at hf
      exact Subtype.ext (funext fun x => hf _ (Submodule.subset_span ⟨x, rfl⟩))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range ev)), e]
    simp
  let sl : Y → V₁ := fun y => ⟨_, h1 y⟩
  have key : ∀ l : Module.Dual ℂ V₁, (fun y => l (sl y)) ∈ V₂ := fun l => by
    have hl : l ∈ Submodule.span ℂ (Set.range ev) := top ▸ Submodule.mem_top
    induction hl using Submodule.span_induction with
    | mem x h => obtain ⟨x, rfl⟩ := h; exact h2 x
    | zero => exact V₂.zero_mem
    | add a b _ _ ha hb => exact V₂.add_mem ha hb
    | smul t a _ ha => exact V₂.smul_mem t ha
  refine ⟨_, fun c => (B c).1, fun c y => B.coord c (sl y), fun c => ⟨(B c).2, key _⟩, fun x y => ?_⟩
  have := congrArg (fun f : V₁ => f.1 x) (B.sum_repr (sl y))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  rw [show P x y = (sl y).1 x from rfl, ← this]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _
end CyclicBaseChange.E.S.WhittakerFiniteRank
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.WhittakerFiniteRank
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂ finiteEmbedding_fst)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (G ArchimedeanGL₃ GF iT PartialWhittakerCoefficient χb ψb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix pW)
open DedekindConjecture (tf RightConvolution₄ Pure)
open SharpGaugeVectors (tFn)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem generic_b (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) (b : Bool) : RankinSelbergTheory.IsIrreducibleGeneric₂ (π.loc v) (ψb b v) := by
  cases b
  · exact RankinSelbergTheory.C4.ψf v ▸ (RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v).inv
  · exact RankinSelbergTheory.C4.ψt v ▸ RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v
theorem adm_v (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) : SymplecticTransfer.Admis (π.loc v).π :=
  ((RankinSelbergTheory.Main.facEx K n π true hn hu).1 v).2.1
theorem pure_sl {b} {π : Cusp K (Fin n)} {ψ w W} (h : Pure b π ψ w W) (z : G K n) (hz : cp v z.2 = 1) :
    ∃ c : ℂ, ∀ x, PartialWhittakerCoefficient (χb K b) 1 ψ (z * finitePlaceEmbeddingGL v x) = c * W v x := by
  obtain ⟨-, -, ⟨-, ae⟩, e, -, -⟩ := h
  have fin := (ae.and (eventually_localComponent_mem_integral₂ (ι := Fin n) z.2))
  rw [Filter.eventually_cofinite] at fin
  set S : Finset (Pl K) := insert v fin.toFinset with hS
  refine ⟨w z.1 * ∏ u ∈ S.erase v, W u (cp u z.2), fun x => ?_⟩
  have m : ∀ u, u ≠ v → W u (cp u (z * finitePlaceEmbeddingGL v x).2) = W u (cp u z.2) := fun u hu => by
    simp only [Prod.snd_mul, map_mul, localComponent_finiteEmbedding_of_ne₂ hu, mul_one]
  have m' : W v (cp v (z * finitePlaceEmbeddingGL v x).2) = W v x := by
    simp only [Prod.snd_mul, map_mul, cp_jF_snd, hz, one_mul]
  rw [e, RankinSelbergTheory.pW, finprod_eq_prod_of_mulSupport_subset (s := S), ← Finset.mul_prod_erase S _ (Finset.mem_insert_self v _), m',
    Finset.prod_congr rfl fun u hu => m u (Finset.ne_of_mem_erase hu)]
  · simp only [Prod.fst_mul, finiteEmbedding_fst, mul_one]
    ring
  · intro u hu
    by_contra hn'
    have nv : u ≠ v := fun e => hn' (by simp [hS, e])
    have nb : ¬ ¬ ((W u 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), ∀ g, W u (g * k) = W u g) ∧ cp u z.2 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) := fun h =>
      hn' (by simp only [hS, Finset.coe_insert, Set.Finite.coe_toFinset]; exact Or.inr h)
    obtain ⟨⟨h1, h2⟩, h3⟩ := not_not.1 nb
    apply hu
    show W u (cp u (z * finitePlaceEmbeddingGL v x).2) = 1
    rw [m u nv]
    have := h2 _ h3 1
    rw [one_mul] at this
    exact this.trans h1
theorem span_sl (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) (b : Bool) (z : G K n) (hz : cp v z.2 = 1) {f : G K n → ℂ}
    (hf : f ∈ Submodule.span ℂ {ψ | ∃ w W, Pure b π ψ w W}) :
    Continuous f ∧ (fun x => PartialWhittakerCoefficient (χb K b) 1 f (z * finitePlaceEmbeddingGL v x)) ∈ Wh (π.loc v) (ψb b v) := by
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) b
  have S := generic_b (v := v) hn hu b
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, W, h⟩ := h
    obtain ⟨c, e⟩ := pure_sl (v := v) h z hz
    refine ⟨h.2.1.cont, ?_⟩
    have := RankinSelbergTheory.smul_mem_whittakerModel (h.2.2.1.1 v) c
    convert this using 1
    funext x
    simpa using e x
  | zero =>
    refine ⟨continuous_const, ?_⟩
    obtain ⟨W, hW, -⟩ := S.one
    have := RankinSelbergTheory.smul_mem_whittakerModel hW 0
    convert this using 1
    funext x
    simp [RankinSelbergTheory.PartialWhittakerCoefficient]
  | add x y _ _ a b' =>
    refine ⟨a.1.add b'.1, ?_⟩
    have := S.add a.2 b'.2
    convert this using 1
    funext g
    rw [RankinSelbergTheory.H.partialWhittakerCoefficient_add hχ a.1 b'.1 1]
    rfl
  | smul t x _ a =>
    refine ⟨a.1.const_smul t, ?_⟩
    have := RankinSelbergTheory.smul_mem_whittakerModel a.2 t
    convert this using 1
    funext g
    rw [RankinSelbergTheory.H.partialWhittakerCoefficient_smul t x 1]
    rfl
theorem whittakerCoeff_mul_of_fixed {U : Subgroup (GF K n)} {f : G K n → ℂ} (h : Fix U f) (χ) (g : G K n) {a : GF K n} (ha : a ∈ U) :
    PartialWhittakerCoefficient χ 1 f (g * (1, a)) = PartialWhittakerCoefficient χ 1 f g := by
  simp only [RankinSelbergTheory.PartialWhittakerCoefficient, ← mul_assoc, h a ha]
theorem fix_sl {U : Subgroup (GF K n)} {f : G K n → ℂ} (h : Fix U f) (χ) (z : G K n) (j : GLv (Fin n) v) (hj : (finitePlaceEmbeddingGL v j).2 ∈ U)
    (g : GLv (Fin n) v) : PartialWhittakerCoefficient χ 1 f (z * finitePlaceEmbeddingGL v (g * j)) = PartialWhittakerCoefficient χ 1 f (z * finitePlaceEmbeddingGL v g) := by
  have e : finitePlaceEmbeddingGL v j = ((1, (finitePlaceEmbeddingGL v j).2) : G K n) := Prod.ext (finiteEmbedding_fst v j) rfl
  rw [map_mul, ← mul_assoc, e]
  exact whittakerCoeff_mul_of_fixed h χ _ hj
def LocalOpenSubgroup (U : Subgroup (GF K n)) (v : Pl K) : Subgroup (GLv (Fin n) v) := U.comap ((MonoidHom.snd _ _).comp (finitePlaceEmbeddingGL v))
theorem isOpen_localOpenSubgroup {U : Subgroup (GF K n)} (h : IsOpen (U : Set (GF K n))) : IsOpen (LocalOpenSubgroup U v : Set (GLv (Fin n) v)) :=
  h.preimage (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v))
theorem WK_mul_jF_mem_Wh_of_smo (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {π : Cusp K (Fin n)} (hc : Cen π.1 0) (hu : π.Unitary)
    (b : Bool) (z : G K n) (hz : cp v z.2 = 1) {φ : G K n → ℂ} (h : IsSmoothedVector μ π φ) :
    (fun x => PartialWhittakerCoefficient (χb K b) 1 φ (z * finitePlaceEmbeddingGL v x)) ∈ Wh (π.loc v) (ψb b v) := by
  obtain ⟨υ, u, φ₀, hυ, hf, h0, rfl⟩ := h
  obtain ⟨D, s0⟩ := SharpGaugeVectors.exists_fundamentalSet hn hμ
  have tr : SimpleTraceFormula.Triv 1 π := ⟨0, hc, by simp⟩
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) b
  obtain ⟨U, Uo, hU⟩ := DedekindConjecture.smB K n 1 μ D υ u s0 hυ hf
  obtain ⟨V, fd, hV1, hV2⟩ := exists_finiteDimensional_fixed_whittaker (generic_b (v := v) hn hu b) (adm_v hn hu) (isOpen_localOpenSubgroup (v := v) Uo)
  refine hV1 _ (mem_lim V fun ε hε => ?_)
  obtain ⟨C, C0, hC⟩ := hU 0
  have cpos : 0 < C + 1 := by linarith
  obtain ⟨φ₁, m1, d, hs⟩ := DedekindConjecture.smoothedPureTensorsDense_holds K n 1 μ D π b υ u s0 tr hυ hf φ₀ h0 (ε / (C + 1)) (div_pos hε cpos)
  have m0 := DedekindConjecture.van.mem_C2 s0 tr h0
  have m1c := DedekindConjecture.van.mem_C2 s0 tr m1
  have md := DedekindConjecture.van.mem_C2 s0 tr (sub_mem h0 m1)
  have cc := DedekindConjecture.van.continuous_hasCompactSupport_tensor hυ hf
  refine ⟨_, hV2 _ (span_sl hn hu b z hz hs).2 fun j hj g => fix_sl (hC _ m1c).2.1 _ z j hj g, fun x => ?_⟩
  have hb : C * DedekindConjecture.n2 μ D (φ₀ - φ₁) ≤ ε := by
    calc C * DedekindConjecture.n2 μ D (φ₀ - φ₁) ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left d C0
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hε cpos).le
      _ = ε := by field_simp
  have e := DedekindConjecture.van.Rf_sub_of_continuous hμ cc.1 cc.2 m0.1 m1c.1
  have a1 := (hC _ md).1.cont
  have a2 := (hC _ m1c).1.cont
  have e2 : RightConvolution₄ μ (tf υ u) φ₀ = RightConvolution₄ μ (tf υ u) (φ₀ - φ₁) + RightConvolution₄ μ (tf υ u) φ₁ := by
    rw [e]; exact (sub_add_cancel _ _).symm
  have : PartialWhittakerCoefficient (χb K b) 1 (RightConvolution₄ μ (tf υ u) φ₀) (z * finitePlaceEmbeddingGL v x) - PartialWhittakerCoefficient (χb K b) 1 (RightConvolution₄ μ (tf υ u) φ₁) (z * finitePlaceEmbeddingGL v x) =
      PartialWhittakerCoefficient (χb K b) 1 (RightConvolution₄ μ (tf υ u) (φ₀ - φ₁)) (z * finitePlaceEmbeddingGL v x) := by
    rw [e2, RankinSelbergTheory.H.partialWhittakerCoefficient_add hχ a1 a2 1]
    simp
  show ‖_ - _‖ ≤ ε
  rw [this]
  exact TermwiseIntegrationLemmas.norm_whittakerCoeff_le hχ (fun g => (RankinSelbergTheory.A1.RightDerivativesBounded.norm (hC _ md).2.2 g).trans hb) _
theorem smo_st_of_smo (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {π : Cusp K (Fin n)} (hc : Cen π.1 0) (hu : π.Unitary)
    {ψ : G K n → ℂ} (h : IsSmoothedVector μ π ψ) : IsSmoothedVector μ π (st ψ) := by
  obtain ⟨υ, u, φ₀, hυ, hf, h0, rfl⟩ := h
  obtain ⟨D, s0⟩ := SharpGaugeVectors.exists_fundamentalSet hn hμ
  exact ⟨_, _, st φ₀, SharpGaugeVectors.smooth_conj_comp_transpose hυ, SharpGaugeVectors.locallyConstantCompact_conj_comp hf, SharpGaugeVectors.st_mem s0 ⟨0, hc, by simp⟩ hu h0, SharpGaugeVectors.star_rightConvolution_tensor hμ υ u φ₀⟩
end CyclicBaseChange.E.S.WhittakerFiniteRank
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.WhittakerFiniteRank
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (G ArchimedeanGL₃ GF iT adelicInvTranspose_mul PartialWhittakerCoefficient χb ψb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix)
open TermwiseIntegrationLemmas (sum_ab hasSum_whittakerCoeff whittakerCoeff_const_mul whittakerCoeff_mul_const norm_whittakerCoeff_le st_apply sc_st)
open SharpGaugeVectors (tFn iT_mk_one_left tFn_cont)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def KernelFiniteRankPointsTrivialAtPlace : Prop := AllK fun K _ _ n => ∀ (μ : Measure (G K n)) (σ : Cusp K (Fin n)) k (v : Pl K) b (z y : G K n), μ.IsHaarMeasure →
  Cen σ.1 0 → σ.Unitary → HasSmoothVectorExpansion μ σ k → cp v z.2 = 1 → cp v y.2 = 1 → IsFiniteSumWhittakerProducts b (σ.loc v) fun x y' => WW b k (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y')
theorem hasSum_doubleWhittakerCoefficient {ι : Type} {k : G K n → G K n → ℂ} {φ ψ : ι → G K n → ℂ} (h : IsKernelExpansion k φ ψ) (b : Bool) (z y : G K n) :
    HasSum (fun i => PartialWhittakerCoefficient (χb K b) 1 (φ i) z * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y) (WW b k z y) := by
  obtain ⟨hc, ⟨U, Uo, hU⟩, hm, hsum⟩ := h
  have := hc
  obtain ⟨a, c, hab, sa, sb⟩ := hm 0
  have hχ := RankinSelbergTheory.L2.ps_χb (K := K) b
  have na : ∀ i x, ‖φ i x‖ ≤ a i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).1 x
  have nb : ∀ i x, ‖ψ i x‖ ≤ c i := fun i x => RankinSelbergTheory.A1.RightDerivativesBounded.norm (hab i).2 x
  have ns : ∀ i x, ‖st (ψ i) x‖ ≤ c i := fun i x => by rw [st_apply, RCLike.norm_conj]; exact nb i _
  have a0 : ∀ i, 0 ≤ a i := fun i => (norm_nonneg _).trans (na i 1)
  have b0 : ∀ i, 0 ≤ c i := fun i => (norm_nonneg _).trans (nb i 1)
  have sab := sum_ab a0 b0 sa sb
  have cs : ∀ i, Continuous (st (ψ i)) := fun i => (sc_st (hU i).2.1).cont
  have cφ : ∀ i, Continuous (φ i) := fun i => (hU i).1.cont
  have nw : ∀ i, ‖PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y‖ ≤ c i := fun i => norm_whittakerCoeff_le hχ (ns i) y
  have s1 : ∀ x, HasSum (fun i => φ i x * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y) (PartialWhittakerCoefficient (χb K b) 1 (fun y' => k x (iT y')) y) := fun x => by
    have := hasSum_whittakerCoeff hχ (h := fun i y' => φ i x * st (ψ i) y') (f := fun y' => k x (iT y')) (c := fun i => a i * c i)
      (fun i => continuous_const.mul (cs i))
      (fun i y' => by rw [norm_mul]; exact mul_le_mul (na i x) (ns i y') (norm_nonneg _) (a0 i))
      sab (fun y' => hsum x (iT y')) y
    simpa only [whittakerCoeff_const_mul] using this
  have s2 := hasSum_whittakerCoeff hχ (h := fun i x => φ i x * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) y)
    (f := fun x => PartialWhittakerCoefficient (χb K b) 1 (fun y' => k x (iT y')) y) (c := fun i => a i * c i)
    (fun i => (cφ i).mul continuous_const)
    (fun i x => by rw [norm_mul]; exact mul_le_mul (na i x) (nw i) (norm_nonneg _) (a0 i)) sab s1 z
  simp only [whittakerCoeff_mul_const] at s2
  exact s2
def tH : GF K n →* GF K n := MonoidHom.mk' tFn fun a c => by
  have := adelicInvTranspose_mul ((1, a) : G K n) ((1, c) : G K n)
  rw [show ((1, a) * (1, c) : G K n) = (1, a * c) from Prod.ext (mul_one _) rfl, iT_mk_one_left, iT_mk_one_left, iT_mk_one_left] at this
  exact congrArg Prod.snd this
theorem fix_st {U : Subgroup (GF K n)} {ψ : G K n → ℂ} (h : Fix U ψ) : Fix (U.comap tH) (st ψ) := fun u hu g => by
  rw [st_apply, st_apply, adelicInvTranspose_mul, iT_mk_one_left]
  exact congrArg _ (h _ hu _)
theorem tH_open {U : Subgroup (GF K n)} (h : IsOpen (U : Set (GF K n))) : IsOpen ((U.comap tH : Subgroup (GF K n)) : Set (GF K n)) :=
  h.preimage tFn_cont
theorem finiteRankAwayFromPlace : KernelFiniteRankPointsTrivialAtPlace := by
  intro K _ _ n hn μ σ k v b z y hμ hc hu ⟨ι, φ, ψ, he, hs⟩ hz hy
  obtain ⟨U, Uo, hU⟩ := he.2.1
  have S := generic_b (v := v) hn hu b
  have ad := adm_v (v := v) hn hu
  obtain ⟨V₁, f₁, a₁, b₁⟩ := exists_finiteDimensional_fixed_whittaker S ad (isOpen_localOpenSubgroup (v := v) Uo)
  obtain ⟨V₂, f₂, a₂, b₂⟩ := exists_finiteDimensional_fixed_whittaker S ad (isOpen_localOpenSubgroup (v := v) (tH_open Uo))
  have hA : ∀ i, (fun x => PartialWhittakerCoefficient (χb K b) 1 (φ i) (z * finitePlaceEmbeddingGL v x)) ∈ V₁ := fun i =>
    b₁ _ (WK_mul_jF_mem_Wh_of_smo hn hμ hc hu b z hz (hs i).1) fun j hj g => fix_sl (hU i).2.2.1 _ z j hj g
  have hB : ∀ i, (fun x => PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) (y * finitePlaceEmbeddingGL v x)) ∈ V₂ := fun i =>
    b₂ _ (WK_mul_jF_mem_Wh_of_smo hn hμ hc hu b y hy (smo_st_of_smo hn hμ hc hu (hs i).2)) fun j hj g => fix_sl (fix_st (hU i).2.2.2) _ y j hj g
  obtain ⟨m, W, W', hW, e⟩ := fin2 V₁ V₂ (fun x y' => WW b k (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y'))
    (fun y' => mem_hs V₁ (f := fun i x => PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) (y * finitePlaceEmbeddingGL v y') * PartialWhittakerCoefficient (χb K b) 1 (φ i) (z * finitePlaceEmbeddingGL v x))
      (fun i => V₁.smul_mem _ (hA i)) fun x => by
        simpa only [mul_comm] using hasSum_doubleWhittakerCoefficient he b (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y'))
    (fun x => mem_hs V₂ (f := fun i y' => PartialWhittakerCoefficient (χb K b) 1 (φ i) (z * finitePlaceEmbeddingGL v x) * PartialWhittakerCoefficient (χb K b) 1 (st (ψ i)) (y * finitePlaceEmbeddingGL v y'))
      (fun i => V₂.smul_mem _ (hB i)) fun y' => hasSum_doubleWhittakerCoefficient he b (z * finitePlaceEmbeddingGL v x) (y * finitePlaceEmbeddingGL v y'))
  exact ⟨m, W, W', fun c => ⟨a₁ _ (hW c).1, a₂ _ (hW c).2⟩, e⟩
end CyclicBaseChange.E.S.WhittakerFiniteRank
end
end
