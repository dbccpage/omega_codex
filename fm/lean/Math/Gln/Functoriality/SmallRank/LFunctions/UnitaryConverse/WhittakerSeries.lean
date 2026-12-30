import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerLaws
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.CosetCoefficients
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth IsNormalizedSphericalGL IntegralGLSubgroup IsRightInvariantSpace UniT supA)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ}
open AutomorphicRepresentationsGL (rationalToAdelicGL₄)
open CellEstimates.MirabolicSeriesAndConstantTerms (Cos NN ee)
def SemilocalNorm (y : RS S) : ℝ := (∏ w, |y.1.1 w|) * (∏ w, ‖y.1.2 w‖ ^ 2) * ∏ v, ‖y.2 v‖
theorem semilocalNorm_mul (x y : RS S) : SemilocalNorm (x * y) = SemilocalNorm x * SemilocalNorm y := by
  simp only [SemilocalNorm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, abs_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
  ring
theorem semilocalNorm_one : SemilocalNorm (1 : RS S) = 1 := by simp [SemilocalNorm]
theorem continuous_semilocalNorm : Continuous (SemilocalNorm : RS S → ℝ) := by unfold SemilocalNorm; fun_prop
def gR (S : Finset (Pl K)) : GLAdeles K n →* GL (Fin n) (RS S) := (GeneralLinearGroup.map (ρS S)).comp jG
theorem semilocalMatrix_val (a : GLAdeles K n) : (gR S a).val = (jG a).val.map (ρS S) := rfl
theorem semilocalMatrix_congr {a b : GLAdeles K n} (h1 : a.1 = b.1) (h2 : ∀ v ∈ S, cp v a.2 = cp v b.2) : gR S a = gR S b := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  obtain rfl : a = b := h1
  refine Units.ext (Matrix.ext fun i j => Prod.ext rfl (funext fun v => ?_))
  exact congrArg (fun g : GL (Fin n) _ => g.val i j) (h2 v.1 v.2)
def semilocalDetNorm (S : Finset (Pl K)) (a : GLAdeles K n) : ℝ := SemilocalNorm (gR S a).val.det
theorem semilocalDetNorm_mul (a b : GLAdeles K n) : semilocalDetNorm S (a * b) = semilocalDetNorm S a * semilocalDetNorm S b := by
  rw [semilocalDetNorm, map_mul, Units.val_mul, det_mul, semilocalNorm_mul]; rfl
theorem semilocalDetNorm_one : semilocalDetNorm S (1 : GLAdeles K n) = 1 := by simp [semilocalDetNorm, semilocalNorm_one]
theorem semilocalDetNorm_inv (a : GLAdeles K n) : semilocalDetNorm S a⁻¹ = (semilocalDetNorm S a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← semilocalDetNorm_mul, inv_mul_cancel, semilocalDetNorm_one])
theorem absDet_dR_pos (a : GLAdeles K n) : 0 < semilocalDetNorm S a := lt_of_le_of_ne (by unfold semilocalDetNorm SemilocalNorm; positivity) fun e => by
  have := semilocalDetNorm_mul (S := S) a a⁻¹
  rw [mul_inv_cancel, semilocalDetNorm_one, ← e] at this; simp at this
theorem continuous_adelicMatrix : Continuous (jG : GLAdeles K n → _) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous
theorem continuous_semilocalDetNorm : Continuous (semilocalDetNorm S : GLAdeles K n → ℝ) :=
  continuous_semilocalNorm.comp (Units.continuous_val.comp ((SymplecticTransfer.glMap_cont ρS_cont).comp continuous_adelicMatrix)).matrix_det
theorem semilocalDetNorm_eq (a : GLAdeles K n) : semilocalDetNorm S a = SemilocalNorm (ρS S (jG a).val.det) := by rw [semilocalDetNorm, semilocalMatrix_val, RingHom.map_det]; rfl
theorem dR_eq_one_of_unipotent {u : GLAdeles K n} (h : UniT (jG u)) : semilocalDetNorm S u = 1 := by rw [semilocalDetNorm_eq, h.det, map_one, semilocalNorm_one]
theorem detNormOutside_eq_inv (γ : GL (Fin n) K) : dS S γ = (semilocalDetNorm S (rationalToAdelicGL₄ K _ γ))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h := AutomorphicRepresentationsGL.ideleNorm_principal_eq_one (GeneralLinearGroup.det γ)
  have f := finprod_mem_mul_sdiff' (s := (S : Set (Pl K))) (Set.subset_univ _)
    ((AutomorphicRepresentationsGL.finite_mulSupport_norm_ev (AutomorphicRepresentationsGL.principalIdele₂ K (GeneralLinearGroup.det γ)).2).inter_of_right _)
  rw [finprod_mem_coe_finset, finprod_mem_univ, ← Finset.prod_coe_sort] at f
  rw [← h, AutomorphicRepresentationsGL.ideleNorm_eq_prod, AutomorphicRepresentationsGL.abF, ← f, semilocalDetNorm_eq, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, AutomorphicRepresentationsGL.adelicDet_rational, SemilocalNorm, mul_assoc, dS,
    finprod_subtype_eq_finprod_cond (f := fun v => ‖toV v γ.val.det‖) (p := (· ∉ S))]
  simp only [Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe]
  rfl
theorem detNormOutside_pos (γ : GL (Fin n) K) : 0 < dS S γ := by rw [detNormOutside_eq_inv]; exact inv_pos.2 (absDet_dR_pos _)
theorem detNormOutside_mul (a b : GL (Fin n) K) : dS S (a * b) = dS S a * dS S b := by
  simp only [detNormOutside_eq_inv, map_mul, semilocalDetNorm_mul, mul_inv]
theorem uni_rat {γ : GL (Fin n) K} (h : UniT γ) : UniT (jG (rationalToAdelicGL₄ K _ γ)) := by
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact h.map _
variable {P : LocalFunctionSpaces S n} {χ : AddChar (AdeleRingProduct K) ℂ} {w : GLAdeles K n → ℂ} {k : ℝ → ℂ}
theorem term_N (hP : LocFam P) (h : SemilocalWhittakerData P χ w) {ξ} (hξ : ξ ∈ Pif P) (a u) {ν : GL (Fin n) K} (hν : UniT ν) (γ) :
    term S w k ξ a u (ν * γ) = term S w k ξ a u γ := by
  have e := whittaker_mul_local_unipotent_mul hP h hξ (uni_rat hν) (rationalToAdelicGL₄ K _ γ * a) (rationalToAdelicGL₄ K _ γ).2
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, show supA (GeneralLinearGroup.map (φK K) ν).val = φK K (supA ν.val) from
    SymplecticTransfer.superdiagonalSum_map₂ (φK K) ν.val, h.ps.rat, one_mul] at e
  have d : dS S (ν * γ) = dS S γ := by rw [detNormOutside_mul, detNormOutside_eq_inv, dR_eq_one_of_unipotent (uni_rat hν), inv_one, one_mul]
  simp only [term, d, map_mul, Prod.snd_mul, mul_assoc (rationalToAdelicGL₄ K _ ν)]
  linear_combination ((dS S γ ^ (1 + n / 2 : ℝ) : ℝ) * k (u * dS S γ)) * e
theorem term_mul (ξ) (a : GLAdeles K n) (u) (δ γ : GL (Fin n) K) : term S w k ξ a u (δ * γ) =
    (dS S γ ^ (1 + n / 2 : ℝ) : ℝ) * term S w k (rt (rationalToAdelicGL₄ K _ γ).2 ξ) (rationalToAdelicGL₄ K _ γ * a) (u * dS S γ) δ := by
  simp only [term, detNormOutside_mul, map_mul, Prod.snd_mul, rightTranslate_apply₂, mul_assoc (rationalToAdelicGL₄ K _ δ), mul_assoc u,
    mul_comm (dS S γ), Real.mul_rpow (detNormOutside_pos _).le (detNormOutside_pos _).le]
  push_cast; ring
theorem term_lin (c : ℂ) (ξ ξ') (a : GLAdeles K n) (u γ) :
    term S w k (c • ξ + ξ') a u γ = c * term S w k ξ a u γ + term S w k ξ' a u γ := by
  simp only [term, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem term_cont (h : Continuous w) (ξ u γ) : Continuous fun a : GLAdeles K n => term S w k ξ a u γ := by
  unfold term; fun_prop
variable {Rep : (Fin n → K) → Set (GL (Fin n) K)}
def Bd {ι X : Type} [TopologicalSpace X] (f : ι → X → ℂ) : Prop := ∀ C, IsCompact C → ∃ B, ∀ a ∈ C,
  Summable (fun i => ‖f i a‖) ∧ ∑' i, ‖f i a‖ ≤ B
theorem Bd.sm {ι X : Type} [TopologicalSpace X] {f : ι → X → ℂ} (h : Bd f) (a) : Summable fun i => ‖f i a‖ :=
  let ⟨_, h⟩ := h {a} isCompact_singleton; (h a rfl).1
theorem LocallyUniformAbsConv.bd {ι X : Type} [TopologicalSpace X] {f : ι → X → ℂ} (h : LocallyUniformAbsConv f) (c : ∀ i, Continuous (f i)) :
    Bd f := fun C hC => by
  obtain ⟨s, hs⟩ := h
  obtain ⟨B, hB⟩ := hC.bddAbove_image (hs.continuous
    (.of_forall fun s => continuous_finsetSum _ fun y _ => (c _).norm)).continuousOn
  refine ⟨B, fun a ha => ?_⟩
  have : HasSum (fun i => ‖f i a‖) (s a) := hs.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ a)
  exact ⟨this.summable, this.tsum_eq.trans_le (hB ⟨a, ha, rfl⟩)⟩
theorem span_ind {p : (GLFiniteAdeles K n → ℂ) → Prop} {𝔛} (h1 : ∀ ξ ∈ 𝔛, p ξ) (h0 : p 0)
    (h : ∀ (c : ℂ), ∀ x ∈ Submodule.span ℂ 𝔛, ∀ y ∈ Submodule.span ℂ 𝔛, p x → p y → p (c • x + y)) {ξ}
    (hξ : ξ ∈ Submodule.span ℂ 𝔛) : p ξ := by
  induction hξ using Submodule.span_induction with
  | mem x hx => exact h1 x hx
  | zero => exact h0
  | add x y hx hy a b => simpa using h 1 x hx y hy a b
  | smul c x hx a => simpa using h c x hx 0 (zero_mem _) a h0
theorem bd_span {𝔛} {ι : Type} (g : ι → GL (Fin n) K) (u) (h : ∀ ξ ∈ 𝔛, Bd fun i a => term S w k ξ a u (g i)) :
    ∀ ξ ∈ Submodule.span ℂ 𝔛, Bd fun i a => term S w k ξ a u (g i) := fun ξ hξ =>
  span_ind (p := fun ξ => Bd fun i a => term S w k ξ a u (g i)) h
    (fun C _ => ⟨0, fun a _ => by simp [term, summable_zero]⟩) (fun c x _ y _ a b C hC => by
      obtain ⟨A, a⟩ := a C hC
      obtain ⟨B, b⟩ := b C hC
      refine ⟨‖c‖ * A + B, fun z hz => ?_⟩
      have s := ((a z hz).1.mul_left ‖c‖).add (b z hz).1
      have l : ∀ i, ‖term S w k (c • x + y) z u (g i)‖ ≤ ‖c‖ * ‖term S w k x z u (g i)‖ + ‖term S w k y z u (g i)‖ :=
        fun i => by rw [term_lin, ← norm_mul]; exact norm_add_le _ _
      have s' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l s
      refine ⟨s', (s'.tsum_le_tsum l s).trans ?_⟩
      rw [((a z hz).1.mul_left ‖c‖).tsum_add (b z hz).1, tsum_mul_left]
      exact add_le_add (mul_le_mul_of_nonneg_left (a z hz).2 (norm_nonneg _)) (b z hz).2) hξ
theorem tsum_lin {ι : Type} (g : ι → GL (Fin n) K) {u} (c : ℂ) {ξ ξ'} (h : Bd fun i a => term S w k ξ a u (g i))
    (h' : Bd fun i a => term S w k ξ' a u (g i)) (a) : ∑' i, term S w k (c • ξ + ξ') a u (g i) =
      c * ∑' i, term S w k ξ a u (g i) + ∑' i, term S w k ξ' a u (g i) := by
  simp only [term_lin]
  rw [((h.sm a).of_norm.mul_left c).tsum_add (h'.sm a).of_norm, tsum_mul_left]
section cos
variable {m : ℕ} {Rep : (Fin (m + 1) → K) → Set (GL (Fin (m + 1)) K)}
theorem exists_cosEquiv (hR : IsReps Rep) (r) :
    ∃ e : Rep r ≃ Cos m K r, ∀ a, ∃ δ, UniT δ ∧ (e a).1.out = δ * a.1 := by
  have he : SymplecticTransfer.eA (m + 1) K = ee m K := SymplecticTransfer.eA_succ_eq_single_last m
  let f : Rep r → Cos m K r := fun a => ⟨Quotient.mk _ a.1, by
    obtain ⟨δ, hδ, e⟩ := CellEstimates.MirabolicSeriesAndConstantTerms.out_mk a.1
    rw [e, CellEstimates.MirabolicSeriesAndConstantTerms.lastBasisRow_vecMul_unipotent_mul hδ, ← he]; exact (hR r).1 _ a.2⟩
  refine ⟨Equiv.ofBijective f ⟨fun a b h => ?_, fun y => ?_⟩, fun a =>
    (CellEstimates.MirabolicSeriesAndConstantTerms.out_mk a.1).imp fun _ h => ⟨SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.1 h.1, h.2⟩⟩
  · have h' := QuotientGroup.rightRel_apply.1 (Quotient.exact (congrArg Subtype.val h))
    obtain ⟨c, -, hc⟩ := (hR r).2 b.1 ((hR r).1 _ b.2)
    exact Subtype.ext ((hc a.1 ⟨a.2, _, SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.1 h', by rw [inv_mul_cancel_right]⟩).trans
      (hc b.1 ⟨b.2, _, SymplecticTransfer.UniT.one, by simp⟩).symm)
  · obtain ⟨a, ⟨ha, ν, hν, e⟩, -⟩ := (hR r).2 y.1.out (by rw [he]; exact y.2)
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    rw [← Quotient.out_eq y.1]
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 (SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.2 ?_))
    rwa [e, mul_inv_cancel_right]
theorem tsum_cos {Z : Type} [AddCommMonoid Z] [TopologicalSpace Z] (hR : IsReps Rep) (r)
    {T : GL (Fin (m + 1)) K → Z} (hT : ∀ ν, UniT ν → ∀ a, T (ν * a) = T a) :
    ∑' y : Cos m K r, T y.1.out = ∑' a : Rep r, T a ∧
      ((Summable fun y : Cos m K r => T y.1.out) ↔ Summable fun a : Rep r => T a) := by
  obtain ⟨e, he⟩ := exists_cosEquiv hR r
  have : (fun y : Cos m K r => T y.1.out) ∘ e = fun a : Rep r => T a := funext fun a => by
    obtain ⟨δ, h, e'⟩ := he a
    simp only [Function.comp, e', hT δ h]
  rw [← this, e.summable_iff]
  exact ⟨(e.tsum_eq _).symm, Iff.rfl⟩
theorem tsum_mul (hR : IsReps Rep) {r r'} (γ : GL (Fin (m + 1)) K) (h : r ᵥ* γ.val = r')
    {T : GL (Fin (m + 1)) K → ℂ} (hT : ∀ ν, UniT ν → ∀ a, T (ν * a) = T a) :
    ∑' a : Rep r', T a = ∑' a : Rep r, T (a * γ) := by
  rw [← (tsum_cos hR r' hT).1, ← (tsum_cos hR r (T := fun a => T (a * γ)) fun ν h a => by
    rw [mul_assoc, hT ν h]).1, ← (CellEstimates.MirabolicSeriesAndConstantTerms.cosMul γ h).tsum_eq]
  refine tsum_congr fun y => ?_
  obtain ⟨δ, hδ, e⟩ := CellEstimates.MirabolicSeriesAndConstantTerms.cosMul_out γ h y
  rw [e, hT δ (SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.1 hδ)]
end cos
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth IsNormalizedSphericalGL IntegralGLSubgroup IsRightInvariantSpace UniT supA)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ}
open AutomorphicRepresentationsGL (rationalToAdelicGL₄)
open CellEstimates.MirabolicSeriesAndConstantTerms (Cos NN RationalUnitriangularSubgroup ee IsQuot IsPsi glAlgebraMap unipotentGenericCharacter)
variable (K) in
@[reducible] def adeleAlgebra₂ : Algebra K (AdeleRingProduct K) := (φK K).toAlgebra
attribute [local instance] adeleAlgebra₂
theorem exists_isQuot_adelic (n : ℕ) [MeasurableSpace (GL (Fin n) (AdeleRingProduct K))] [BorelSpace (GL (Fin n) (AdeleRingProduct K))] :
    ∃ ν D, IsQuot n K (AdeleRingProduct K) ν D := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨ω, w1, w2, w3⟩ := (LocalHarmonicAnalysis.FlathNumberField.adK χ).uni_red (ι := Fin n)
  have cl : IsClosed (NN n (AdeleRingProduct K) : Set (GL (Fin n) (AdeleRingProduct K))) := by
    rw [show (NN n (AdeleRingProduct K) : Set (GL (Fin n) (AdeleRingProduct K))) = {u | UniT u} from Set.ext fun _ => SymplecticTransfer.mem_unipotentGroup_iff_unitriangular]
    simp only [UniT, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (SymplecticTransfer.gl_entry_cont a b) continuous_const
  have := cl.locallyCompactSpace
  have : Countable ((NN n K).map (glAlgebraMap (AdeleRingProduct K))) :=
    (Set.countable_range (glAlgebraMap (n := n) (F := K) (AdeleRingProduct K))).mono (by rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩) |>.to_subtype
  have : DiscreteTopology ((NN n K).map (glAlgebraMap (AdeleRingProduct K))) := SymplecticTransfer.disc_of_inter fun C hC =>
    ((LocalHarmonicAnalysis.FlathNumberField.rat_fin (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) hC).image (glAlgebraMap (AdeleRingProduct K))).subset (by
      rintro _ ⟨h, a, -, rfl⟩; exact ⟨a, h, rfl⟩)
  obtain ⟨ν, E, q⟩ := WhittakerFunctionals.exists_quotient_measure_of_cocompact (Γ := (NN n K).map (glAlgebraMap (AdeleRingProduct K))) (U := NN n (AdeleRingProduct K))
    (cl.isClosedEmbedding_subtypeVal.isCompact_preimage w1) fun u => by
      obtain ⟨γ, h⟩ := w3 u.1 (SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.1 u.2)
      have m : glAlgebraMap (AdeleRingProduct K) γ ∈ NN n (AdeleRingProduct K) := (mul_mem_cancel_right u.2).1 (SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.2 (w2 _ h))
      refine ⟨⟨_, m⟩, ⟨γ, SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.2 fun i j e => (φK K).injective ((SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.1 m i j e).trans ?_), rfl⟩, h⟩
      exact congrFun (congrFun (Matrix.map_one _ (map_zero (φK K)) (map_one _)).symm i) j
  have := q.1
  exact ⟨ν, E, inferInstance, q.isRight, q.2⟩
theorem toGLAdeles_mul₂ (a b : GL (Fin n) (AdeleRingProduct K)) : tG (a * b) = tG a * tG b :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])
theorem continuous_toGLAdeles₂ : Continuous (tG : GL (Fin n) (AdeleRingProduct K) → GLAdeles K n) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff.2 (continuous_id.congr fun x => (LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self x).symm)
theorem toGLAdeles_rational (γ : GL (Fin n) K) : tG (glAlgebraMap (AdeleRingProduct K) γ) = rationalToAdelicGL₄ K _ γ := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (rationalToAdelicGL₄ K _ γ), LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; rfl
def df (S : Finset (Pl K)) (a : GLAdeles K n) : ℝ := AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet a) * (semilocalDetNorm S a)⁻¹
theorem df_mul (a b : GLAdeles K n) : df S (a * b) = df S a * df S b := by
  simp only [df, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, semilocalDetNorm_mul, mul_inv]; ring
theorem df_rat (γ : GL (Fin n) K) : df S (rationalToAdelicGL₄ K _ γ) = dS S γ := by
  rw [df, AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, detNormOutside_eq_inv, one_mul]
theorem df_uni {u : GLAdeles K n} (h : UniT (jG u)) : df S u = 1 := by
  rw [df, dR_eq_one_of_unipotent h, show AutomorphicRepresentationsGL.adelicDet u = 1 from LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, h.det, map_one]), AutomorphicRepresentationsGL.ideleNorm_one₂]
  simp
variable {P : LocalFunctionSpaces S n} {χ : AddChar (AdeleRingProduct K) ℂ} {w : GLAdeles K n → ℂ} {k : ℝ → ℂ}
theorem finite_rightTranslate_image_of_isCompact (hP : LocFam P) {ξ} (hξ : ξ ∈ Pif P) {Ω} (hΩ : IsCompact Ω) : ((rt · ξ) '' Ω).Finite := by
  borelize (GLFiniteAdeles K n)
  have := isCompact_iff_compactSpace.1 hΩ
  rw [Set.image_eq_range]
  exact ((SymplecticTransfer.GeometricLemmaDoubleCoset.isLocallyConstant_rt_of_fSmooth (fsmooth_Pif hP hξ)).comp_continuous continuous_subtype_val).range_finite
theorem eventually_rightTranslate_eq (hP : LocFam P) {ξ} (hξ : ξ ∈ Pif P) {T : Type} [TopologicalSpace T] {a : T → GLFiniteAdeles K n}
    (ha : Continuous a) (t) : ∀ᶠ s in 𝓝 t, rt (a s) ξ = rt (a t) ξ := by
  borelize (GLFiniteAdeles K n)
  exact ((SymplecticTransfer.GeometricLemmaDoubleCoset.isLocallyConstant_rt_of_fSmooth (fsmooth_Pif hP hξ)).comp_continuous ha).eventually_eq t
theorem coeff_one_eq_zero_of_tsum_eq_zero {m : ℕ} {P : LocalFunctionSpaces S (m + 1)} {w : GLAdeles K (m + 1) → ℂ} (hP : LocFam P) (h : SemilocalWhittakerData P χ w) {Rep}
    (hR : IsReps Rep) {u} (hB : ∀ ξ ∈ Pif P, Bd fun (γ : Rep (SymplecticTransfer.eA (m + 1) K)) a => term S w k ξ a u γ)
    {ξ} (hξ : ξ ∈ Pif P)
    (h0 : ∀ a, UniT (jG a) → ∑' γ : Rep (SymplecticTransfer.eA (m + 1) K), term S w k (rt a.2 ξ) a u γ = 0) :
    w 1 * k u * ξ 1 = 0 := by
  borelize (GL (Fin (m + 1)) (AdeleRingProduct K))
  obtain ⟨ν, D, hQ⟩ := exists_isQuot_adelic (K := K) (m + 1)
  let V : GL (Fin (m + 1)) (AdeleRingProduct K) → ℂ := fun g => w (tG g) * (df S (tG g) ^ (1 + (m + 1 : ℕ) / 2 : ℝ) : ℝ) *
    k (u * df S (tG g)) * ξ (tG g).2
  have un : ∀ υ ∈ NN (m + 1) (AdeleRingProduct K), UniT (jG (tG υ)) := fun υ hυ => by
    rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; exact SymplecticTransfer.mem_unipotentGroup_iff_unitriangular.1 hυ
  have e : ∀ γ, ∀ υ : NN (m + 1) (AdeleRingProduct K), V (glAlgebraMap (AdeleRingProduct K) γ * υ.1) = term S w k (rt (tG υ.1).2 ξ) (tG υ.1) u γ := fun γ υ => by
    simp only [V, term, toGLAdeles_mul₂, toGLAdeles_rational, df_mul, df_uni (un _ υ.2), mul_one, df_rat, rightTranslate_apply₂, Prod.snd_mul]
  have he : SymplecticTransfer.eA (m + 1) K = ee m K := SymplecticTransfer.eA_succ_eq_single_last m
  rw [he] at hB h0
  have rP := fun g => rInv_Pif_of_locFam hP g ξ hξ
  have tn := fun g a => tsum_cos hR (ee m K) (T := fun γ => ‖term S w k (rt g ξ) a u γ‖)
    fun ν hν γ => by rw [term_N hP h (rP g) a u hν]
  have ct : Continuous fun υ : NN (m + 1) (AdeleRingProduct K) => tG υ.1 := continuous_toGLAdeles₂.comp continuous_subtype_val
  have := CellEstimates.MirabolicSeriesAndConstantTerms.lemma51coef K (AdeleRingProduct K) χ ⟨fun z => one_ne_zero (h.ps.nd 1 (by simp [z])), h.ps.cont, h.ps.nrm, h.ps.rat⟩
    m ν D hQ V (fun υ hυ a => ?_) (fun a => ?_) (fun υ => ?_) ?_
  · rw [show (fun υ : NN (m + 1) (AdeleRingProduct K) => (∑' y : Cos m K (ee m K), V (glAlgebraMap (AdeleRingProduct K) y.1.out * υ.1)) * (unipotentGenericCharacter χ υ.1)⁻¹) = fun _ => 0
      from funext fun υ => by
        rw [tsum_congr fun y : Cos m K (ee m K) => e y.1.out υ, (tsum_cos hR _ fun ν hν γ => term_N hP h (rP _) _ u hν γ).1, h0 _ (un _ υ.2), zero_mul]] at this
    have o : tG (1 : GL (Fin (m + 1)) (AdeleRingProduct K)) = 1 := by rw [← map_one jG, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
    simp only [V, o, df_uni (u := 1) (by rw [map_one]; exact SymplecticTransfer.UniT.one), integral_zero, Real.one_rpow, mul_one,
      Complex.ofReal_one, Prod.snd_one] at this
    exact this.symm
  · have := whittaker_mul_local_unipotent_mul hP h hξ (un υ hυ) (tG a) (tG a).2
    rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self] at this
    simp only [V, toGLAdeles_mul₂, df_mul, df_uni (un υ hυ), one_mul, SymplecticTransfer.unipotentCharacter_eq_superdiagonalSum, Prod.snd_mul]
    linear_combination ((df S (tG a) ^ (1 + (m + 1 : ℕ) / 2 : ℝ) : ℝ) * k (u * df S (tG a))) * this
  · simp only [e]
    exact CellEstimates.MirabolicSeriesAndConstantTerms.cont_lc (f := fun υ : NN (m + 1) (AdeleRingProduct K) => fun ξ => term S w k ξ (tG υ.1) u a)
      (fun ξ => (term_cont h.w_cont ξ u a).comp ct) (eventually_rightTranslate_eq hP hξ ct.snd)
  · exact ((tn _ _).2.2 ((hB _ (rP _)).sm _)).congr fun y => congrArg norm (e _ υ).symm
  · obtain ⟨C, hC, hD⟩ := hQ.2.2.2.2
    have f := finite_rightTranslate_image_of_isCompact hP hξ (hC.image ct.snd)
    choose! B hB' using fun ξ hξ => hB ξ hξ _ (hC.image ct)
    obtain ⟨b, hb⟩ := (f.image B).bddAbove
    refine ⟨b, fun υ hυ => ?_⟩
    rw [tsum_congr fun y : Cos m K (ee m K) => congrArg norm (e y.1.out υ), (tn _ _).1]
    exact (hB' _ (rP _) _ ⟨υ, hD hυ, rfl⟩).2.trans (hb ⟨_, ⟨_, ⟨υ, hD hυ, rfl⟩, rfl⟩, rfl⟩)
theorem whittakerCoefficientFormula_holds_aux : WhittakerCoefficientFormula := fun K _ _ S n P hn hP χ w Rep 𝔛 k h hR hs hk H => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ξ, hξ, h1⟩ := exists_one hP
  have hB := bd_span (fun γ : Rep (SymplecticTransfer.eA (m + 1) K) => γ.1) 1 fun ξ hξ => (H ξ hξ).1.bd fun _ => term_cont h.w_cont _ _ _
  have z : ∀ ξ ∈ Submodule.span ℂ 𝔛, ∀ a, ∑' γ : Rep (SymplecticTransfer.eA (m + 1) K), term S w k ξ a 1 γ = 0 := fun ξ hξ a =>
    span_ind (p := fun ξ => ∑' γ : Rep (SymplecticTransfer.eA (m + 1) K), term S w k ξ a 1 γ = 0) (fun ξ hξ => (H ξ hξ).2 a)
      (by simp [term]) (fun c x hx y hy a b => by rw [tsum_lin _ c (hB x hx) (hB y hy), a, b]; simp) hξ
  rw [hs] at hB z
  simpa [hk, h1] using coeff_one_eq_zero_of_tsum_eq_zero hP h hR hB hξ fun a _ => z _ (rInv_Pif_of_locFam hP _ _ hξ) a
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth IsNormalizedSphericalGL IntegralGLSubgroup IsRightInvariantSpace UniT supA)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ}
open AutomorphicRepresentationsGL (rationalToAdelicGL₄)
section pb
variable {X E E' : Type} {h : X → ℝ} {s : Set X}
def PolyBoundedOn [Norm E] (h : X → ℝ) (s : Set X) (f : X → E) : Prop :=
  ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ a ∈ s, ‖f a‖ ≤ C * h a ^ A
theorem PolyBoundedOn.mono [Norm E] [Norm E'] {f : X → E} {g : X → E'} (b : PolyBoundedOn h s g) (l : ∀ a ∈ s, ‖f a‖ ≤ ‖g a‖) :
    PolyBoundedOn h s f := let ⟨C, A, c, b⟩ := b; ⟨C, A, c, fun a ha => (l a ha).trans (b a ha)⟩
theorem PolyBoundedOn.bdd [Norm E] {f : X → E} {B : ℝ} (l : ∀ a ∈ s, ‖f a‖ ≤ B) : PolyBoundedOn h s f :=
  ⟨|B|, 0, abs_nonneg _, fun a ha => by simpa using (l a ha).trans (le_abs_self B)⟩
theorem PolyBoundedOn.const [Norm E] (c : E) : PolyBoundedOn h s fun _ => c := .bdd fun _ _ => le_rfl
theorem PolyBoundedOn.le [Norm E] {f : X → E} (l : ∀ a ∈ s, ‖f a‖ ≤ h a) : PolyBoundedOn h s f :=
  ⟨1, 1, zero_le_one, fun a ha => by simpa using l a ha⟩
theorem PolyBoundedOn.norm [SeminormedAddCommGroup E] {f : X → E} (b : PolyBoundedOn h s f) : PolyBoundedOn h s fun a => ‖f a‖ :=
  b.mono fun _ _ => (norm_norm _).le
theorem PolyBoundedOn.comp [SeminormedAddGroup E] {Y : Type} {h' : Y → ℝ} {t : Set Y} {f : Y → E} (b : PolyBoundedOn h' t f) {g : X → Y}
    (m : ∀ a ∈ s, g a ∈ t) (b' : PolyBoundedOn h s fun a => h' (g a)) : PolyBoundedOn h s fun a => f (g a) := by
  obtain ⟨C, A, c, b⟩ := b
  obtain ⟨C', A', c', b'⟩ := b'
  refine ⟨C * C' ^ A, A' * A, by positivity, fun a ha => (b _ (m a ha)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) c
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (b' a ha) _
variable [SeminormedCommRing E] (h1 : ∀ a ∈ s, 1 ≤ h a)
include h1
theorem PolyBoundedOn.add {f g : X → E} (b : PolyBoundedOn h s f) (b' : PolyBoundedOn h s g) : PolyBoundedOn h s fun a => f a + g a := by
  obtain ⟨C, A, c, b⟩ := b
  obtain ⟨C', A', c', b'⟩ := b'
  refine ⟨C + C', A + A', by positivity, fun a ha => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((b a ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h1 a ha) (by omega)) c))
    ((b' a ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h1 a ha) (by omega)) c'))
theorem PolyBoundedOn.mul {f g : X → E} (b : PolyBoundedOn h s f) (b' : PolyBoundedOn h s g) : PolyBoundedOn h s fun a => f a * g a := by
  obtain ⟨C, A, c, b⟩ := b
  obtain ⟨C', A', c', b'⟩ := b'
  refine ⟨C * C', A + A', by positivity, fun a ha => (norm_mul_le _ _).trans ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (b a ha) (b' a ha) (norm_nonneg _) ((norm_nonneg _).trans (b a ha))
theorem PolyBoundedOn.sum {ι : Type} (t : Finset ι) {f : ι → X → E} (b : ∀ i ∈ t, PolyBoundedOn h s (f i)) :
    PolyBoundedOn h s fun a => ∑ i ∈ t, f i a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact .const _
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (b i (by simp)).add h1 (ih fun j hj => b j (by simp [hj]))
theorem PolyBoundedOn.prod {ι : Type} (t : Finset ι) {f : ι → X → E} (b : ∀ i ∈ t, PolyBoundedOn h s (f i)) :
    PolyBoundedOn h s fun a => ∏ i ∈ t, f i a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact .const _
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (b i (by simp)).mul h1 (ih fun j hj => b j (by simp [hj]))
end pb
theorem rpow_ceil {b : ℝ} (h : 1 ≤ b) (t : ℝ) : b ^ t ≤ b ^ ⌈t⌉₊ := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil t)
theorem hI_ge (a : GLAdeles K n) : 1 ≤ hI a := by
  have : 0 ≤ nI a := norm_nonneg _
  have : 0 ≤ nI a⁻¹ := norm_nonneg _
  unfold hI; linarith
theorem archimedeanNorm_le_archimedeanHeight (a : GLAdeles K n) : nI a ≤ hI a := by
  have : 0 ≤ nI a⁻¹ := norm_nonneg _
  unfold hI; linarith
theorem hI_inv (a : GLAdeles K n) : hI a⁻¹ = hI a := by rw [hI, hI, inv_inv]; ring
variable {Ω : Set (GLFiniteAdeles K n)}
theorem PolyBoundedOn.inv {E : Type} [SeminormedAddGroup E] {f : GLAdeles K n → E} (b : PolyBoundedOn hI {a | a.2 ∈ Ω⁻¹} f) :
    PolyBoundedOn hI {a | a.2 ∈ Ω} fun a => f a⁻¹ :=
  b.comp (fun a ha => Set.inv_mem_inv.2 ha) (.le fun a _ => by
    rw [hI_inv, Real.norm_of_nonneg (zero_le_one.trans (hI_ge a))])
theorem ent_le (a : GLAdeles K n) (i j) : ‖((jG a).val i j).1‖ ≤ hI a :=
  ((norm_le_pi_norm (fun j => ((jG a).val i j).1) j).trans
    (norm_le_pi_norm (fun i j => ((jG a).val i j).1) i)).trans (archimedeanNorm_le_archimedeanHeight a)
theorem polyBoundedOn_semilocalMatrix_entry (hΩ : IsCompact Ω) (i j) : PolyBoundedOn hI {a : GLAdeles K n | a.2 ∈ Ω} fun a => (gR S a).val i j := by
  obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn (f := fun g (v : S) => AutomorphicRepresentationsGL.ev v.1 (g.val i j))
    (continuous_pi fun v => (AutomorphicRepresentationsGL.ev_cont v.1).comp (SymplecticTransfer.gl_entry_cont i j)).continuousOn
  refine (PolyBoundedOn.add (fun a _ => hI_ge a) (PolyBoundedOn.le fun a _ => ent_le a i j).norm
    (PolyBoundedOn.bdd (f := fun (a : GLAdeles K n) (v : S) => AutomorphicRepresentationsGL.ev v.1 (a.2.val i j)) fun a ha => hB _ ha).norm).mono fun a _ => ?_
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_abs_self _)
theorem PB_dR_of_isCompact (hΩ : IsCompact Ω) : PolyBoundedOn hI {a : GLAdeles K n | a.2 ∈ Ω} (semilocalDetNorm S) := by
  have g : ∀ a ∈ {a : GLAdeles K n | a.2 ∈ Ω}, 1 ≤ hI a := fun a _ => hI_ge a
  have d : PolyBoundedOn hI {a : GLAdeles K n | a.2 ∈ Ω} fun a => (gR S a).val.det := by
    simp only [det_apply']
    exact .sum g _ fun σ _ => (PolyBoundedOn.const _).mul g (.prod g _ fun i _ => polyBoundedOn_semilocalMatrix_entry hΩ _ _)
  unfold semilocalDetNorm SemilocalNorm
  simp only [sq]
  have c : ∀ w, PolyBoundedOn hI {a : GLAdeles K n | a.2 ∈ Ω} fun a => ‖(gR S a).val.det.1.2 w‖ := fun w => d.mono fun a _ =>
    (norm_norm _).le.trans ((norm_le_pi_norm _ w).trans ((norm_snd_le _).trans (norm_fst_le _)))
  exact ((PolyBoundedOn.prod g _ fun w _ => d.mono fun a _ => (abs_abs _).le.trans
    ((norm_le_pi_norm (gR S a).val.det.1.1 w).trans ((norm_fst_le _).trans (norm_fst_le _)))).mul g
    (.prod g _ fun w _ => (c w).mul g (c w))).mul g (.prod g _ fun v _ => d.mono fun a _ =>
    (norm_norm _).le.trans ((norm_le_pi_norm _ v).trans (norm_snd_le _)))
variable {P : LocalFunctionSpaces S n} (H : SemilocalConverseData P)
def SemilocalConverseData.cs (ξ : GLFiniteAdeles K n → ℂ) (r : Fin n → K) (a : GLAdeles K n) (u : ℝ) : ℂ := ∑' γ : H.Rep r, term S H.w H.k ξ a u γ
theorem SemilocalConverseData.bd {ξ} (hξ : ξ ∈ Pif P) (r) {u} (hu : 0 < u) : Bd fun (γ : H.Rep r) a => term S H.w H.k ξ a u γ :=
  bd_span (fun γ : H.Rep r => γ.1) u (fun ξ hξ => (H.conv ξ hξ r u hu).bd fun _ => term_cont H.semilocalWhittakerData₂.w_cont _ _ _)
    ξ (H.span ▸ hξ)
theorem SemilocalConverseData.cs_lin (c : ℂ) {ξ ξ'} (hξ : ξ ∈ Pif P) (hξ' : ξ' ∈ Pif P) (r a) {u} (hu : 0 < u) :
    H.cs (c • ξ + ξ') r a u = c * H.cs ξ r a u + H.cs ξ' r a u := tsum_lin _ c (H.bd hξ r hu) (H.bd hξ' r hu) a
abbrev T3 (K : Type) [Field K] [NumberField K] (n : ℕ) := (Fin n → AdeleRingProduct K) × GLAdeles K n × ℝ
def b3 (p : T3 K n) : ℝ := ‖fun i => (p.1 i).1‖ + hI p.2.1 + p.2.2 + p.2.2⁻¹
def s3 (Ω : Set (GLFiniteAdeles K n)) : Set (T3 K n) := {p | p.2.1.2 ∈ Ω ∧ 0 < p.2.2}
theorem b3_ge : ∀ p ∈ s3 Ω, 1 ≤ b3 p := fun p hp => by
  have := hI_ge p.2.1
  have := hp.2
  have := inv_pos.2 hp.2
  have := norm_nonneg fun i => (p.1 i).1
  unfold b3; linarith
theorem SemilocalConverseData.ext' {ξ} (hξ : ξ ∈ Pif P) (hΩ : IsCompact Ω) : ∃ C : T3 K n → ℂ, ContinuousOn C (s3 Ω) ∧
    (∀ q, DependsOnSemilocalPart S fun x => C (x, q)) ∧ (∀ r a u, r ≠ 0 → a.2 ∈ Ω → 0 < u → C (fun i => φK K (r i), a, u) = H.cs ξ r a u) ∧
    PolyBoundedOn b3 (s3 Ω) C := by
  rw [← H.span] at hξ
  refine span_ind (p := fun ξ => ∃ C : T3 K n → ℂ, ContinuousOn C (s3 Ω) ∧ (∀ q, DependsOnSemilocalPart S fun x => C (x, q)) ∧
    (∀ r a u, r ≠ 0 → a.2 ∈ Ω → 0 < u → C (fun i => φK K (r i), a, u) = H.cs ξ r a u) ∧ PolyBoundedOn b3 (s3 Ω) C)
    (fun ξ hξ => ?_) ⟨0, continuousOn_const, fun _ _ _ _ => rfl, by simp [SemilocalConverseData.cs, term], .const _⟩ ?_ hξ
  · obtain ⟨Cf, C, M, a, b, c, d⟩ := H.ext ξ hξ Ω hΩ
    refine ⟨_, a, fun q x x' e => by simp only [b x x' fun i => eqR_iff.2 (e i)], c, |C|, ⌈M⌉₊, abs_nonneg _,
      fun p hp => (d _ _ _ hp.1 hp.2).trans ?_⟩
    exact mul_le_mul (le_abs_self C) (rpow_ceil (b3_ge p hp) M)
      (Real.rpow_nonneg (zero_le_one.trans (b3_ge p hp)) _) (abs_nonneg _)
  · rintro c x hx y hy ⟨C, a1, a2, a3, a4⟩ ⟨C', b1, b2, b3, b4⟩
    rw [H.span] at hx hy
    exact ⟨fun p => c * C p + C' p, (continuousOn_const.mul a1).add b1,
      fun q z z' e => by simp only [show C (z, q) = C (z', q) from a2 q z z' e, show C' (z, q) = C' (z', q) from b2 q z z' e],
      fun r a u h1 h2 h3 => by rw [H.cs_lin c hx hy r a h3, ← a3 r a u h1 h2 h3, ← b3 r a u h1 h2 h3],
      ((PolyBoundedOn.const c).mul b3_ge a4).add b3_ge b4⟩
def SemilocalConverseData.Ch (ξ : GLFiniteAdeles K n → ℂ) (a : GLAdeles K n) (u : ℝ) (f : (Fin n → AdeleRingProduct K) → ℂ) : Prop :=
  Continuous f ∧ DependsOnSemilocalPart S f ∧ ∀ r : Fin n → K, r ≠ 0 → f (fun i => φK K (r i)) = H.cs ξ r a u
def SemilocalConverseData.ContinuousSeriesExtension (ξ : GLFiniteAdeles K n → ℂ) (a : GLAdeles K n) (u : ℝ) : (Fin n → AdeleRingProduct K) → ℂ := Classical.epsilon (H.Ch ξ a u)
theorem SemilocalConverseData.CC_of (hn : 1 ≤ n) {ξ a u f} (h : H.Ch ξ a u f) : H.ContinuousSeriesExtension ξ a u = f :=
  have h' : H.Ch ξ a u (H.ContinuousSeriesExtension ξ a u) := Classical.epsilon_spec ⟨f, h⟩
  uniq hn h'.1 h.1 h'.2.1 h.2.1 fun r hr => (h'.2.2 r hr).trans (h.2.2 r hr).symm
theorem SemilocalConverseData.CC_ext (hn : 1 ≤ n) {ξ} (hξ : ξ ∈ Pif P) (hΩ : IsCompact Ω) :
    ContinuousOn (fun p : T3 K n => H.ContinuousSeriesExtension ξ p.2.1 p.2.2 p.1) (s3 Ω) ∧
    PolyBoundedOn b3 (s3 Ω) (fun p : T3 K n => H.ContinuousSeriesExtension ξ p.2.1 p.2.2 p.1) ∧ ∀ a u, a.2 ∈ Ω → 0 < u → H.Ch ξ a u (H.ContinuousSeriesExtension ξ a u) := by
  obtain ⟨C, a1, a2, a3, a4⟩ := H.ext' hξ hΩ
  have c : ∀ a u, a.2 ∈ Ω → 0 < u → H.Ch ξ a u fun x => C (x, a, u) := fun a u ha hu =>
    ⟨a1.comp_continuous (by fun_prop) fun _ => ⟨ha, hu⟩, a2 _, fun r hr => a3 r a u hr ha hu⟩
  have e : ∀ p ∈ s3 Ω, H.ContinuousSeriesExtension ξ p.2.1 p.2.2 p.1 = C p := fun p hp => by rw [H.CC_of hn (c _ _ hp.1 hp.2)]
  exact ⟨a1.congr e, a4.mono fun p hp => by rw [e p hp], fun a u ha hu => Classical.epsilon_spec ⟨_, c a u ha hu⟩⟩
theorem SemilocalConverseData.CC_spec (hn : 1 ≤ n) {ξ} (hξ : ξ ∈ Pif P) (a) {u} (hu : 0 < u) : H.Ch ξ a u (H.ContinuousSeriesExtension ξ a u) :=
  (H.CC_ext hn hξ isCompact_singleton).2.2 a u rfl hu
theorem SemilocalConverseData.CC_cont (hn : 1 ≤ n) {ξ} (hξ : ξ ∈ Pif P) {T : Type} [TopologicalSpace T] {x : T → Fin n → AdeleRingProduct K}
    {a : T → GLAdeles K n} {u : T → ℝ} (cx : Continuous x) (ca : Continuous a) (cu : Continuous u) (hu : ∀ t, 0 < u t) :
    Continuous fun t => H.ContinuousSeriesExtension ξ (a t) (u t) (x t) := continuous_iff_continuousAt.2 fun t => by
  obtain ⟨Ω, hΩ, m⟩ := exists_compact_mem_nhds (a t).2
  refine ContinuousOn.continuousAt (s := {t | (a t).2 ∈ Ω}) ?_ (ca.snd.continuousAt.preimage_mem_nhds m)
  exact (H.CC_ext hn hξ hΩ).1.comp (f := fun t => ((x t, a t, u t) : T3 K n))
    (cx.prodMk (ca.prodMk cu)).continuousOn fun t ht => ⟨ht, hu t⟩
theorem SemilocalConverseData.CC_lin (hn : 1 ≤ n) (c : ℂ) {ξ ξ'} (hξ : ξ ∈ Pif P) (hξ' : ξ' ∈ Pif P) (a) {u} (hu : 0 < u) :
    H.ContinuousSeriesExtension (c • ξ + ξ') a u = fun x => c * H.ContinuousSeriesExtension ξ a u x + H.ContinuousSeriesExtension ξ' a u x := by
  obtain ⟨a1, a2, a3⟩ := H.CC_spec hn hξ a hu
  obtain ⟨b1, b2, b3⟩ := H.CC_spec hn hξ' a hu
  exact H.CC_of hn ⟨by fun_prop, fun x x' e => by simp only [a2 x x' e, b2 x x' e],
    fun r hr => by simp only [a3 r hr, b3 r hr, H.cs_lin c hξ hξ' r a hu]⟩
theorem SemilocalConverseData.whittakerSeries_mul_right_of_mem (ξ) (a : GLAdeles K n) (u) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S n) : H.ContinuousSeriesExtension ξ (a * (1, h)) u = H.ContinuousSeriesExtension ξ a u := by
  unfold SemilocalConverseData.ContinuousSeriesExtension SemilocalConverseData.Ch SemilocalConverseData.cs term
  simp only [← mul_assoc _ a, H.semilocalWhittakerData₂.w_R h hh]
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth IsNormalizedSphericalGL IntegralGLSubgroup IsRightInvariantSpace UniT supA)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ}
open AutomorphicRepresentationsGL (rationalToAdelicGL₄)
variable {m : ℕ} {P : LocalFunctionSpaces S (m + 1)} (H : SemilocalConverseData P) (hP : LocFam P)
theorem ρ_vec {x x' : Fin n → AdeleRingProduct K} {M M' : Matrix (Fin n) (Fin n) (AdeleRingProduct K)} (h : ∀ i, ρS S (x i) = ρS S (x' i))
    (h' : M.map (ρS S) = M'.map (ρS S)) (i) : ρS S ((x ᵥ* M) i) = ρS S ((x' ᵥ* M') i) := by
  rw [RingHom.map_vecMul, RingHom.map_vecMul, h', show ρS S ∘ x = ρS S ∘ x' from funext h]
def xa (a : GLAdeles K n) : Fin n → AdeleRingProduct K := SymplecticTransfer.eA n (AdeleRingProduct K) ᵥ* (jG a⁻¹).val
theorem xa_cont : Continuous (xa : GLAdeles K n → _) :=
  continuous_const.matrix_vecMul (Units.continuous_val.comp (continuous_adelicMatrix.comp continuous_inv))
theorem xa_eq (a : GLAdeles K (m + 1)) (i) : xa a i = (jG a⁻¹).val (Fin.last m) i := by
  rw [xa, SymplecticTransfer.eA_succ_eq_single_last, Matrix.single_one_vecMul]; rfl
theorem xa_uni {a : GLAdeles K (m + 1)} (h : UniT (jG a)) : xa a = fun i => φK K (SymplecticTransfer.eA (m + 1) K i) := funext fun i => by
  rw [xa_eq, map_inv, h.inv _ _ (Fin.le_last i), SymplecticTransfer.eA_succ_eq_single_last, one_apply, Pi.single_apply]
  by_cases e : i = Fin.last m
  · simp [e]
  · simp [e, Ne.symm e]
def SemilocalConverseData.Psi (u : ℝ) (ξ : GLFiniteAdeles K (m + 1) → ℂ) (a : GLAdeles K (m + 1)) : ℂ :=
  (semilocalDetNorm S a⁻¹ ^ (1 + (m + 1 : ℕ) / 2 : ℝ) : ℝ) * H.ContinuousSeriesExtension (rt a.2 ξ) a (u * semilocalDetNorm S a⁻¹) (xa a)
include hP
theorem SemilocalConverseData.e51 {ξ} (hξ : ξ ∈ Pif P) (a) {u} (hu : 0 < u) (γ : GL (Fin (m + 1)) K) : H.ContinuousSeriesExtension ξ a u = fun x =>
    (dS S γ ^ (1 + (m + 1 : ℕ) / 2 : ℝ) : ℝ) * H.ContinuousSeriesExtension (rt (rationalToAdelicGL₄ K _ γ).2 ξ) (rationalToAdelicGL₄ K _ γ * a) (u * dS S γ)
      (x ᵥ* (jG (rationalToAdelicGL₄ K _ γ)⁻¹).val) := by
  obtain ⟨a1, a2, a3⟩ := H.CC_spec m.succ_pos (rInv_Pif_of_locFam hP (rationalToAdelicGL₄ K _ γ).2 _ hξ) (rationalToAdelicGL₄ K _ γ * a)
    (mul_pos hu (detNormOutside_pos γ))
  refine H.CC_of m.succ_pos ⟨continuous_const.mul (a1.comp (continuous_id.matrix_vecMul continuous_const)),
    fun x x' e => congrArg _ (a2 _ _ (ρ_vec e rfl)), fun r hr => ?_⟩
  have e : (r ᵥ* (γ⁻¹).val) ᵥ* γ.val = r := by simp [Matrix.vecMul_vecMul]
  have e' : (fun i => φK K (r i)) ᵥ* (jG (rationalToAdelicGL₄ K _ γ)⁻¹).val = fun i => φK K ((r ᵥ* (γ⁻¹).val) i) := funext fun i => by
    rw [← map_inv, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, RingHom.map_vecMul]; rfl
  beta_reduce
  rw [e', a3 _ (fun z => hr (by rw [← e, z, zero_vecMul])), SemilocalConverseData.cs, SemilocalConverseData.cs,
    tsum_mul H.hRep γ e fun ν hν => term_N hP H.semilocalWhittakerData₂ hξ a u hν, ← tsum_mul_left]
  exact tsum_congr fun δ => (term_mul _ _ _ _ _).symm
variable {u : ℝ} (hu : 0 < u) {ξ : GLFiniteAdeles K (m + 1) → ℂ} (hξ : ξ ∈ Pif P)
include hu hξ
theorem SemilocalConverseData.Psi_cont : Continuous (H.Psi u ξ) := by
  have d : Continuous fun a : GLAdeles K (m + 1) => semilocalDetNorm S a⁻¹ := continuous_semilocalDetNorm.comp continuous_inv
  refine (Complex.continuous_ofReal.comp (d.rpow_const fun a => .inl (absDet_dR_pos _).ne')).mul ?_
  have := CellEstimates.MirabolicSeriesAndConstantTerms.cont_lc (f := fun (a : GLAdeles K (m + 1)) (ξ : Pif P) => H.ContinuousSeriesExtension ξ.1 a (u * semilocalDetNorm S a⁻¹) (xa a))
    (p := fun a => ⟨rt a.2 ξ, rInv_Pif_of_locFam hP _ _ hξ⟩)
    (fun ξ => H.CC_cont m.succ_pos ξ.2 xa_cont continuous_id (continuous_const.mul d) fun _ => mul_pos hu (absDet_dR_pos _))
    fun t => (eventually_rightTranslate_eq hP hξ continuous_snd t).mono fun _ e => Subtype.ext e
  exact this
theorem SemilocalConverseData.Psi_rat (γ a) : H.Psi u ξ (rationalToAdelicGL₄ K _ γ * a) = H.Psi u ξ a := by
  have d : semilocalDetNorm S (rationalToAdelicGL₄ K _ γ * a)⁻¹ = semilocalDetNorm S a⁻¹ * dS S γ := by
    rw [_root_.mul_inv_rev, semilocalDetNorm_mul, detNormOutside_eq_inv, semilocalDetNorm_inv (rationalToAdelicGL₄ K _ γ)]
  have x : xa (rationalToAdelicGL₄ K _ γ * a) = xa a ᵥ* (jG (rationalToAdelicGL₄ K _ γ)⁻¹).val := by
    rw [xa, xa, _root_.mul_inv_rev, map_mul, Units.val_mul, vecMul_vecMul]
  rw [SemilocalConverseData.Psi, SemilocalConverseData.Psi, H.e51 hP (rInv_Pif_of_locFam hP a.2 _ hξ) a (mul_pos hu (absDet_dR_pos _)) γ, d, x, Prod.snd_mul, SymplecticTransfer.rightTranslate_mul₂,
    Real.mul_rpow (absDet_dR_pos _).le (detNormOutside_pos _).le, Complex.ofReal_mul, mul_assoc, mul_assoc u]
theorem SemilocalConverseData.psi_rightTranslate₂ {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom S (m + 1)) (a) : H.Psi u (rt h ξ) a = H.Psi u ξ (a * (1, h)) := by
  have g : gR S (a * (1, h))⁻¹ = gR S a⁻¹ := by
    rw [map_inv, map_inv, semilocalMatrix_congr (a := a * (1, h)) (b := a) (mul_one _) fun v hv => by
      rw [Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh v hv, mul_one]]
  have d : semilocalDetNorm S (a * (1, h))⁻¹ = semilocalDetNorm S a⁻¹ := by rw [semilocalDetNorm, semilocalDetNorm, g]
  rw [SemilocalConverseData.Psi, SemilocalConverseData.Psi, d, H.whittakerSeries_mul_right_of_mem _ _ _ hh, Prod.snd_mul, SymplecticTransfer.rightTranslate_mul₂]
  exact congrArg _ ((H.CC_spec m.succ_pos (rInv_Pif_of_locFam hP _ _ (rInv_Pif_of_locFam hP _ _ hξ)) a (mul_pos hu (absDet_dR_pos _))).2.1 _ _
    (ρ_vec (fun _ => rfl) (by rw [← semilocalMatrix_val, ← semilocalMatrix_val, g])))
theorem SemilocalConverseData.Psi_lin (c : ℂ) {ξ'} (hξ' : ξ' ∈ Pif P) (a) :
    H.Psi u (c • ξ + ξ') a = c * H.Psi u ξ a + H.Psi u ξ' a := by
  rw [SemilocalConverseData.Psi, SymplecticTransfer.rightTranslate_add, SymplecticTransfer.rightTranslate_smul, H.CC_lin m.succ_pos c (rInv_Pif_of_locFam hP _ _ hξ) (rInv_Pif_of_locFam hP _ _ hξ') a
    (mul_pos hu (absDet_dR_pos _)), SemilocalConverseData.Psi, SemilocalConverseData.Psi]
  ring
theorem SemilocalConverseData.Psi_uni {a} (h : UniT (jG a)) : H.Psi u ξ a = H.cs (rt a.2 ξ) (SymplecticTransfer.eA (m + 1) K) a u := by
  rw [SemilocalConverseData.Psi, semilocalDetNorm_inv, dR_eq_one_of_unipotent h, xa_uni h, inv_one, mul_one,
    (H.CC_spec m.succ_pos (rInv_Pif_of_locFam hP _ _ hξ) a hu).2.2 _ fun z => by
      simpa [SymplecticTransfer.eA] using congrFun z (Fin.last m)]
  simp
theorem SemilocalConverseData.Psi_mod : HasLocallyUniformModerateGrowth (H.Psi u ξ) := fun Ω hΩ => by
  have g : ∀ a ∈ {a : GLAdeles K (m + 1) | a.2 ∈ Ω}, 1 ≤ hI a := fun a _ => hI_ge a
  have d := (PB_dR_of_isCompact (S := S) hΩ.inv).inv
  have f := finite_rightTranslate_image_of_isCompact hP hξ hΩ
  have b : PolyBoundedOn hI {a : GLAdeles K (m + 1) | a.2 ∈ Ω} fun a => b3 ((xa a, a, u * semilocalDetNorm S a⁻¹) : T3 K (m + 1)) := by
    unfold b3
    refine (((PolyBoundedOn.le fun a _ => ?_).add g (.le fun a ha => ?_)).add g ((PolyBoundedOn.const u).mul g d)).add g ?_
    · rw [norm_norm, ← hI_inv]
      exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans (hI_ge _))).2 fun i => by
        rw [show ((xa a, a, u * semilocalDetNorm S a⁻¹) : T3 K (m + 1)).1 i = _ from xa_eq a i]; exact ent_le _ _ _
    · exact (Real.norm_of_nonneg (zero_le_one.trans (g a ha))).le
    · simp only [semilocalDetNorm_inv, mul_inv, inv_inv]
      exact (PolyBoundedOn.const _).mul g (PB_dR_of_isCompact hΩ)
  have c : PolyBoundedOn hI {a : GLAdeles K (m + 1) | a.2 ∈ Ω} fun a => H.ContinuousSeriesExtension (rt a.2 ξ) a (u * semilocalDetNorm S a⁻¹) (xa a) := by
    refine (PolyBoundedOn.sum g f.toFinset (f := fun η a => ‖H.ContinuousSeriesExtension η a (u * semilocalDetNorm S a⁻¹) (xa a)‖) fun η hη => ?_).mono fun a ha => ?_
    · obtain ⟨j, -, rfl⟩ := f.mem_toFinset.1 hη
      exact ((H.CC_ext m.succ_pos (rInv_Pif_of_locFam hP j _ hξ) hΩ).2.1.comp
        (g := fun a => ((xa a, a, u * semilocalDetNorm S a⁻¹) : T3 K (m + 1))) (fun a ha => ⟨ha, mul_pos hu (absDet_dR_pos _)⟩) b).norm
    · exact (Finset.single_le_sum (f := fun η => ‖H.ContinuousSeriesExtension η a (u * semilocalDetNorm S a⁻¹) (xa a)‖) (fun _ _ => norm_nonneg _)
        (f.mem_toFinset.2 ⟨a.2, ha, rfl⟩)).trans (le_abs_self _)
  have r : PolyBoundedOn hI {a : GLAdeles K (m + 1) | a.2 ∈ Ω} fun a => ((semilocalDetNorm S a⁻¹ ^ (1 + (m + 1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) := by
    refine (PolyBoundedOn.prod g (Finset.range ⌈(1 + (m + 1 : ℕ) / 2 : ℝ)⌉₊) fun _ _ => (PolyBoundedOn.const 1).add g d).mono fun a _ => ?_
    have p := absDet_dR_pos (S := S) a⁻¹
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Finset.prod_const, Finset.card_range,
      Real.norm_of_nonneg (by positivity)]
    exact (Real.rpow_le_rpow p.le (by linarith) (by positivity)).trans (rpow_ceil (by linarith) _)
  obtain ⟨C, A, -, h⟩ := r.mul g c
  exact ⟨C, A, fun a ha => by rw [Real.rpow_natCast]; exact h a ha⟩
omit hP hu hξ
theorem t51 : ExistsAutomorphicFamily := fun K _ _ S n P hn hP H => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, hu, hk⟩ := H.k_ne
  have z : ∀ a, H.Psi u 0 a = 0 := fun a => by simpa using H.Psi_lin hP hu (zero_mem _) 1 (zero_mem _) a
  let Ψ' : Pif P →ₗ[ℂ] (GLAdeles K (m + 1) → ℂ) :=
    { toFun := fun ξ => H.Psi u ξ.1
      map_add' := fun ξ ξ' => funext fun a => by simpa using H.Psi_lin hP hu ξ.2 1 ξ'.2 a
      map_smul' := fun c ξ => funext fun a => by simpa [z] using H.Psi_lin hP hu ξ.2 c (zero_mem _) a }
  obtain ⟨Ψ, hΨ⟩ := Ψ'.exists_extend
  have e : ∀ ξ ∈ Pif P, Ψ ξ = H.Psi u ξ := fun ξ hξ => LinearMap.congr_fun hΨ ⟨ξ, hξ⟩
  refine ⟨Ψ, fun ξ hξ => ?_, ?_⟩
  · rw [e ξ hξ]
    refine ⟨H.Psi_cont hP hu hξ, H.Psi_mod hP hu hξ, H.Psi_rat hP hu hξ, fun h hh => ?_⟩
    rw [e _ (rInv_Pif_of_locFam hP h ξ hξ)]
    exact funext (H.psi_rightTranslate₂ hP hu hξ hh)
  · obtain ⟨ξ, hξ, h1⟩ := exists_one hP
    refine ⟨ξ, hξ, fun hz => mul_ne_zero (mul_ne_zero H.w_one hk) h1
      (coeff_one_eq_zero_of_tsum_eq_zero hP H.semilocalWhittakerData₂ H.hRep (fun ξ hξ => H.bd hξ _ hu) hξ fun a ha => ?_)⟩
    rw [e ξ hξ] at hz
    exact (H.Psi_uni hP hu hξ ha).symm.trans (congrFun hz a)
theorem whittakerCoefficientFormula_holds : WhittakerCoefficientFormula := whittakerCoefficientFormula_holds_aux
end UnitaryConverseTheorem
end
end
