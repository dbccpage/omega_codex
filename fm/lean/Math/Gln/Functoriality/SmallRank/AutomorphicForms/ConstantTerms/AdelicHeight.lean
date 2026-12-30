import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
open SymplecticTransfer
namespace ConstantTermBlocks.SymplecticTransfer
open ConstantTermBlocks
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
def rrW (w : InfinitePlace F) : RR F S0 →+* ℝ := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
def evalFinitePlaceHom (v : S0) : RR F S0 →+* Fv F v.1 :=
  (Pi.evalRingHom (fun v : S0 => Fv F v.1) v).comp (RingHom.snd _ _)
theorem continuous_evalInfinitePlace (w) : Continuous (rrW (F := F) (S0 := S0) w) := (continuous_apply w).comp continuous_fst
theorem continuous_evalFinitePlaceHom (v) : Continuous (evalFinitePlaceHom (F := F) (S0 := S0) v) := (continuous_apply v).comp continuous_snd
variable [Nonempty ι]
theorem height_mul_comparable_of_isCompact {K : Set (AdelicGL F S0 ι)} (hK : IsCompact K) :
    ∃ C, 0 < C ∧ ∀ u ∈ K, ∀ g, adelicHeightGL (u * g) ≤ C * adelicHeightGL g ∧ adelicHeightGL g ≤ C * adelicHeightGL (u * g) := by
  obtain ⟨C, hC, h⟩ : ∃ C, 0 < C ∧ ∀ u ∈ K, adelicHeightGL u ≤ C :=
    let ⟨C, h⟩ := adelicHeightGL_bounded_of_isCompact hK; ⟨max C 1, by positivity, fun u hu => le_max_of_le_left (h u hu)⟩
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) ^ Fintype.card (InfinitePlace F) := by positivity
  refine ⟨_, mul_pos hc hC, fun u hu g => ⟨(adelicHeightGL_mul_le u g).trans ?_, ?_⟩⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h u hu) (adelicHeightGL_pos g).le) hc.le
  · have := adelicHeightGL_mul_le u⁻¹ (u * g)
    rw [inv_mul_cancel_left, adelicHeightGL_inv] at this
    refine this.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h u hu) (adelicHeightGL_pos _).le) hc.le
theorem ModGrowth.cmp {f : AdelicGL F S0 ι → ℂ} (hf : ModGrowth f) {K : Set (AdelicGL F S0 ι)} (hK : IsCompact K) :
    ∃ C A : ℝ, ∀ u ∈ K, ∀ g, ‖f (u * g)‖ ≤ C * adelicHeightGL g ^ A := by
  obtain ⟨C, A, h⟩ := hf
  obtain ⟨D, hD, e⟩ := height_mul_comparable_of_isCompact hK
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 1))
    (Real.rpow_pos_of_pos (adelicHeightGL_pos _) _)
  refine ⟨C * D ^ |A|, A, fun u hu g => (h _).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rcases le_total 0 A with hA | hA
  · rw [abs_of_nonneg hA, ← Real.mul_rpow hD.le (adelicHeightGL_pos _).le]
    exact Real.rpow_le_rpow (adelicHeightGL_pos _).le (e u hu g).1 hA
  · have := Real.rpow_le_rpow_of_nonpos (adelicHeightGL_pos g) (e u hu g).2 hA
    rw [Real.mul_rpow hD.le (adelicHeightGL_pos _).le] at this
    rw [abs_of_nonpos hA, Real.rpow_neg hD.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hD _),
      mul_comm]
    exact this
end ConstantTermBlocks.SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
open SymplecticTransfer
namespace ConstantTermBlocks.SymplecticTransfer
open ConstantTermBlocks
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem isEmbedding_val_semilocalGL : IsEmbedding (Units.val : GL ι (RR F S0) → Matrix ι ι (RR F S0)) := by
  letI : NormedRing (Matrix ι ι (RR F S0)) := Matrix.linftyOpNormedRing
  haveI : @CompleteSpace (Matrix ι ι (RR F S0)) PseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (ι → ι → RR F S0))
  exact Units.isOpenEmbedding_val.isEmbedding
def coR (g : Matrix ι ι (RR F S0)) : InfinitePlace F → ι → ι → ℝ := fun w i j => (g i j).1 w
def coS (g : Matrix ι ι (RR F S0)) : (v : S0) → ι → ι → Fv F v.1 := fun v i j => (g i j).2 v
theorem continuous_archimedeanCoords : Continuous (coR : Matrix ι ι (RR F S0) → _) := by
  refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_evalInfinitePlace w).comp (continuous_id.matrix_elem i j)
theorem continuous_finitePlaceCoords : Continuous (coS : Matrix ι ι (RR F S0) → _) := by
  refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_evalFinitePlaceHom w).comp (continuous_id.matrix_elem i j)
theorem exists_box {N : Set (GL ι (RR F S0))} (hN : N ∈ 𝓝 1) : ∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ 0 < m ∧
    ∀ g : GL ι (RR F S0), dist (coR g.val) (coR (1 : Matrix ι ι (RR F S0))) < ε →
      (∀ v, Cong v.1 m (coS g.val v)) → g ∈ N := by
  rw [isEmbedding_val_semilocalGL.nhds_eq_comap] at hN
  obtain ⟨M, hM, hMN⟩ := hN
  letI : PseudoMetricSpace (ι → RR F S0) := inferInstance
  obtain ⟨ε, hε, h⟩ := (Metric.mem_nhds_iff (α := ι → ι → RR F S0)).1 hM
  have : ∀ᶠ m : ℕ in atTop, ∀ v : S0, (qv v.1)⁻¹ ^ m < ε := eventually_all.2 fun v =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_residueCard_pos₂ v.1).le (inv_residueCard_lt_one₂ v.1)).eventually (gt_mem_nhds hε)
  obtain ⟨m, hm, hm0⟩ := (this.and (eventually_gt_atTop 0)).exists
  refine ⟨ε, m, hε, hm0, fun g h1 h2 => hMN (h ?_)⟩
  refine (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun j => max_lt
    ((dist_pi_lt_iff hε).2 fun w => ?_) ((dist_pi_lt_iff hε).2 fun v => ?_)
  · exact (dist_pi_lt_iff hε).1 ((dist_pi_lt_iff hε).1 ((dist_pi_lt_iff hε).1 h1 w) i) j
  · rw [dist_eq_norm]
    refine lt_of_eq_of_lt ?_ ((h2 v i j).trans_lt (hm v))
    congr 1
    change _ = (g.val i j).2 v - (1 : Matrix ι ι (Fv F v.1)) i j
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
def congruenceBox (m : ℕ) : Set ((v : S0) → ι → ι → Fv F v.1) := {x | ∀ v, Cong v.1 m (x v)}
theorem mem_congruenceBox_iff {m : ℕ} (hm : 0 < m) (g : GL ι (RR F S0)) : coS g.val ∈ congruenceBox m ↔
    ∀ v, GeneralLinearGroup.map (evalFinitePlaceHom v) g ∈ PrincipalCongruenceSubgroupGL v.1 ι m :=
  forall_congr' fun v => (mem_principalCongruenceSubgroupGL_pos (g := GeneralLinearGroup.map (evalFinitePlaceHom v) g) hm).symm
theorem isClopen_congruenceBox {m : ℕ} (hm : 0 < m) : IsClopen {g : GL ι (RR F S0) | coS g.val ∈ congruenceBox m} := by
  simp only [mem_congruenceBox_iff hm, Set.ofPred_forall]
  exact isClopen_iInter_of_finite fun v => IsClopen.preimage
    ⟨Subgroup.isClosed_of_isOpen _ (principalCongruenceSubgroupGL_open m), principalCongruenceSubgroupGL_open m⟩ (glMap_cont (continuous_evalFinitePlaceHom v))
theorem one_mem_congruenceBox {m : ℕ} (hm : 0 < m) : coS (1 : GL ι (RR F S0)).val ∈ congruenceBox m :=
  (mem_congruenceBox_iff hm 1).2 fun v => by rw [map_one]; exact one_mem _
def semilocalCongruenceSubgroup (m : ℕ) : Subgroup (GL ι (RR F S0)) :=
  (GeneralLinearGroup.map (RingHom.fst (InfinitePlace F → ℝ) ((v : S0) → Fv F v.1))).ker ⊓
      ⨅ v, (PrincipalCongruenceSubgroupGL v.1 ι m).comap (GeneralLinearGroup.map (evalFinitePlaceHom v))
theorem archimedeanCoords_congruenceSubgroup_mul {m : ℕ} {j : GL ι (RR F S0)} (hj : j ∈ semilocalCongruenceSubgroup m) (g) : coR (j * g).val = coR g.val := by
  have : GeneralLinearGroup.map (RingHom.fst (InfinitePlace F → ℝ) ((v : S0) → Fv F v.1)) (j * g) =
      GeneralLinearGroup.map (RingHom.fst (InfinitePlace F → ℝ) ((v : S0) → Fv F v.1)) g := by
    rw [map_mul, MonoidHom.mem_ker.1 hj.1, one_mul]
  funext w a c
  exact congrArg (fun x : GL ι (InfinitePlace F → ℝ) => x.val a c w) this
theorem congruenceSubgroup_mul_mem_congruenceBox_iff {m : ℕ} (hm : 0 < m) {j : GL ι (RR F S0)} (hj : j ∈ semilocalCongruenceSubgroup m) (g) :
    coS (j * g).val ∈ congruenceBox m ↔ coS g.val ∈ congruenceBox m := by
  rw [mem_congruenceBox_iff hm, mem_congruenceBox_iff hm]
  refine forall_congr' fun v => ?_
  rw [map_mul]
  exact Subgroup.mul_mem_cancel_left _ (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hj.2 v))
theorem semilocalCongruenceSubgroup_mem_nhdsWithin {m : ℕ} (hm : 0 < m) :
    ((semilocalCongruenceSubgroup m : Subgroup (GL ι (RR F S0))) : Set (GL ι (RR F S0))) ∈
    nhdsWithin 1 {h : GL ι (RR F S0) | h.val.map Prod.fst = 1} :=
  mem_nhdsWithin.2 ⟨_, (isClopen_congruenceBox hm).isOpen, one_mem_congruenceBox hm, fun g hg => ⟨Units.ext hg.2,
    Subgroup.mem_iInf.2 fun v => Subgroup.mem_comap.2 ((mem_congruenceBox_iff hm g).1 hg.1 v)⟩⟩
theorem exists_test {N : Set (GL ι (RR F S0))} (hN : N ∈ 𝓝 1) : ∃ ρ : GL ι (RR F S0) → ℝ,
    Test (fun g => (ρ g : ℂ)) ∧ Continuous ρ ∧ 0 ≤ ρ ∧ ρ 1 ≠ 0 ∧ ∀ g, ρ g ≠ 0 → g ∈ N := by
  classical
  obtain ⟨K, ⟨hK1, hK⟩, hKN⟩ := (compact_basis_nhds (1 : GL ι (RR F S0))).mem_iff.1 hN
  obtain ⟨ε, m, hε, hm, h⟩ := exists_box hK1
  let b : ContDiffBump (coR (1 : Matrix ι ι (RR F S0))) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let ρ : GL ι (RR F S0) → ℝ := fun g => b (coR g.val) * (congruenceBox m).indicator 1 (coS g.val)
  have hc : Continuous ρ := (b.continuous.comp (continuous_archimedeanCoords.comp Units.continuous_val)).mul
    ((isClopen_congruenceBox hm).continuous_indicator (f := fun _ => (1 : ℝ)) continuous_const)
  have hs : ∀ g, ρ g ≠ 0 → g ∈ K := fun g hg => by
    refine h g ?_ ?_
    · have : coR g.val ∈ Function.support b := left_ne_zero_of_mul hg
      rwa [b.support_eq] at this
    · exact Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hg)
  refine ⟨ρ, ⟨Complex.continuous_ofReal.comp hc,
    HasCompactSupport.intro hK fun g hg => by rw [not_not.1 (mt (hs g) hg)]; simp,
    ⟨fun x => b x, fun x => ((congruenceBox m).indicator 1 x : ℝ), Complex.ofRealCLM.contDiff.comp b.contDiff,
      fun g => Complex.ofReal_mul _ _⟩, semilocalCongruenceSubgroup m, fun j hj g => ?_, semilocalCongruenceSubgroup_mem_nhdsWithin hm⟩, hc,
    fun g => mul_nonneg b.nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _), ?_,
    fun g hg => hKN (hs g hg)⟩
  · simp only [ρ, archimedeanCoords_congruenceSubgroup_mul hj, Set.indicator, congruenceSubgroup_mul_mem_congruenceBox_iff hm hj, Pi.one_apply]
  · simp only [ρ, Set.indicator_of_mem (one_mem_congruenceBox hm), Pi.one_apply, mul_one]
    exact (b.pos_of_mem_ball (Metric.mem_ball_self hε)).ne'
variable (μ : Measure (GL ι (RR F S0))) [μ.IsHaarMeasure]
theorem exists_conv_ne {Ψ : AdelicGL F S0 ι → ℂ} (hΨ : Continuous Ψ) (h0 : Ψ ≠ 0) :
    ∃ η, Test η ∧ conv μ Ψ η ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  let r : GL ι (RR F S0) → ℝ := fun h => (Ψ (a * (h, 1)) / Ψ a).re
  have hr : Continuous r := by fun_prop
  have h1 : r 1 = 1 := by
    simp only [r, show ((1, 1) : AdelicGL F S0 ι) = 1 from rfl, mul_one]
    rw [div_self ha]; simp
  obtain ⟨ρ, hT, hc, hp, hρ, hs⟩ := exists_test (N := {h | 0 < r h})
    ((isOpen_lt continuous_const hr).mem_nhds (by simp [h1]))
  refine ⟨_, hT, Function.ne_iff.2 ⟨a, fun e => ?_⟩⟩
  have hcs : HasCompactSupport ρ := hT.2.1.mono fun g hg => by simpa using hg
  have hpos := (hr.mul hc).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1)
    hcs.mul_left (fun g => by
      by_cases hg : ρ g = 0
      · simp [hg]
      · exact mul_nonneg (hs g hg).le (hp g)) (by simpa [h1] using hρ)
  have hi : Integrable (fun h => Ψ (a * (h, 1)) / Ψ a * (ρ h : ℂ)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hT.2.1.mul_left
  have := integral_re hi
  simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, div_mul_eq_mul_div, integral_div] at this
  rw [show (∫ h, Ψ (a * (h, 1)) * (ρ h : ℂ) ∂μ) = 0 from e] at this
  simp only [← div_mul_eq_mul_div, Complex.re_mul_ofReal, zero_div, Complex.zero_re] at this
  exact hpos.ne' this
variable {η : GL ι (RR F S0) → ℂ}
theorem conv_int {Φ : AdelicGL F S0 ι → ℂ} (hΦ : Continuous Φ) (hη : Test η) (a) :
    Integrable (fun h => Φ (a * (h, 1)) * η h) μ :=
  Continuous.integrable_of_hasCompactSupport (by have := hη.1; fun_prop) hη.2.1.mul_left
theorem conv_cont {Φ : AdelicGL F S0 ι → ℂ} (hΦ : Continuous Φ) (hη : Test η) : Continuous (conv μ Φ η) := by
  have : SecondCountableTopology (AdelicGL F S0 ι) := inferInstance
  have : FirstCountableTopology (AdelicGL F S0 ι) :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  have := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (a : AdelicGL F S0 ι) h => Φ (a * (h, 1)) * η h) (by have := hη.1; fun_prop) hη.2.1
  convert this using 2 with a
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).symm
theorem conv_add {Φ Φ' : AdelicGL F S0 ι → ℂ} (hΦ : Continuous Φ) (hΦ' : Continuous Φ') (hη : Test η) :
    conv μ (Φ + Φ') η = conv μ Φ η + conv μ Φ' η := funext fun a => by
  simp only [conv, Pi.add_apply, add_mul]
  exact integral_add (conv_int μ hΦ hη a) (conv_int μ hΦ' hη a)
theorem conv_smul (c : ℂ) (Φ : AdelicGL F S0 ι → ℂ) : conv μ (c • Φ) η = c • conv μ Φ η := funext fun a => by
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem conv_rightTranslate_finite (h) (Φ : AdelicGL F S0 ι → ℂ) : conv μ (rt (1, h) Φ) η = rt (1, h) (conv μ Φ η) :=
  funext fun a => by simp [conv, rt, mul_assoc]
theorem conv_left {Φ : AdelicGL F S0 ι → ℂ} {p p'} (h : ∀ g, Φ (p * g) = Φ (p' * g)) (g) :
    conv μ Φ η (p * g) = conv μ Φ η (p' * g) := by simp only [conv, mul_assoc, h]
end ConstantTermBlocks.SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
open SymplecticTransfer
namespace ConstantTermBlocks.SymplecticTransfer
open ConstantTermBlocks
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
structure IsFam (P : Submodule ℂ (FiniteAdelicGL₅ F S0 n → ℂ)) (β : Blocks n)
    (Φ : (FiniteAdelicGL₅ F S0 n → ℂ) → AdelicGL F S0 (Fin n) → ℂ) : Prop where
  add : ∀ ξ ∈ P, ∀ ξ' ∈ P, Φ (ξ + ξ') = Φ ξ + Φ ξ'
  smul : ∀ (c : ℂ), ∀ ξ ∈ P, Φ (c • ξ) = c • Φ ξ
  cont : ∀ ξ ∈ P, Continuous (Φ ξ)
  mod : ∀ ξ ∈ P, ModGrowth (Φ ξ)
  V : ∀ ξ ∈ P, ∀ u ∈ β.V F S0, ∀ g, Φ ξ (u * g) = Φ ξ g
  Q : ∀ ξ ∈ P, ∀ γ l g, β.HasLeviComponent l γ → Φ ξ (rationalToAdelicGL₃ γ * g) = Φ ξ g
  eqv : ∀ ξ ∈ P, ∀ h, Φ (rt h ξ) = rt (1, h) (Φ ξ)
variable {P : Submodule ℂ (FiniteAdelicGL₅ F S0 n → ℂ)} {β β' : Blocks n}
  {Φ : (FiniteAdelicGL₅ F S0 n → ℂ) → AdelicGL F S0 (Fin n) → ℂ}
section avg
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Γ U : Subgroup H}
  [LocallyCompactSpace U] [Countable Γ] {ν : Measure U} {E : Set U}
theorem IsFam.avg [Nonempty (Fin n)] (hΦ : IsFam P β Φ) (q : IsQ Γ U ν E) (j : H →* AdelicGL F S0 (Fin n))
    (hj : Continuous j) (hΓ : ∀ ξ ∈ P, ∀ γ ∈ Γ, γ ∈ U → ∀ g, Φ ξ (j γ * g) = Φ ξ g)
    (hV : ∀ v ∈ β'.V F S0, ∃ u0 ∈ U, ∀ ξ ∈ P, ∀ u ∈ U, ∀ g, Φ ξ (j u * (v * g)) = Φ ξ (j (u * u0) * g))
    (hQ : ∀ γ l, β'.HasLeviComponent l γ → ∃ x ∈ Γ, (∀ u ∈ U, x⁻¹ * u * x ∈ U) ∧ (∀ u ∈ U, x * u * x⁻¹ ∈ U) ∧
      ∀ ξ ∈ P, ∀ u ∈ U, ∀ g, Φ ξ (j u * (rationalToAdelicGL₃ γ * g)) = Φ ξ (j (x⁻¹ * u * x) * g)) :
    IsFam P β' fun ξ g => ∫ u in E, Φ ξ (j u.1 * g) ∂ν := by
  have hi : ∀ ξ ∈ P, ∀ g, Integrable (fun u : U => Φ ξ (j u.1 * g)) (ν.restrict E) := fun ξ hξ g =>
    q.integrable ((hΦ.cont ξ hξ).comp ((hj.comp continuous_subtype_val).mul continuous_const))
  have hinv : ∀ ξ ∈ P, ∀ g, ∀ γ ∈ Γ, γ ∈ U → ∀ u, Φ ξ (j (γ * u) * g) = Φ ξ (j u * g) :=
    fun ξ hξ g γ h1 h2 u => by rw [map_mul, mul_assoc, hΓ ξ hξ γ h1 h2]
  refine ⟨fun ξ hξ ξ' hξ' => funext fun g => ?_, fun c ξ hξ => funext fun g => ?_, fun ξ hξ => ?_,
    fun ξ hξ => ?_, fun ξ hξ v hv g => ?_, fun ξ hξ γ l g h => ?_, fun ξ hξ h => funext fun g => ?_⟩
  · simp only [hΦ.add ξ hξ ξ' hξ', Pi.add_apply]
    exact integral_add (hi ξ hξ g) (hi ξ' hξ' g)
  · simp only [hΦ.smul c ξ hξ, Pi.smul_apply, integral_smul]
  · have : SecondCountableTopology (AdelicGL F S0 (Fin n)) := inferInstance
    have : FirstCountableTopology (AdelicGL F S0 (Fin n)) :=
      TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
    exact q.cont (f := fun g u => Φ ξ (j u.1 * g)) ((hΦ.cont ξ hξ).comp
      ((hj.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_fst))
  · obtain ⟨K, hK, h⟩ := q.ae
    obtain ⟨C, A, e⟩ := (hΦ.mod ξ hξ).cmp (hK.image (hj.comp continuous_subtype_val))
    exact ⟨C, A, fun g => q.norm_le (h.mono fun u hu => e _ ⟨u, hu, rfl⟩ g)⟩
  · obtain ⟨u0, h0, e⟩ := hV v hv
    rw [← q.right (f := fun u => Φ ξ (j u * g)) (hinv ξ hξ g) h0]
    exact integral_congr_ae (.of_forall fun u => e ξ hξ u u.2 g)
  · obtain ⟨x, hx, h1, h2, e⟩ := hQ γ l h
    rw [← q.conj (f := fun u => Φ ξ (j u * g)) (hinv ξ hξ g) hx h1 h2]
    exact integral_congr_ae (.of_forall fun u => e ξ hξ u u.2 g)
  · simp only [hΦ.eqv ξ hξ h, rt, mul_assoc]
theorem conv_avg (q : IsQ Γ U ν E) (j : H →* AdelicGL F S0 (Fin n)) (hj : Continuous j)
    (μ : Measure (GL (Fin n) (RR F S0))) [μ.IsHaarMeasure] {Ψ : AdelicGL F S0 (Fin n) → ℂ}
    (hΨ : Continuous Ψ) {η} (hη : Test η) (g) :
    ∫ u in E, conv μ Ψ η (j u.1 * g) ∂ν = conv μ (fun g => ∫ u in E, Ψ (j u.1 * g) ∂ν) η g := by
  simp only [conv, mul_assoc]
  exact q.swap μ (f := fun u h => Ψ (j u.1 * (g * (h, 1)))) (hΨ.comp
    ((hj.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.mul (continuous_snd.prodMk continuous_const)))) hη.1 hη.2.1
end avg
variable [Nonempty (Fin n)]
theorem IsFam.isFam_average_finer_unipotentRadical (hΦ : IsFam P β Φ) (hf : β'.Finer β) {ν E}
    (q : IsQ (ΓL F S0 (Fin n)) (β'.V F S0) ν E) :
    IsFam P β' fun ξ g => ∫ u in E, Φ ξ (MonoidHom.id _ u.1 * g) ∂ν := by
  refine hΦ.avg q _ continuous_id (fun ξ hξ γ h1 h2 g => ?_)
    (fun v hv => ⟨v, hv, fun _ _ _ _ _ => by simp [mul_assoc]⟩) fun γ l h => ?_
  · obtain ⟨γ, rfl⟩ := mem_ΓL.1 h1
    obtain ⟨l, hl⟩ := hf.inQ (Blocks.hasLeviComponent_one_iff.2 (rationalGL_mem_adelicRadicalGL_iff.1 h2))
    exact hΦ.Q ξ hξ γ l g hl
  · have h1 := inQA_ratGL_of_inQ (S0 := S0) h
    refine ⟨rationalToAdelicGL₃ γ, mem_ΓL.2 ⟨_, rfl⟩, fun u hu => ?_, fun u hu => ?_, fun ξ hξ u hu g => ?_⟩
    · simpa only [mul_one, inv_mul_cancel, inQA_one_iff_mem] using (h1.inv.mul (inQA_one_iff_mem.2 hu)).mul h1
    · simpa only [mul_one, mul_inv_cancel, inQA_one_iff_mem] using (h1.mul (inQA_one_iff_mem.2 hu)).mul h1.inv
    · obtain ⟨l, hl⟩ := hf.inQ h
      rw [← hΦ.Q ξ hξ γ l (_ * g) hl]
      simp [mul_assoc]
def normOneBlockEmbedding (β : Blocks n) (i : Fin β.r) : G1 F S0 (β.B i) →* AdelicGL F S0 (Fin n) :=
  (normOneLeviEmbedding β).comp (MonoidHom.mulSingle (fun i => G1 F S0 (β.B i)) i)
theorem continuous_blockEmbedding₂ (i) : Continuous (normOneBlockEmbedding (F := F) (S0 := S0) β i) :=
  continuous_normOneLeviEmbedding.comp (continuous_mulSingle (A := fun i => G1 F S0 (β.B i)) i)
theorem inQA_mulSingle_jB (i) (u : G1 F S0 (β.B i)) : InQA β (Pi.mulSingle i u) (normOneBlockEmbedding β i u) := inQA_levi_self _
theorem apply_jB_mul_of_rational {Ψ : AdelicGL F S0 (Fin n) → ℂ} (hV : ∀ u ∈ β.V F S0, ∀ g, Ψ (u * g) = Ψ g)
    (hQ : ∀ γ l g, β.HasLeviComponent l γ → Ψ (rationalToAdelicGL₃ γ * g) = Ψ g) {i} {γ : G1 F S0 (β.B i)}
    (h : γ ∈ (ΓL F S0 _).subgroupOf (G1 F S0 (β.B i))) (g) : Ψ (normOneBlockEmbedding β i γ * g) = Ψ g := by
  obtain ⟨γ0, e⟩ := mem_ΓL.1 h
  have h1 := inQA_ratGL_of_inQ (S0 := S0) (Blocks.hasLeviComponent_levi (β := β) (Pi.mulSingle i γ0))
  rw [rationalLeviPoint_mulSingle γ γ0 e] at h1
  rw [(inQA_mulSingle_jB i γ).same h1 hV, hQ _ _ _ (Blocks.hasLeviComponent_levi _)]
theorem conj_single (y : L1 F S0 β) (i) (u : G1 F S0 (β.B i)) :
    y⁻¹ * Pi.mulSingle i u * y = Pi.mulSingle i ((y i)⁻¹ * u * y i) := funext fun j => by
  by_cases e : j = i
  · subst e; simp
  · simp [Pi.mulSingle_eq_of_ne e]
theorem rad_conj_rat {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {wt : ι → ℤ} {x : GL ι F}
    (hx : ∀ a b, wt a < wt b → x.val a b = 0) (hx' : ∀ a b, wt a < wt b → (x⁻¹).val a b = 0)
    {u : AdelicGL F S0 ι} (hu : u ∈ adelicUnipotentRadicalGL F S0 ι wt) : (rationalToAdelicGL₃ x)⁻¹ * u * rationalToAdelicGL₃ x ∈ adelicUnipotentRadicalGL F S0 ι wt := by
  rw [← rationalGL_inv]
  refine mem_adelicRadicalGL_iff.2 ⟨(mem_adelicRadicalGL_iff.1 hu).1.conj_par (fun a b e => ?_) (fun a b e => ?_) ?_,
    (mem_adelicRadicalGL_iff.1 hu).2.conj_par (fun a b e => ?_) (fun a b e => ?_) ?_⟩
  · exact (congrArg (toSemilocalRing F S0) (hx a b e)).trans (map_zero _)
  · exact (congrArg (toSemilocalRing F S0) (hx' a b e)).trans (map_zero _)
  · exact (GeneralLinearGroup.map (toSemilocalRing F S0) x).inv_mul
  · exact (congrArg (toFiniteAdelesAway F S0) (hx a b e)).trans (map_zero _)
  · exact (congrArg (toFiniteAdelesAway F S0) (hx' a b e)).trans (map_zero _)
  · exact (GeneralLinearGroup.map (toFiniteAdelesAway F S0) x).inv_mul
theorem IsFam.isFam_average_cut_unipotentRadical (hΦ : IsFam P β Φ) {i} {c : β.B i} (hb : ∃ b, c < b) {ν E}
    (q : IsQ ((ΓL F S0 _).subgroupOf (G1 F S0 (β.B i))) ((adelicUnipotentRadicalGL F S0 _ (weightAux c)).subgroupOf _) ν E) :
    IsFam P (β.cut c hb) fun ξ g => ∫ u in E, Φ ξ (normOneBlockEmbedding β i u.1 * g) ∂ν := by
  refine hΦ.avg q _ (continuous_blockEmbedding₂ i) (fun ξ hξ γ h1 _ g => apply_jB_mul_of_rational (hΦ.V ξ hξ) (hΦ.Q ξ hξ) h1 g)
    (fun v hv => ?_) fun γ l' h' => ?_
  · obtain ⟨u0, h0, e⟩ := exists_radical_leviComponent_of_mem_cut hv
    refine ⟨u0, h0, fun ξ hξ u _ g => ?_⟩
    rw [← mul_assoc]
    refine ((inQA_mulSingle_jB i u).mul e).same ?_ (hΦ.V ξ hξ) g
    rw [← Pi.mulSingle_mul]
    exact inQA_mulSingle_jB i _
  · obtain ⟨l, hl⟩ := cut_finer.inQ h'
    have p1 := cut_par h' hl
    have p2 := cut_par h'.inv hl.inv
    refine ⟨rationalLeviPoint S0 l i, mem_ΓL.2 ⟨_, rfl⟩, fun u hu => rad_conj_rat p1 p2 hu, fun u hu => ?_,
      fun ξ hξ u hu g => ?_⟩
    · have := rad_conj_rat (S0 := S0) (x := (l i)⁻¹) p2 p1 hu
      rw [rationalGL_inv, inv_inv] at this
      exact this
    · have h1 := inQA_ratGL_of_inQ (S0 := S0) hl
      have h2 := (h1.inv.mul (inQA_mulSingle_jB i u)).mul h1
      rw [conj_single] at h2
      rw [← h2.same (inQA_mulSingle_jB i _) (hΦ.V ξ hξ), ← hΦ.Q ξ hξ γ l (_ * g) hl]
      simp [mul_assoc]
end ConstantTermBlocks.SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
open SymplecticTransfer
namespace ConstantTermBlocks.SymplecticTransfer
open ConstantTermBlocks
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  [Nonempty (Fin n)] {P : Submodule ℂ (FiniteAdelicGL₅ F S0 n → ℂ)} {β : Blocks n}
  {Φ : (FiniteAdelicGL₅ F S0 n → ℂ) → AdelicGL F S0 (Fin n) → ℂ}
  {μ : Measure (GL (Fin n) (RR F S0))} [μ.IsHaarMeasure] {η : GL (Fin n) (RR F S0) → ℂ}
def MaxFam (P : Submodule ℂ (FiniteAdelicGL₅ F S0 n → ℂ)) (β : Blocks n) (μ : Measure (GL (Fin n) (RR F S0)))
    (η : GL (Fin n) (RR F S0) → ℂ) : Prop :=
  ∀ β' : Blocks n, β.r < β'.r → ∀ Φ', IsFam P β' Φ' → ∀ ξ ∈ P, conv μ (Φ' ξ) η = 0
theorem IsFam.bdd (hΦ : IsFam P β Φ) (hm : MaxFam P β μ η) (hη : Test η) (hD : StDecay F S0 n)
    (hP : ∀ ξ ∈ P, FSmooth ξ) {ξ} (hξ : ξ ∈ P) {Ω : Set (AdelicGL F S0 (Fin n))} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ y, ∀ a ∈ Ω, ‖conv μ (Φ ξ) η (normOneLeviEmbedding β y * a)‖ ≤ C := by
  have hs : FinSmooth (Φ ξ) := by
    let J : Subgroup (FiniteAdelicGL₅ F S0 n) := (stab (Φ ξ)).comap (MonoidHom.inr _ _)
    exact Subgroup.isOpen_mono (H₁ := stab ξ) (H₂ := J) (fun h e => by
      change rt (1, h) (Φ ξ) = Φ ξ
      rw [← hΦ.eqv ξ hξ, mem_stab.1 e]) (hP ξ hξ)
  obtain ⟨C, hC⟩ := hD β μ inferInstance (Φ ξ) η (hΦ.cont ξ hξ) (hΦ.mod ξ hξ) hs hη (hΦ.V ξ hξ)
    (hΦ.Q ξ hξ) (by
      rintro _ ⟨β', hf, rfl⟩ ν E q g
      exact (conv_avg q (MonoidHom.id _) continuous_id μ (hΦ.cont ξ hξ) hη g).trans
        (congrFun (hm β' hf.1 _ (hΦ.isFam_average_finer_unipotentRadical hf q) ξ hξ) g)) Ω hΩ
  exact ⟨C, fun y a ha => hC y _ (inQA_levi_self y) a ha⟩
theorem normOneLeviEmbedding_update_mul (y : L1 F S0 β) (i) (u g : G1 F S0 (β.B i)) :
    normOneLeviEmbedding β (Function.update y i (u * g)) = normOneBlockEmbedding β i u * normOneLeviEmbedding β (Function.update y i g) := by
  rw [normOneBlockEmbedding, MonoidHom.comp_apply, ← map_mul]
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp
  · simp [e]
theorem IsFam.cb (hΦ : IsFam P β Φ) (hm : MaxFam P β μ η) (hη : Test η) (hD : StDecay F S0 n)
    (hP : ∀ ξ ∈ P, FSmooth ξ) {ξ} (hξ : ξ ∈ P) (a) :
    IsBoundedContinuousCuspForm β fun y => conv μ (Φ ξ) η (normOneLeviEmbedding β y * a) := by
  refine ⟨(conv_cont μ (hΦ.cont ξ hξ) hη).comp (continuous_normOneLeviEmbedding.mul continuous_const), ?_,
    fun i y => ⟨fun γ hγ => ?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hΦ.bdd hm hη hD hP hξ (isCompact_singleton (x := a))
    exact ⟨C, fun y => hC y a rfl⟩
  · simp only [normOneLeviEmbedding_update_mul, Function.update_eq_self, mul_assoc]
    refine (conv_left μ (p' := 1) (fun g => ?_) _).trans (by rw [one_mul])
    rw [one_mul]
    exact apply_jB_mul_of_rational (hΦ.V ξ hξ) (hΦ.Q ξ hξ) hγ g
  · rintro _ ⟨c, hb, rfl⟩ ν E q g
    simp only [normOneLeviEmbedding_update_mul, mul_assoc]
    exact (conv_avg q (normOneBlockEmbedding β i) (continuous_blockEmbedding₂ i) μ (hΦ.cont ξ hξ) hη _).trans
      (congrFun (hm (β.cut c hb) (Nat.lt_succ_self _) _ (hΦ.isFam_average_cut_unipotentRadical hb q) ξ hξ) _)
theorem IsFam.exists_realisation_of_family (hΦ : IsFam P β Φ) (hm : MaxFam P β μ η) (hη : Test η) (hD : StDecay F S0 n)
    (hP : ∀ ξ ∈ P, FSmooth ξ) (hR : IsRightInvariantSpace P) (h4 : E4Spec F S0 n) (h0 : ∃ ξ ∈ P, conv μ (Φ ξ) η ≠ 0) :
    ∃ ρ, ∃ (R : CuspidalRealisation (F := F) (S0 := S0) β ρ) (H : _), HFam F S0 n P R.B H := by
  obtain ⟨ξ0, hξ0, h0⟩ := h0
  obtain ⟨a0, ha0⟩ := Function.ne_iff.1 h0
  obtain ⟨ρ, R, hR0⟩ := h4 β _ (hΦ.cb hm hη hD hP hξ0 a0) (Function.ne_iff.2 ⟨1, by simpa using ha0⟩)
  let H0 : P →ₗ[ℂ] (AdelicGL F S0 (Fin n) → R.B.E) :=
    { toFun := fun ξ a => R.pr fun y => conv μ (Φ ξ) η (normOneLeviEmbedding β y * a)
      map_add' := fun ξ ξ' => funext fun a => by
        rw [Pi.add_apply, ← map_add, Submodule.coe_add, hΦ.add _ ξ.2 _ ξ'.2,
          conv_add μ (hΦ.cont _ ξ.2) (hΦ.cont _ ξ'.2) hη]
        rfl
      map_smul' := fun c ξ => funext fun a => by
        rw [Pi.smul_apply, RingHom.id_apply, ← map_smul, Submodule.coe_smul, hΦ.smul _ _ ξ.2, conv_smul]
        rfl }
  obtain ⟨H, hH⟩ := H0.exists_extend
  have e : ∀ ξ ∈ P, H ξ = fun a => R.pr fun y => conv μ (Φ ξ) η (normOneLeviEmbedding β y * a) := fun ξ hξ =>
    LinearMap.congr_fun hH ⟨ξ, hξ⟩
  refine ⟨ρ, R, H, fun ξ hξ => ⟨?_, fun y p a h => ?_, fun h => ?_⟩, ξ0, hξ0, ?_⟩
  · rw [e ξ hξ]
    have : SecondCountableTopology (AdelicGL F S0 (Fin n)) := inferInstance
    have : FirstCountableTopology (AdelicGL F S0 (Fin n)) :=
      TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
    have : FrechetUrysohnSpace (AdelicGL F S0 (Fin n)) := FirstCountableTopology.frechetUrysohnSpace
    refine SeqContinuous.continuous fun x a hx => ?_
    obtain ⟨C, hC⟩ := hΦ.bdd hm hη hD hP hξ hx.isCompact_insert_range
    refine R.dct _ _ C (fun k => hΦ.cb hm hη hD hP hξ (x k)) (hΦ.cb hm hη hD hP hξ a)
      (fun k y => hC y _ (Or.inr ⟨k, rfl⟩)) fun y => ?_
    exact ((conv_cont μ (hΦ.cont ξ hξ) hη).tendsto _).comp (hx.const_mul _)
  · simp only [e ξ hξ]
    rw [← R.eqv _ y (hΦ.cb hm hη hD hP hξ a)]
    congr 1
    funext y'
    rw [← mul_assoc]
    exact conv_left μ (((inQA_levi_self y').mul h).same (inQA_levi_self _) (hΦ.V ξ hξ)) a
  · rw [e ξ hξ, e _ (hR h ξ hξ), hΦ.eqv ξ hξ, conv_rightTranslate_finite]
    funext a
    simp only [rt, mul_assoc]
  · rw [e ξ0 hξ0]
    exact Function.ne_iff.2 ⟨a0, hR0⟩
theorem _root_.SymplecticTransfer.minimalParabolicObligation_holds : MinimalParabolicObligation := by
  intro F _ _ _ S0 n hn _ h4 hP hD b0 ψ φ Ψ hΨ hM
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨hR, hS, -⟩ := hP b0 ψ φ
  obtain ⟨ξ0, hξ0, h0⟩ := hΨ.2
  let μ : Measure (GL (Fin n) (RR F S0)) := Measure.haar
  obtain ⟨η, hη, h1⟩ := exists_conv_ne μ (hΨ.1 ξ0 hξ0).1 h0
  have base : IsFam (φ.Pif ψ) (Blocks.triv hn) Ψ :=
    ⟨fun _ _ _ _ => map_add _ _ _, fun _ _ _ => map_smul _ _ _, fun ξ hξ => (hΨ.1 ξ hξ).1, hM,
      fun ξ hξ u hu g => by
        have : u = 1 := Prod.ext (Units.ext (Matrix.ext fun a b => (mem_adelicRadicalGL_iff.1 hu).1 a b le_rfl))
          (Units.ext (Matrix.ext fun a b => (mem_adelicRadicalGL_iff.1 hu).2 a b le_rfl))
        rw [this, one_mul],
      fun ξ hξ γ _ g _ => (hΨ.1 ξ hξ).2.1 _ (mem_ΓL.2 ⟨γ, rfl⟩) g, fun ξ hξ => (hΨ.1 ξ hξ).2.2⟩
  let S : Set ℕ := {r | ∃ β : Blocks n, β.r = r ∧ ∃ Φ, IsFam (φ.Pif ψ) β Φ ∧
    ∃ ξ ∈ φ.Pif ψ, conv μ (Φ ξ) η ≠ 0}
  have hb : BddAbove S := ⟨n, by rintro _ ⟨β, rfl, -⟩; exact β.r_le⟩
  obtain ⟨β, hβ, Φ, hΦ, hne⟩ : sSup S ∈ S := Nat.sSup_mem ⟨_, _, rfl, _, base, ξ0, hξ0, h1⟩ hb
  refine ⟨β, hΦ.exists_realisation_of_family (fun β' hlt Φ' hΦ' ξ hξ => ?_) hη hD (fun ξ hξ => (hS ξ hξ).1) hR h4 hne⟩
  by_contra h
  exact (hβ ▸ hlt).not_ge (le_csSup hb ⟨β', rfl, Φ', hΦ', ξ, hξ, h⟩)
end ConstantTermBlocks.SymplecticTransfer
end
end
