import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BumpFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
open scoped Matrix.Norms.Operator
open Base Bump
namespace Seed
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

lemma small {U : Set (GL (Fin m) (EE k))} (hU : U ∈ 𝓝 1) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : GL (Fin m) (EE k), ‖x.val - 1‖ ≤ ε → x ∈ U := by
  have C := adelicAnalysis_aux_three_holds k m
  obtain ⟨δ, M, hδ, -, h⟩ := C.nhd' (glInfiniteComponent ⁻¹' U) (C.cont.1.continuousAt.preimage_mem_nhds (by rwa [map_one]))
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε x hx
  have := h (jE x) ⟨by rw [(C.jE x).1]; exact hx.trans hε.2, fun _ c => (c trivial).elim, fun v => by rw [(C.jE x).2]; exact ⟨one_mem _, by simp⟩⟩
  rwa [Set.mem_preimage, (C.jE x).1] at this

variable (k m) in
def FiniteIntegralSubgroup : Subgroup (G k m) := ⨅ v, (KO v m).comap (gv v)
lemma mem_integralAtFinitePlaces_iff {y : G k m} : y ∈ FiniteIntegralSubgroup k m ↔ ∀ v, gv v y ∈ KO v m := by simp [FiniteIntegralSubgroup, Subgroup.mem_iInf]
lemma isOpen_integralAtFinitePlaces : IsOpen (FiniteIntegralSubgroup k m : Set (G k m)) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((adelicAnalysis_aux_three_holds k m).opn 1 1 one_pos) fun _ h => mem_integralAtFinitePlaces_iff.2 fun v => (h.2.2 v).1)

lemma beta [AdeleTopologyProperties k] {ε : ℝ} (hε : 0 < ε) (h : ∀ x : GL (Fin m) (EE k), ‖x.val - 1‖ ≤ ε → jE x ∈ BoundedEntriesSet₂ 2) : ∃ β : G k m → ℂ, Beta ε β := by
  have C := adelicAnalysis_aux_three_holds k m
  have O := reduction_theory_aux_two k m
  let φ (y : G k m) : ℝ := max 0 (ε - ‖(glInfiniteComponent y).val - 1‖) * max 0 (ε - |lnd y|)
  have φc : Continuous φ := (continuous_const.max (continuous_const.sub (continuous_norm.comp
    ((Units.continuous_val.comp C.cont.1).sub continuous_const)))).mul (continuous_const.max (continuous_const.sub O.lnd.1.abs))
  let b : G k m → ℝ := (FiniteIntegralSubgroup k m : Set (G k m)).indicator φ
  have bc : Continuous b := IsClopen.continuous_indicator ⟨Subgroup.isClosed_of_isOpen _ isOpen_integralAtFinitePlaces, isOpen_integralAtFinitePlaces⟩ φc
  have b0 y : 0 ≤ b y := Set.indicator_nonneg (fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)) y
  have mx {t : ℝ} (e : max 0 (ε - t) ≠ 0) : t ≤ ε := by
    by_contra c; exact e (max_eq_left (by linarith))
  have bs y (e : b y ≠ 0) : Near Set.univ ε 1 y ∧ |lnd y| ≤ ε := by
    have K := Set.mem_of_indicator_ne_zero e
    rw [show b y = φ y from Set.indicator_of_mem K _] at e
    exact ⟨near_one.2 ⟨mx (left_ne_zero_of_mul e), mem_integralAtFinitePlaces_iff.1 K⟩, mx (right_ne_zero_of_mul e)⟩
  have l0 := GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk.logDet_eq_zero_of_integral_everywhere (k := k) (n := m) adelic_analysis_basis_statement adelic_analysis_logarithm_statement
  have I0 : 0 ≤ ∫ y, b y ∂.haar := integral_nonneg b0
  have c0 : 0 < (∫ y, b y ∂.haar + 1)⁻¹ := by positivity
  have nm y : ‖((((∫ y, b y ∂.haar + 1)⁻¹ * b y : ℝ)) : ℂ)‖ = (∫ y, b y ∂.haar + 1)⁻¹ * b y := by
    rw [norm_real, Real.norm_of_nonneg (mul_nonneg c0.le (b0 y))]
  refine ⟨fun y => (((∫ y, b y ∂.haar + 1)⁻¹ * b y : ℝ) : ℂ), by fun_prop, .intro ((O.cpt 2).mul cpt_K) fun y e => ?_, fun x y e => ?_, ?_, ?_,
    fun y => ⟨by rw [nm], fun e => bs y (right_ne_zero_of_mul (ofReal_ne_zero.1 e))⟩⟩
  · by_contra c
    have n := near_one.1 (bs y (right_ne_zero_of_mul (ofReal_ne_zero.1 c))).1
    exact e ⟨jE (glInfiniteComponent y), h _ n.1, (jE (glInfiniteComponent y))⁻¹ * y, ⟨by simp [(C.jE _).1], fun v => by simpa [(C.jE _).2] using n.2 v⟩, by simp⟩
  · have n := near_zero.1 e
    have K := mem_integralAtFinitePlaces_iff.2 n.2
    simp only [b, φ, Set.indicator, SetLike.mem_coe, (FiniteIntegralSubgroup k m).mul_mem_cancel_left K, (FiniteIntegralSubgroup k m).mul_mem_cancel_right K, map_mul, n.1, O.lnd.2.1,
      l0 x n.1 n.2, one_mul, mul_one, zero_add, add_zero, and_self]
  · refine ofReal_ne_zero.2 (mul_ne_zero c0.ne' ?_)
    simp [b, φ, l0 1 (map_one _) (fun v => by simp), hε.le, hε.ne']
  · simp only [nm, integral_const_mul]
    exact inv_mul_le_one_of_le₀ (by linarith) (by linarith)

def sg {R : Type} [CommRing R] (h : GL (Fin m) R) : R := ∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = b.val then h.val a b * h⁻¹.val a a else 0
lemma superdiagonalRatio_scalar_inv_mul {R : Type} [CommRing R] {u : GL (Fin m) R} (hu : Uni u⁻¹) (z : Rˣ) : sg ((blockScalarDiagonal m z)⁻¹ * u) = sup 0 u := by
  have e : (blockScalarDiagonal m z : GL (Fin m) R)⁻¹.val = (z⁻¹).val • 1 := scalarMatrix_val₃ z⁻¹
  simp only [sg, sup, _root_.mul_inv_rev, inv_inv, Units.val_mul, e, scalarMatrix_val₃, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul,
    fun a => hu a a le_rfl, ite_true, zero_le, true_and, mul_right_comm, Units.inv_mul]
lemma map_superdiagonalRatio {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (h : GL (Fin m) R) : f (sg h) = sg (GeneralLinearGroup.map f h) := by
  simp only [sg, map_sum, apply_ite f, map_zero, map_mul]; rfl
lemma additiveCharacter_superdiagonalRatio {h : G k m} (e : h ∈ FiniteIntegralSubgroup k m) : psi (sg h) = ee (sg (glInfiniteComponent h)) := by
  rw [(adelic_analysis_additive_character k).2.2.2.2 _ fun v => ?_, map_superdiagonalRatio]; rfl
  have N := fun x => ((adelic_analysis_basis_statement k).nrm v x).1
  have K := ((adelicAnalysis_aux_three_holds k m).ko v _).1 (mem_integralAtFinitePlaces_iff.1 e v)
  rw [map_superdiagonalRatio, N]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  split_ifs
  exacts [mul_mem ((N _).1 (K a b).1) ((N _).1 (K a a).2), zero_mem _]

variable (k m) in
def NN : Subgroup (G k m) where
  carrier := {y | Uni y}
  one_mem' := (((reductionTheory_matrix_holds _ m).zs 0).1).1
  mul_mem' {a b} ha hb := (((reductionTheory_matrix_holds _ m).zs 0).2.1 a b (((reductionTheory_matrix_holds _ m).z0 a).2.1.1 ha) (((reductionTheory_matrix_holds _ m).z0 b).2.1.1 hb)).1
  inv_mem' {a} ha := (((reductionTheory_matrix_holds _ m).zs 0).2.2 a (((reductionTheory_matrix_holds _ m).z0 a).2.1.1 ha)).1

variable (k m) in
def Pos (ε : ℝ) : Prop := ∀ (u : G k m) z x y, Uni u → Near Set.univ ε 1 x → Near Set.univ ε 1 y → Near Set.univ ε 1 (u⁻¹ * (blockScalarDiagonal m z * x * y⁻¹)) → 0 ≤ (psi (sup 0 u)).re

lemma pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pos k m ε := by
  have ce : Continuous (ee : EE k → ℂ) := (continuous_const.mul (continuous_ofReal.comp (Algebra.trace ℝ (EE k)).continuous_of_finiteDimensional)).cexp
  have cs : Continuous (sg : GL (Fin m) (EE k) → EE k) := continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => by
    split_ifs
    exacts [(Units.continuous_val.matrix_elem a b).mul (Units.continuous_coe_inv.matrix_elem a a), continuous_const]
  have s1 : sg (1 : GL (Fin m) (EE k)) = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    split_ifs with e
    · rw [Units.val_one, one_apply_ne (fun c => by subst c; omega), zero_mul]
    · rfl
  have hU : {x : GL (Fin m) (EE k) | 0 < (ee (sg x)).re} ∈ 𝓝 1 :=
    (isOpen_lt continuous_const (continuous_re.comp (ce.comp cs))).mem_nhds (by simp [s1, ee])
  obtain ⟨V, hV, h1⟩ := exists_nhds_split_inv hU
  obtain ⟨W, hW, h2⟩ := exists_nhds_split_inv hV
  filter_upwards [small hV, small hW] with ε a b u z x y hu hx hy hw
  have := h1 _ (h2 _ (b _ hx.1) _ (b _ hy.1)) _ (a _ hw.1)
  have e : x / y / (u⁻¹ * (blockScalarDiagonal m z * x * y⁻¹)) = (blockScalarDiagonal m z)⁻¹ * u := by
    rw [mul_assoc (blockScalarDiagonal m z), (scalarMatrix_commute₃ z _).eq, div_eq_mul_inv, div_eq_mul_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, ← mul_assoc,
      ← (scalarMatrix_commute₃ z _).inv_left.eq]
    group
  have K {g : G k m} (h : Near Set.univ ε 1 g) := mem_integralAtFinitePlaces_iff.2 (near_one.1 h).2
  rw [← map_div, ← map_div, Set.mem_ofPred_eq, ← additiveCharacter_superdiagonalRatio (div_mem (div_mem (K hx) (K hy)) (K hw)), e, superdiagonalRatio_scalar_inv_mul ((NN k m).inv_mem hu)] at this
  exact this.le

lemma seed [AdeleTopologyProperties k] {ε : ℝ} {β : G k m → ℂ} (hβ : Beta ε β) (hp : Pos k m ε) : ∃ f : G k m → ℂ, Seed ε f := by
  obtain ⟨βc, βs, βb, β1, -, βn⟩ := hβ
  obtain ⟨pa, pn, pc, p0, -⟩ := adelic_analysis_additive_character k
  have Mt := reductionTheory_matrix_holds (Ad k) m
  have Nc : IsClosed (NN k m : Set (G k m)) := by
    have : (NN k m : Set (G k m)) = ⋂ (a) (b) (_ : b ≤ a), {y : G k m | y.val a b = if a = b then 1 else 0} := by ext; simp [NN, Uni]
    exact this ▸ isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (Units.continuous_val.matrix_elem a b) continuous_const
  have : LocallyCompactSpace (NN k m) := Nc.locallyCompactSpace
  have cs : Continuous (sup 0 : G k m → Ad k) := continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => by
    split_ifs
    exacts [Units.continuous_val.matrix_elem a b, continuous_const]
  let Φ (g : G k m) (u : NN k m) : ℂ := β (u.1⁻¹ * g) * psi (sup 0 u.1)
  have Φc : Continuous Φ.uncurry := by unfold Φ Function.uncurry; fun_prop
  have Φs (V : Set (G k m)) (hV : IsCompact V) : ∃ K, IsCompact K ∧ ∀ g u, g ∈ V → u ∉ K → Φ g u = 0 :=
    ⟨Subtype.val ⁻¹' (V * (tsupport β)⁻¹), Nc.isClosedEmbedding_subtypeVal.isCompact_preimage (hV.mul βs.isCompact.inv), fun g u hg e => by_contra fun c =>
      e ⟨g, hg, (u.1⁻¹ * g)⁻¹, Set.inv_mem_inv.2 (subset_tsupport _ (left_ne_zero_of_mul c)), by simp⟩⟩
  have Φk g : HasCompactSupport (Φ g) := by
    obtain ⟨K, hK, h⟩ := Φs {g} isCompact_singleton
    exact .intro hK fun u => h g u rfl
  have Φg g : Continuous (Φ g) := Φc.uncurry_left g
  let f (g : G k m) : ℂ := ∫ u, Φ g u ∂.haar
  have fc : Continuous f := continuous_iff_continuousAt.2 fun g => by
    obtain ⟨V, hV, hg⟩ := exists_compact_mem_nhds g
    obtain ⟨K, hK, h⟩ := Φs V hV
    exact (continuousOn_integral_of_compact_support hK Φc.continuousOn h).continuousAt hg
  have fw : WhA f := fun y g hy => by
    simp only [f]
    rw [← integral_mul_left_eq_self _ (⟨y, hy⟩ : NN k m), ← integral_const_mul]
    congr 1; ext u
    simp only [Φ, Subgroup.coe_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, Mt.sup 0 y u hy u.2, pa]; ring
  have fs g (e : f g ≠ 0) : ∃ y, Uni y ∧ β (y * g) ≠ 0 := by
    by_contra! c
    exact e (by simp only [f, Φ, fun u : NN k m => c u.1⁻¹ ((NN k m).inv_mem u.2), zero_mul, integral_zero])
  obtain ⟨B, hB⟩ := βs.isCompact.exists_bound_of_continuousOn fc.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 (subset_tsupport _ β1))
  have fb g : ‖f g‖ ≤ B := by
    by_cases e : f g = 0
    · simpa [e] using B0
    obtain ⟨y, hy, h⟩ := fs g e
    have := hB _ (subset_tsupport _ h)
    rwa [fw y g hy, norm_mul, pn, one_mul] at this
  have fr g : (f g).re = ∫ u, (Φ g u).re ∂.haar := (integral_re ((Φg g).integrable_of_hasCompactSupport (Φk g))).symm
  have Φ0 z x y (hx : Near Set.univ ε 1 x) (hy : Near Set.univ ε 1 y) u : 0 ≤ (Φ (blockScalarDiagonal m z * x * y⁻¹) u).re := by
    by_cases e : β (u.1⁻¹ * (blockScalarDiagonal m z * x * y⁻¹)) = 0
    · simp only [Φ, e, zero_mul, zero_re, le_refl]
    simp only [Φ]
    rw [(βn _).1, re_ofReal_mul]
    exact mul_nonneg (norm_nonneg _) (hp _ z x y u.2 hx hy ((βn _).2 e).1)
  have c0 : 0 < (B + 1)⁻¹ := by positivity
  refine ⟨fun g => ((B + 1)⁻¹ : ℝ) * f g, by fun_prop, fun g => ?_, fun y g hy => by simp only [fw y g hy]; ring, fun y g hy => ?_, ?_, fun g e => ?_, fun z x y hx hy => ?_⟩
  · rw [norm_mul, norm_real, Real.norm_of_nonneg c0.le]
    exact inv_mul_le_one_of_le₀ ((fb g).trans (by linarith)) (by linarith)
  · simp only [f, Φ, ← mul_assoc, (βb y _ hy).2]
  · have n1 := ((βn 1).2 β1).1
    have d : (blockScalarDiagonal m 1 * 1 * 1⁻¹ : G k m) = 1 := Units.ext (by simp [scalarMatrix_val₃])
    have s1 : sup 0 (1 : G k m) = 0 := by simpa using Mt.sup 0 1 1 (NN k m).one_mem (NN k m).one_mem
    have p1 : psi (0 : Ad k) = 1 := by simpa using p0 0
    rw [re_ofReal_mul, fr]
    refine mul_pos c0 ((continuous_re.comp (Φg 1)).integral_pos_of_hasCompactSupport_nonneg_nonzero ((Φk 1).comp_left (g := re) rfl) (d ▸ Φ0 1 1 1 n1 n1) (x := 1) ?_)
    simp only [Φ, Subgroup.coe_one, inv_one, mul_one, s1, p1]
    rw [(βn 1).1, ofReal_re]; exact norm_ne_zero_iff.2 β1
  · obtain ⟨y, hy, h⟩ := fs g (right_ne_zero_of_mul e)
    have := (βn _).2 h
    rw [(reduction_theory_aux_two k m).lnd.2.1, GeneralLinearForms.Proofs₂.ReductionIntegrability.logNormDet_of_unipotent (adelic_analysis_logarithm_statement k) Mt y hy, zero_add] at this
    exact ⟨this.2, y, hy, this.1⟩
  · rw [re_ofReal_mul, fr]
    exact mul_nonneg c0.le (integral_nonneg (Φ0 z x y hx hy))

end Seed

theorem s_seed (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_seed k := fun m => by
  filter_upwards [self_mem_nhdsWithin, Seed.pos (k := k) (m := m), Seed.small (U := jE ⁻¹' (BoundedEntriesSet₂ 2 : Set (G k m)))
    ((adelicAnalysis_aux_three_holds k m).cont.2.1.continuousAt.preimage_mem_nhds (by rw [map_one]; exact (reduction_theory_aux_two k m).nhd))] with ε hε hp h
  obtain ⟨β, hβ⟩ := Seed.beta hε h
  exact ⟨⟨β, hβ⟩, Seed.seed hβ hp⟩

end GeneralLinearForms.Steinberg
