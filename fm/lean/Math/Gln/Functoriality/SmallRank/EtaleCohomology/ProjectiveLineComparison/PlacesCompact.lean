import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.PlaceValues
section
noncomputable section
namespace UniformisedCohomology
namespace PlaceRestrictionSurjective
open PlaceValuationResidue PlaceExtension

theorem res_surjective (K K' : Type) [Field K] [Algebra ℂ K] [Field K'] [Algebra ℂ K'] [Algebra K K']
    [IsScalarTower ℂ K K'] [Algebra.IsAlgebraic K K'] : Function.Surjective (Pl.res : Pl K' → Pl K) := by
  rintro ⟨v, hv⟩
  obtain ⟨A, h, ρ', h1, h2⟩ := exists_ext (K' := K') (ring hv) (resid hv) (cst hv) (resid_cst hv)
  have hA : ∀ c : ℂ, algebraMap ℂ K' c ∈ A := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ K K', ← coe_cst hv]
    exact h _
  have hc : ∀ c : ℂ, ρ' ⟨_, hA c⟩ = c := fun c => by
    have e : (⟨_, hA c⟩ : A) = ⟨_, h (cst hv c)⟩ :=
      Subtype.ext (IsScalarTower.algebraMap_apply ℂ K K' c)
    rw [e, h1, resid_cst]
  refine ⟨⟨ofVal A ρ', isPlace_ofVal A ρ' hA hc h2⟩, Subtype.ext (funext fun a => ?_)⟩
  show ofVal A ρ' (algebraMap K K' a) = v a
  by_cases ma : a ∈ ring hv
  · rw [ofVal_mem A ρ' (h ⟨a, ma⟩), h1, coe_resid]
  · have hva : v a = OnePoint.infty := not_not.1 ma
    have h0 : a ≠ 0 := fun e => ma (e ▸ zero_mem _)
    have mi : a⁻¹ ∈ ring hv := ((ring hv).mem_or_inv_mem a).resolve_left ma
    have hz : resid hv ⟨a⁻¹, mi⟩ = 0 := by
      by_contra hn
      exact ma (by simpa using inv_mem_of_resid hv ⟨a⁻¹, mi⟩ hn)
    rw [hva]
    refine ofVal_not_mem A ρ' fun m => ?_
    have e : (⟨_, h ⟨a⁻¹, mi⟩⟩ : A) * ⟨_, m⟩ = 1 := Subtype.ext (by
      show algebraMap K K' a⁻¹ * algebraMap K K' a = 1
      rw [← map_mul, inv_mul_cancel₀ h0, map_one])
    have e2 := congrArg ρ' e
    rw [map_mul, h1, hz, zero_mul, map_one] at e2
    exact zero_ne_one e2

end PlaceRestrictionSurjective

theorem placesCompactHausdorff_holds : PlacesCompactHausdorff := fun K _ _ =>
  { toCompactSpace := PlaceTopology.compactSpace K, toT2Space := PlaceTopology.t2Space K }

theorem stPlRes : PlaceRestrictionContinuous := fun K K' _ _ _ _ _ _ =>
  ⟨PlaceTopology.continuous_res K K', fun _ => PlaceRestrictionSurjective.res_surjective K K'⟩

end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace PlaceCharpolyFormula
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly SpecializedMinpoly ClearedDenominatorRoots SheetFunctionAlgebra SheetPlaceContinuity SheetExhaustion SheetHolomorphy

section ff
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

lemma gen_inj {c : ℂ} (hg : GoodAt K c) {t s : Pl K} (ht : t.z = (c : OnePoint ℂ)) (hs : s.z = (c : OnePoint ℂ))
    (h : t.1 (ratFuncPowerBasis K).gen = s.1 (ratFuncPowerBasis K).gen) : t = s := by
  obtain ⟨V, hVo, hcV, -, S, hS⟩ := cover hg
  obtain ⟨m, hm, -⟩ := sheets_exhaust S hS ⟨c, hcV⟩ t ht
  obtain ⟨n, hn, -⟩ := sheets_exhaust S hS ⟨c, hcV⟩ s hs
  have e : (S m).ψ c = (S n).ψ c := by
    have := h; rw [← hm, ← hn, sheet_gen, sheet_gen] at this; exact OnePoint.coe_injective this
  rw [← hm, ← hn, hS c hcV m n e]

lemma val_eq_coe_complexValue {t : Pl K} {a : K} {x : ℂ} (h : t.1 a = x) : t.1 a = ((t.cv a : ℂ) : OnePoint ℂ) := by
  unfold Pl.cv Pl.val; rw [h]; rfl

lemma fin_val {c : ℂ} {t : Pl K} (ht : t.z = (c : OnePoint ℂ)) (a : K) (hP : RegAt c (generatorMinpoly K))
    (ha : RegAt c (coordP K a)) : t.val a = ((t.cv a : ℂ) : OnePoint ℂ) := by
  obtain ⟨w, hw, -⟩ := v_gen t ht hP
  have := v_aeval t ht _ hw _ ha
  rw [aeval_coordP] at this
  exact val_eq_coe_complexValue this

theorem places_compute_charpoly : PlaceSpaceProperties.PlacesComputeCharpoly K := by
  intro e
  classical
  set M := Algebra.leftMulMatrix (ratFuncPowerBasis K).basis e
  have hfin : ({c : ℂ | ¬ GoodAt K c} ∪ {c | ¬ RegAt c (coordP K e)} ∪ ⋃ i, ⋃ j, {c | M i j ∉ locAt c}).Finite :=
    ((bad_finite' K).union (bad_set_finite _)).union (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      bad_finite _)
  refine ⟨hfin.toFinset, fun c hc σ hσ hz => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_not] at hc
  obtain ⟨⟨hg, he⟩, hM⟩ := hc
  have hdim := dim_eq K
  set σ' : Fin (ratFuncPowerBasis K).dim → Pl K := fun k => σ (Fin.cast hdim k)
  set w : Fin (ratFuncPowerBasis K).dim → ℂ := fun k => (σ' k).cv (ratFuncPowerBasis K).gen
  set d : Fin (ratFuncPowerBasis K).dim → ℂ := fun k => (σ' k).cv e
  have hw : ∀ k, (σ' k).1 (ratFuncPowerBasis K).gen = ((w k : ℂ) : OnePoint ℂ) := fun k => by
    obtain ⟨x, hx, -⟩ := v_gen (σ' k) (hz _) hg.1
    exact val_eq_coe_complexValue hx
  have hd : ∀ k, (σ' k).1 e = ((d k : ℂ) : OnePoint ℂ) := fun k => fin_val (hz _) e hg.1 he
  have hwinj : Function.Injective w := fun k l hkl => by
    have := gen_inj hg (hz (Fin.cast hdim k)) (hz (Fin.cast hdim l))
      (by show (σ' k).1 _ = (σ' l).1 _; rw [hw, hw, hkl])
    exact Fin.cast_injective _ (hσ this)
  have hW : IsUnit (Matrix.vandermonde w).det := by
    rw [isUnit_iff_ne_zero]; exact Matrix.det_vandermonde_ne_zero_iff.2 hwinj
  have hid : Matrix.vandermonde w * Matrix.of (fun i j => evAt c ⟨M i j, hM i j⟩) = Matrix.diagonal d * Matrix.vandermonde w := by
    ext k j
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
    have hsum : e * (ratFuncPowerBasis K).gen ^ (j : ℕ) = ∑ i, algebraMap (RatFunc ℂ) K (M i j) * (ratFuncPowerBasis K).gen ^ (i : ℕ) := by
      conv_lhs => rw [← (ratFuncPowerBasis K).basis.sum_repr (e * (ratFuncPowerBasis K).gen ^ (j : ℕ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMij : M i j = (ratFuncPowerBasis K).basis.repr (e * (ratFuncPowerBasis K).basis j) i := by
        simp only [M, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
      rw [Algebra.smul_def, hMij, PowerBasis.coe_basis]
    have h1 := v_mul (σ' k) (hd k) (v_pow (σ' k) (hw k) j)
    have h2 := v_sum (σ' k) Finset.univ _ (fun i => evAt c ⟨M i j, hM i j⟩ * w k ^ (i : ℕ))
      (fun i _ => v_mul (σ' k) (v_rat (σ' k) (hz _) ⟨M i j, hM i j⟩) (v_pow (σ' k) (hw k) i))
    rw [← hsum, h1] at h2
    rw [OnePoint.coe_injective h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.vandermonde_apply, mul_comm]
  obtain ⟨hc1, hc2⟩ := CharpolyEvaluation.stCharEval (Fin (ratFuncPowerBasis K).dim) c M hM _ d hW hid
  have hprod : ∏ k, (X - C (d k)) = ∏ k, (X - C ((σ k).cv e)) :=
    Fintype.prod_equiv (finCongr hdim) _ _ (fun _ => rfl)
  have hsum : ∑ k, d k = ∑ k, (σ k).cv e := Fintype.sum_equiv (finCongr hdim) _ _ (fun _ => rfl)
  refine ⟨fun k => fin_val (hz k) e hg.1 he, fun j => ?_, ?_⟩
  · obtain ⟨h, hh⟩ := hc1 j; exact ⟨h, hh.trans (by rw [hprod])⟩
  · obtain ⟨h, hh⟩ := hc2
    rw [Algebra.trace_eq_matrix_trace (ratFuncPowerBasis K).basis e]
    exact ⟨h, hh.trans hsum⟩

end ff
end PlaceCharpolyFormula
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
namespace SheetIndicator₃
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]

open scoped Classical in
def sheetIndicator {ι : Type} {U : Set ℂ} (σ : ι → U → Pl K) (W : Set ℂ) (k : ι) (t : Pl K) : ℂ :=
  if ∃ u : U, (u : ℂ) ∈ W ∧ σ k u = t then 1 else 0

omit [IsScalarTower ℂ (RatFunc ℂ) K] in
theorem sheetIndicator_sec {ι : Type} [DecidableEq ι] {U : Set ℂ} {σ : ι → U → Pl K} {W : Set ℂ}
    (hz : ∀ k u, (σ k u).z = ((u : ℂ) : OnePoint ℂ))
    (hu : ∀ (t : Pl K) (u : U), t.z = ((u : ℂ) : OnePoint ℂ) → ∃! k, σ k u = t)
    (k l : ι) (u : U) (huW : (u : ℂ) ∈ W) :
    sheetIndicator σ W k (σ l u) = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl, sheetIndicator, if_pos ⟨u, huW, rfl⟩]
  · rw [if_neg hkl, sheetIndicator, if_neg]
    rintro ⟨v, -, hv⟩
    have h1 : ((v : ℂ) : OnePoint ℂ) = ((u : ℂ) : OnePoint ℂ) := by
      rw [← hz k v, hv, hz l u]
    have h2 : v = u := Subtype.ext (OnePoint.coe_injective h1)
    subst h2
    exact hkl ((hu (σ l v) v (hz l v)).unique hv rfl)

omit [IsScalarTower ℂ (RatFunc ℂ) K] in
theorem sheetIndicator_hol {ι : Type} [Finite ι] [T2Space (Pl K)] {U : Set ℂ} {σ : ι → U → Pl K} {W W' : Set ℂ}
    (hσ : ∀ k, Continuous (σ k)) (hz : ∀ k u, (σ k u).z = ((u : ℂ) : OnePoint ℂ))
    (hu : ∀ (t : Pl K) (u : U), t.z = ((u : ℂ) : OnePoint ℂ) → ∃! k, σ k u = t)
    (hWU : W ⊆ U) (hW' : W' ⊆ W) (k : ι) : HolOn K W' (sheetIndicator σ W k) := by
  classical
  intro V τ hV hVW hτ hτz c hc
  have hVU : V ⊆ U := fun x hx => hWU (hW' (hVW hx))
  let inc : V → U := Set.inclusion hVU
  have hinc : Continuous inc := continuous_inclusion hVU
  obtain ⟨k₀, hk₀, -⟩ := hu (τ ⟨c, hc⟩) (inc ⟨c, hc⟩) (hτz ⟨c, hc⟩)
  have hcl : IsClosed (⋃ l ∈ {l : ι | l ≠ k₀}, {v : V | τ v = σ l (inc v)}) :=
    (Set.toFinite _).isClosed_biUnion fun l _ => isClosed_eq hτ ((hσ l).comp hinc)
  have hmem : (⟨c, hc⟩ : V) ∈ (⋃ l ∈ {l : ι | l ≠ k₀}, {v : V | τ v = σ l (inc v)})ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro l hl h
    have h' : τ ⟨c, hc⟩ = σ l (inc ⟨c, hc⟩) := h
    exact hl ((hu _ _ (hτz ⟨c, hc⟩)).unique h'.symm hk₀)
  have hev : ∀ᶠ v in 𝓝 (⟨c, hc⟩ : V), τ v = σ k₀ (inc v) := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with v hv
    obtain ⟨l, hl, -⟩ := hu (τ v) (inc v) (hτz v)
    by_cases hlk : l = k₀
    · exact hlk ▸ hl.symm
    · exact absurd (mem_iUnion₂.2 ⟨l, hlk, hl.symm⟩) hv
  have hval : ∀ᶠ v in 𝓝 (⟨c, hc⟩ : V), sheetIndicator σ W k (τ v) = if k = k₀ then 1 else 0 := by
    filter_upwards [hev] with v hv
    rw [hv]
    exact sheetIndicator_sec hz hu k k₀ (inc v) (hW' (hVW v.2))
  have hmap : ∀ᶠ d in 𝓝 c, ∀ hd : d ∈ V, sheetIndicator σ W k (τ ⟨d, hd⟩) = if k = k₀ then 1 else 0 := by
    have h := hV.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨c, hc⟩ : V)
    have h2 : ∀ᶠ d in map Subtype.val (𝓝 (⟨c, hc⟩ : V)),
        ∀ hd : d ∈ V, sheetIndicator σ W k (τ ⟨d, hd⟩) = if k = k₀ then 1 else 0 := by
      rw [eventually_map]
      filter_upwards [hval] with v hv _
      exact hv
    rw [h] at h2
    exact h2
  have hcst : (fun d => if h : d ∈ V then sheetIndicator σ W k (τ ⟨d, h⟩) else 0) =ᶠ[𝓝 c]
      fun _ => if k = k₀ then (1 : ℂ) else 0 := by
    filter_upwards [hmap, hV.mem_nhds hc] with d hd hdV
    rw [dif_pos hdV]
    exact hd hdV
  exact ((differentiableAt_const _).congr_of_eventuallyEq hcst).differentiableWithinAt

theorem vec_zero {n : ℕ} (A M : Fin n → Fin n → ℂ)
    (h : ∀ k l, ∑ i, M k i * A l i = if k = l then 1 else 0) (x : Fin n → ℂ)
    (hx : ∀ l, ∑ i, x i * A l i = 0) : x = 0 := by
  have h1 : Matrix.of M * (Matrix.of A).transpose = 1 := by
    ext k l
    simpa [Matrix.mul_apply, Matrix.one_apply] using h k l
  have h2 : (Matrix.of A).transpose * Matrix.of M = 1 := mul_eq_one_comm.1 h1
  have h3 : (Matrix.of M).transpose * Matrix.of A = 1 := by
    have := congrArg Matrix.transpose h2
    simpa [Matrix.transpose_mul] using this
  have h4 : (Matrix.of A).mulVec x = 0 := by
    ext l
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hx l
  calc x = ((Matrix.of M).transpose * Matrix.of A).mulVec x := by rw [h3, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]

end SheetIndicator₃

theorem phLin : BasisIndependentOnFibres := by
  intro K _ _ _ _ _ hCH hCov hCoef b
  classical
  obtain ⟨R, hR, -⟩ := hCov
  refine ⟨R, fun c₁ hc₁ => ?_⟩
  obtain ⟨U, hU, σ, hσ, hz, hu⟩ := hR c₁ hc₁
  have hF : ∀ k, ∃ m : Fin (Module.finrank (RatFunc ℂ) K) → ℂ → ℂ, ∃ R' : Finset ℂ,
      ∀ (t : Pl K) (c : ℂ), c ∈ interior U → c ∉ R' → t.z = (c : OnePoint ℂ) →
        SheetIndicator₃.sheetIndicator σ (interior U) k t = ∑ i, m i c * t.cv (b i) := by
    intro k
    obtain ⟨m, -, R', h⟩ := hCoef b (interior U) ∅ (SheetIndicator₃.sheetIndicator σ (interior U) k) isOpen_interior
      (SheetIndicator₃.sheetIndicator_hol hσ hz hu interior_subset sdiff_subset k)
      ⟨1, one_ne_zero, fun C _ _ => ⟨1, fun t c _ _ => by
        unfold SheetIndicator₃.sheetIndicator
        split_ifs <;> simp⟩⟩
    exact ⟨m, R', h⟩
  choose m R' hm using hF
  refine ⟨interior U, interior_mem_nhds.2 hU, Finset.univ.biUnion R', fun c hcV hcE x hx => ?_⟩
  have hcU : c ∈ U := interior_subset hcV
  refine SheetIndicator₃.vec_zero (fun l i => (σ l ⟨c, hcU⟩).cv (b i)) (fun k i => m k i c) (fun k l => ?_) x
    (fun l => hx _ (hz l ⟨c, hcU⟩))
  have hck : c ∉ R' k := fun h => hcE (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, h⟩)
  rw [← hm k _ c hcV hck (hz l ⟨c, hcU⟩)]
  exact SheetIndicator₃.sheetIndicator_sec hz hu k l ⟨c, hcU⟩ hcV
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace PsO
open RationalLocalFactorization RationalPlaceValues

lemma coeff_bd {ι : Type*} (a : ι → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (s : Finset ι) :
    ∀ j, ‖(∏ k ∈ s, (X - C (a k))).coeff j‖ ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, sub_mul, coeff_sub, coeff_C_mul, pow_succ]
    have h1 : ‖(X * ∏ k ∈ s, (X - C (a k))).coeff j‖ ≤ 2 ^ s.card := by
      cases j with
      | zero => rw [coeff_X_mul_zero]; simp
      | succ j => rw [coeff_X_mul]; exact ih j
    have h2 : ‖a i * (∏ k ∈ s, (X - C (a k))).coeff j‖ ≤ 1 * 2 ^ s.card := by
      rw [norm_mul]; exact mul_le_mul (ha i) (ih j) (norm_nonneg _) zero_le_one
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 ^ s.card + 1 * 2 ^ s.card := add_le_add h1 h2
      _ = 2 ^ s.card * 2 := by ring

lemma eval_one_bd {N : ℕ} (a : Fin N → ℂ) (ha : ∀ k, ‖a k‖ < 1 / 4) :
    (3 / 4 : ℝ) ^ N ≤ ‖(∏ k, (X - C (a k))).eval 1‖ := by
  rw [eval_prod, norm_prod]
  calc (3 / 4 : ℝ) ^ N = ∏ _k : Fin N, (3 / 4 : ℝ) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun k _ => by
        rw [eval_sub, eval_X, eval_C]
        have := norm_sub_norm_le (1 : ℂ) (a k)
        rw [norm_one] at this; linarith [ha k]

lemma eval_one_sum {N : ℕ} (a : Fin N → ℂ) :
    (∏ k, (X - C (a k))).eval 1 = ∑ j ∈ Finset.range (N + 1), (∏ k, (X - C (a k))).coeff j := by
  have hd : (∏ k, (X - C (a k))).natDegree < N + 1 := by
    have := natDegree_prod_le (s := Finset.univ) (f := fun k : Fin N => X - C (a k))
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at this
    omega
  rw [eval_eq_sum_range' hd 1]
  simp

section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

def chPoly (e : K) : (RatFunc ℂ)[X] := (Algebra.leftMulMatrix (RegularAtMinpoly.ratFuncPowerBasis K).basis e).charpoly

omit [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K] in
lemma chPoly_natDeg (e : K) : (chPoly K e).natDegree = Module.finrank (RatFunc ℂ) K := by
  rw [chPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, RegularAtMinpoly.dim_eq]

omit [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K] in
lemma chPoly_aeval (e : K) : ∑ j ∈ Finset.range (Module.finrank (RatFunc ℂ) K + 1),
    algebraMap (RatFunc ℂ) K ((chPoly K e).coeff j) * e ^ j = 0 := by
  have h : aeval e (chPoly K e) = 0 := by
    apply Algebra.leftMulMatrix_injective (RegularAtMinpoly.ratFuncPowerBasis K).basis
    rw [map_zero, ← Polynomial.aeval_algHom_apply]; exact Matrix.aeval_self_charpoly _
  rw [aeval_eq_sum_range, chPoly_natDeg] at h
  simpa only [Algebra.smul_def] using h

lemma at_good {c : ℂ} (e : K) (s : Pl K) (hs : s.z = c) (a : Fin (Module.finrank (RatFunc ℂ) K) → ℂ)
    (ha : ∀ k, ‖a k‖ < 1 / 4)
    (hco : ∀ j, ∃ h : (chPoly K e).coeff j ∈ locAt c, evAt c ⟨_, h⟩ = (∏ k, (X - C (a k))).coeff j) :
    (∀ j, s.1 (algebraMap (RatFunc ℂ) K ((chPoly K e).coeff j)) ∈
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 (2 ^ Module.finrank (RatFunc ℂ) K)) ∧
    s.1 (algebraMap (RatFunc ℂ) K (∑ j ∈ Finset.range (Module.finrank (RatFunc ℂ) K + 1), (chPoly K e).coeff j)) ∉
      ((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 ((3 / 4) ^ Module.finrank (RatFunc ℂ) K) := by
  choose h hv using hco
  have hval : ∀ j, s.1 (algebraMap (RatFunc ℂ) K ((chPoly K e).coeff j)) =
      (((∏ k, (X - C (a k))).coeff j : ℂ) : OnePoint ℂ) := fun j => by
    rw [← hv j]; exact v_rat s hs ⟨_, h j⟩
  refine ⟨fun j => ⟨_, ?_, (hval j).symm⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    simpa using coeff_bd a (fun k => (ha k).le.trans (by norm_num)) Finset.univ j
  · rw [map_sum, v_sum s _ _ _ fun j _ => hval j, ← eval_one_sum]
    rintro ⟨u, hu, he⟩
    rw [OnePoint.coe_injective he, Metric.mem_ball, dist_zero_right] at hu
    exact absurd (eval_one_bd a ha) (not_le.2 hu)

end ff
end PsO
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace PsO
open RationalLocalFactorization RationalPlaceValues

variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

omit [Algebra (RatFunc ℂ) K] [IsScalarTower ℂ (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K] in
lemma cont_val (a : K) : Continuous fun s : Pl K => s.1 a :=
  (continuous_apply a).comp continuous_subtype_val

lemma eventually_notMem_finite_onePoint {r : OnePoint ℂ} {F : Set (OnePoint ℂ)} (hF : F.Finite) : ∀ᶠ x in 𝓝[≠] r, x ∉ F := by
  have h1 : (F \ {r})ᶜ ∈ 𝓝 r := ((hF.subset Set.sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hxr
  exact fun hxF => hx ⟨hxF, hxr⟩

variable (K) in
theorem stLemO : PlaceSpaceProperties.StLemO K := by
  intro hC hCP hGF t V hV
  classical
  by_contra hbad
  rw [not_eventually] at hbad
  obtain ⟨V', hV'V, hV'o, htV'⟩ := mem_nhds_iff.1 hV
  have hZ := fib_finite (K := K) t.z
  obtain ⟨e, he⟩ := PlaceFibreCardinality.exists_dual hZ.toFinset (t := t) (by simp)
  have ht1 : t.1 e = ((1 : ℂ) : OnePoint ℂ) := by simpa using he t (by simp)
  have hs0 : ∀ s : Pl K, s.z = t.z → s ≠ t → s.1 e = ((0 : ℂ) : OnePoint ℂ) := fun s hs hst => by
    simpa [hst] using he s (by simpa using hs)
  have hBo : IsOpen (((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 (1 / 4)) :=
    OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  set W : Set (Pl K) := V' ∪ (fun s : Pl K => s.1 e) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 (1 / 4))
    with hW
  have hWo : IsOpen W := hV'o.union (hBo.preimage (cont_val e))
  set zC : Set (OnePoint ℂ) := (fun s : Pl K => s.z) '' Wᶜ with hzCdef
  have hzC : IsClosed zC :=
    (hWo.isClosed_compl.isCompact.image (cont_val (zc K) : Continuous fun s : Pl K => s.z)).isClosed
  have hrC : t.z ∉ zC := by
    rintro ⟨s, hsW, hsr⟩
    apply hsW
    by_cases hst : s = t
    · exact Or.inl (hst ▸ htV')
    · exact Or.inr ⟨0, Metric.mem_ball_self (by norm_num), (hs0 s hsr hst).symm⟩
  obtain ⟨R1, hR1⟩ := hCP e
  obtain ⟨R2, hR2⟩ := hGF
  have hF : (insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' ↑(R1 ∪ R2))).Finite :=
    ((R1 ∪ R2).finite_toSet.image _).insert _
  have hfr : ∃ᶠ x in 𝓝[≠] t.z, x ∉ zC ∧ x ∉ insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' ↑(R1 ∪ R2)) ∧
      ¬ ∃ s ∈ V, s.z = x := by
    have h1 : ∀ᶠ x in 𝓝[≠] t.z, x ∉ zC := nhdsWithin_le_nhds (hzC.isOpen_compl.mem_nhds hrC)
    exact (hbad.and_eventually (h1.and (eventually_notMem_finite_onePoint hF))).mono fun x ⟨h, h1, h2⟩ => ⟨h1, h2, h⟩
  set P : Set (Pl K) := (⋂ j, (fun s : Pl K => s.1 (algebraMap (RatFunc ℂ) K ((chPoly K e).coeff j))) ⁻¹'
      (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 (2 ^ Module.finrank (RatFunc ℂ) K))) ∩
    ((fun s : Pl K => s.1 (algebraMap (RatFunc ℂ) K
      (∑ j ∈ Finset.range (Module.finrank (RatFunc ℂ) K + 1), (chPoly K e).coeff j))) ⁻¹'
      (((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 ((3 / 4) ^ Module.finrank (RatFunc ℂ) K)))ᶜ with hPdef
  have hPc : IsClosed P := by
    refine (isClosed_iInter fun j => ?_).inter ?_
    · exact ((isCompact_closedBall 0 _).image OnePoint.continuous_coe).isClosed.preimage (cont_val _)
    · exact ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).preimage (cont_val _)).isClosed_compl
  have hgood : ∀ x, (x ∉ zC ∧ x ∉ insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' ↑(R1 ∪ R2)) ∧
      ¬ ∃ s ∈ V, s.z = x) → ∃ s : Pl K, s.z = x ∧ s ∈ P := by
    rintro x ⟨hxC, hxF, hxV⟩
    induction x using OnePoint.rec with
    | infty => exact absurd (Set.mem_insert _ _) hxF
    | coe c =>
      have hc1 : c ∉ R1 := fun h => hxF (Or.inr ⟨c, by simp [h], rfl⟩)
      have hc2 : c ∉ R2 := fun h => hxF (Or.inr ⟨c, by simp [h], rfl⟩)
      obtain ⟨σ, hσi, hσz⟩ := hR2 c hc2
      obtain ⟨hval, hco, -⟩ := hR1 c hc1 σ hσi hσz
      have hsm : ∀ k, ‖(σ k).cv e‖ < 1 / 4 := by
        intro k
        have hWk : σ k ∈ W := by
          by_contra h; exact hxC ⟨σ k, h, hσz k⟩
        rcases hWk with h | ⟨u, hu, hue⟩
        · exact absurd ⟨σ k, hV'V h, hσz k⟩ hxV
        · have : (σ k).cv e = u := (OnePoint.coe_injective (hue.trans (hval k))).symm
          rw [this]; simpa using hu
      have hpos : 0 < Module.finrank (RatFunc ℂ) K := Module.finrank_pos
      obtain ⟨h1, h2⟩ := at_good K e (σ ⟨0, hpos⟩) (hσz _) (fun k => (σ k).cv e) hsm hco
      exact ⟨σ ⟨0, hpos⟩, hσz _, Set.mem_iInter.2 h1, h2⟩
  have : Nonempty (Pl K) := ⟨t⟩
  choose! f hf using hgood
  set G := 𝓝[≠] t.z ⊓ 𝓟 {x | x ∉ zC ∧ x ∉ insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' ↑(R1 ∪ R2)) ∧
      ¬ ∃ s ∈ V, s.z = x} with hGdef
  have hGne : NeBot G := frequently_iff_neBot.1 hfr
  have hG : {x | x ∉ zC ∧ x ∉ insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' ↑(R1 ∪ R2)) ∧
      ¬ ∃ s ∈ V, s.z = x} ∈ G := mem_inf_of_right (mem_principal_self _)
  obtain ⟨s', -, hs'⟩ := isCompact_univ.exists_clusterPt (f := G.map f) (by simp)
  have hs'z : s'.z = t.z := by
    have ht : Tendsto (fun s : Pl K => s.z) (G.map f) (𝓝 t.z) := by
      rw [tendsto_map'_iff]
      exact (tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds)).congr'
        (eventually_of_mem hG fun x hx => (hf x hx).1.symm)
    exact eq_of_nhds_neBot (hs'.map (cont_val (zc K)).continuousAt ht).neBot
  have hs'P : s' ∈ P := by
    have : G.map f ≤ 𝓟 P := le_principal_iff.2 (mem_map.2 (mem_of_superset hG fun x hx => (hf x hx).2))
    exact hPc.closure_eq ▸ mem_closure_iff_clusterPt.2 (hs'.mono this)
  have htP : ∀ q : RatFunc ℂ, t.1 (algebraMap (RatFunc ℂ) K q) = s'.1 (algebraMap (RatFunc ℂ) K q) :=
    fun q => val_eq hs'z.symm q
  obtain ⟨h1, h2⟩ := hs'P
  have hfinj : ∀ j, ∃ u : ℂ, t.1 (algebraMap (RatFunc ℂ) K ((chPoly K e).coeff j)) = u := fun j => by
    obtain ⟨u, -, hu⟩ := Set.mem_iInter.1 h1 j
    exact ⟨u, (htP _).trans hu.symm⟩
  choose u hu using hfinj
  have h0 := v_sum t (Finset.range (Module.finrank (RatFunc ℂ) K + 1)) _ _
    fun j _ => v_mul t (hu j) (v_pow t ht1 j)
  rw [chPoly_aeval, v_zero] at h0
  simp only [one_pow, mul_one] at h0
  apply h2
  rw [Set.mem_preimage, ← htP, map_sum, v_sum t _ _ _ fun j _ => hu j]
  exact ⟨0, Metric.mem_ball_self (by positivity), h0⟩

end PsO
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
  [FiniteDimensional (RatFunc ℂ) K]

theorem stCov : StCov K := PlaceCoveringGoodFibres.stCovW K
theorem stCoefL : StCoefL K := (FibreSumCoefficients.stCoefFrom (K := K) (stCov K) PlaceCharpolyFormula.places_compute_charpoly).1
theorem stCoefG : StCoefG K := (FibreSumCoefficients.stCoefFrom (K := K) (stCov K) PlaceCharpolyFormula.places_compute_charpoly).2
theorem lemOPs : PlaceSpaceProperties.PlaceIsLimitOfNearbyPlaces K :=
  PsO.stLemO (K := K) (placesCompactHausdorff_holds K) PlaceCharpolyFormula.places_compute_charpoly (PlaceCoveringGoodFibres.stGoodFibW K)
theorem stOpenZ : StOpenZ K := PlaceIndicator.stOpenFrom (K := K) (lemOPs K) (PsI.stFibreInf (K := K))
theorem stConnK : StConnK K := PlaceIndicator.stConnFrom (K := K) (stCoefG K) (stCov K) (lemOPs K)

end ff
end UniformisedCohomology
end
end
