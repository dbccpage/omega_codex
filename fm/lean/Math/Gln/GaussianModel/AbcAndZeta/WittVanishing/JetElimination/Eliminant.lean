import Gln.ForMathlib.Combinatorics.WeightedSimplex
import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds
import Gln.ForMathlib.LinearAlgebra.Determinant.Pivoting
import Gln.ForMathlib.LinearAlgebra.Rank.Basic
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetElimination.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial

noncomputable section

def MvPolynomial.coeffDet {σ R : Type*} [CommRing R] [DecidableEq σ]
    (s : Finset (σ →₀ ℕ)) : MultilinearMap R (fun _ : s ↦ MvPolynomial σ R) R :=
  Matrix.detRowAlternating.toMultilinearMap.compLinearMap fun _ ↦
    LinearMap.pi fun β : s ↦ lcoeff R β.1

namespace WittJet

variable {p : ℕ} {ι K : Type} [Field K] {dep : ι → ℕ} {S : Set (WittIndex dep)}
  {F : JetRing K dep} {γ : ℕ} {α β : ↥Sᶜ →₀ ℕ}

variable (p) in
abbrev outerWeight : (↥Sᶜ →₀ ℕ) →+ ℕ := Finsupp.weight fun v ↦ coordWeight p dep (1 : ι → ℕ) v.1

variable (K) in
abbrev outerMonomial (α : ↥Sᶜ →₀ ℕ) : JetRing K dep := monomial (α.mapDomain (↑)) 1

theorem outerMonomial_mem (le : outerWeight p α ≤ γ) :
    outerMonomial K α ∈ totalWeightLE p K dep γ := by
  simpa [weightLE, Finsupp.weight_mapDomain] using le

theorem mem_span_outerMonomial (hF : F ∈ totalWeightLE p K dep γ) :
    F ∈ Submodule.span (supported K S)
      (outerMonomial K '' {α : ↥Sᶜ →₀ ℕ | outerWeight p α ≤ γ}) := by
  classical
  rw [CompatibilityTheory.MvPolynomial.as_sum F]
  refine sum_mem fun a ha ↦ ?_
  obtain ⟨α, hα⟩ : ∃ α : ↥Sᶜ →₀ ℕ, α.mapDomain (↑) = a.filter (· ∉ S) :=
    (Finsupp.mem_range_mapDomain_iff _ Subtype.val_injective _).2 (by simp +contextual)
  have split : a.filter (· ∈ S) + α.mapDomain (↑) = a := by rw [hα, Finsupp.filter_add_filter_not]
  have inner : monomial (a.filter (· ∈ S)) (F.coeff a) ∈ supported K S := by
    simp [mem_supported, vars_monomial (CompatibilityTheory.MvPolynomial.mem_support_iff.1 ha), Set.subset_def]
  have weight_le := mem_weightLE.1 hF a ha
  rw [← split, map_add, Finsupp.weight_mapDomain] at weight_le
  rw [← mul_one (F.coeff a), ← congrArg (monomial · _) split, ← monomial_mul_monomial]
  exact Submodule.smul_mem _ (⟨_, inner⟩ : supported K S)
    (Submodule.subset_span ⟨_, le_of_add_le_right weight_le, rfl⟩)

variable [Fact p.Prime]

variable (p K S) in
def partialTaylor : JetRing K dep →ₐ[K] MvPolynomial ↥Sᶜ (JetRing K dep) :=
  ((killCompl Subtype.val_injective).restrictScalars K).comp (taylor p K dep)

theorem coeff_partialTaylor (F : JetRing K dep) (β : ↥Sᶜ →₀ ℕ) :
    (partialTaylor p K S F).coeff β = hasseDeriv p K (β.mapDomain Subtype.val) F :=
  coeff_killCompl _

theorem partialTaylor_eq_C (hS : IsLowerSet S) (hF : F ∈ supported K S) :
    partialTaylor p K S F = C F := by
  let A := (killCompl (R := JetRing K dep)
      (Subtype.val_injective (p := (· ∈ Sᶜ)))).equalizer (aeval 0)
  have mem : taylor p K dep F ∈ A.restrictScalars K := taylor_mem_subalgebra_of_mem_supported hS hF
    (fun v _ ↦ A.algebraMap_mem (X v)) fun v hv ↦ by simp [A, killCompl, hv]
  simpa [A, taylor, constantCoeff_translate, eval_genericWittPoint, -aeval_eq_bind₁] using! mem

theorem coeff_partialTaylor_outerMonomial (le : outerWeight p α ≤ outerWeight p β) :
    (partialTaylor p K S (outerMonomial K α)).coeff β = (monomial α 1).coeff β := by
  rw [coeff_partialTaylor,
    hasseDeriv_eq_C_of_le_monomialWeight (outerMonomial_mem le) (Finsupp.weight_mapDomain ..).ge,
    outerMonomial, ← rename_monomial, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective, ← CompatibilityTheory.MvPolynomial.coeff_map,
    map_monomial, map_one]

theorem outerWeight_le_of_mem_support (hF : F ∈ totalWeightLE p K dep γ)
    (hβ : β ∈ (partialTaylor p K S F).support) : outerWeight p β ≤ γ :=
  (Finsupp.weight_mapDomain ..).ge.trans
    (mem_weightLE.1 (translate_mem_weightLE bot_le (genericWittPoint p K dep) hF) _
      (by simpa [coeff_partialTaylor] using! hβ))

theorem partialTaylor_mul_monomial_mem_span {U : Submodule K (JetRing K dep)} {u} (hu : u ∈ U)
    (le : outerWeight p α ≤ γ) (b : JetRing K dep) : partialTaylor p K S u * monomial α b ∈
      Submodule.span (JetRing K dep) (partialTaylor p K S '' (U * totalWeightLE p K dep γ :)) := by
  classical
  induction eq : outerWeight p α using Nat.strong_induction_on generalizing α b with | _ n ih
  let y := b • partialTaylor p K S (outerMonomial K α) - monomial α b
  have lighter (β) (hβ : β ∈ y.support) : outerWeight p β < outerWeight p α := lt_of_not_ge fun le ↦
    mem_support_iff.1 hβ (by simp [y, coeff_partialTaylor_outerMonomial le, coeff_monomial])
  have expand : partialTaylor p K S u * monomial α b =
      b • partialTaylor p K S (u * outerMonomial K α) - partialTaylor p K S u * y := by
    simp [y, mul_sub]
  rw [expand, y.as_sum, Finset.mul_sum]
  exact sub_mem (Submodule.smul_mem _ b
    (Submodule.subset_span ⟨_, Submodule.mul_mem_mul hu (outerMonomial_mem le), rfl⟩))
    (sum_mem fun β hβ ↦ ih _ ((lighter β hβ).trans_eq eq) ((lighter β hβ).le.trans le) _ rfl)

section Wronskian

variable [DecidableEq ↥Sᶜ] {s : Finset (↥Sᶜ →₀ ℕ)}

theorem coeffDet_partialTaylor_outerMonomial :
    coeffDet s (fun α ↦ partialTaylor p K S (outerMonomial K α.1)) = 1 := by
  refine (Matrix.blockTriangular_one.det_congr
    (b := fun α : s ↦ OrderDual.toDual (outerWeight p α.1)) fun α β le ↦ ?_).trans Matrix.det_one
  simp [coeff_partialTaylor_outerMonomial le, coeff_monomial, Matrix.one_apply]

theorem coeffDet_partialTaylor_mem_supported (hS : IsLowerSet S) {P : s → JetRing K dep}
    (hs : {α : ↥Sᶜ →₀ ℕ | outerWeight p α ≤ γ} = s) (hP : ∀ α, P α ∈ totalWeightLE p K dep γ) :
    coeffDet s (partialTaylor p K S ∘ P) ∈ supported K S := by
  choose a ha using fun α ↦ (Submodule.mem_span_image_finset_iff_exists_fun _).1
    (hs ▸ mem_span_outerMonomial (S := S) (hP α))
  let W (P : s → JetRing K dep) := Matrix.of fun α β : s ↦ (partialTaylor p K S (P α)).coeff β
  have factors : W P = (supported K S).val.mapMatrix (.of a) * W (outerMonomial K ·.1) := by
    ext α β : 1
    simp [W, ← ha, Subalgebra.smul_def, partialTaylor_eq_C hS (a α _).2, Matrix.mul_apply]
  have det_one : (W (outerMonomial K ·.1)).det = 1 := coeffDet_partialTaylor_outerMonomial
  show (W P).det ∈ supported K S
  rw [factors, Matrix.det_mul, det_one, mul_one, ← AlgHom.map_det]
  exact (Matrix.of a).det.2

end Wronskian

variable {Q u b : JetRing K dep} {θ : ℝ} {N d w c L : ℕ}

local notation "T" => partialTaylor p K S
local notation "A" => totalWeightLE p K dep
local notation "V" y:max => smallWherever p Q γ θ ((y : ℝ), (y / N : ℝ))

theorem coeff_partialTaylor_mul_mem_smallWherever (hN : 0 < N)
    (hd : (N + 2) * L ≤ d) (hu : u ∈ V (d - w)) (hb : b ∈ A w)
    (heavy : w ≤ outerWeight p α + L) (β : ↥Sᶜ →₀ ℕ) :
    (T u * monomial α b).coeff β ∈
      smallWherever p Q γ θ (d, if outerWeight p β ≤ L then L / N else 0) := by
  rw [CompatibilityTheory.MvPolynomial.coeff_mul_monomial', coeff_partialTaylor]
  refine ite_mem.2 ⟨fun α_le ↦ ?_, fun _ ↦ zero_mem _⟩
  obtain ⟨β, rfl⟩ := exists_add_of_le α_le
  rw [add_tsub_cancel_left, map_add]
  have mem : hasseDeriv p K (β.mapDomain (↑)) u * b ∈
      smallWherever p Q γ θ (d, (d - w) / N - outerWeight p β) := by
    simpa [Finsupp.weight_mapDomain] using SetLike.mul_mem_graded
      (hasseDeriv_mem_smallWherever (I := β.mapDomain (↑)) hu le_rfl le_rfl)
      (mem_smallWherever_of_weight_le hb)
  split_ifs with low
  ·
    have order_le : L + N * outerWeight p β + w ≤ d := by
      linarith [Nat.mul_le_mul_left N low, Nat.le_mul_of_pos_left (outerWeight p α) hN]
    refine smallWherever_anti ?_ mem
    grw [← order_le]
    exact le_of_eq (by push_cast; field)
  · exact mem_smallWherever_of_weight_le (mem_ball_weightValuation_natCast.1 mem.1)

section MinimalWeight

variable [DecidableEq ↥Sᶜ] {s : Finset (↥Sᶜ →₀ ℕ)} {w : s → ℕ}

variable (p S γ Q θ N d) in
private def cofactorWeights : Set (s → ℕ) :=
  {w | ∃ P, (∀ k, P k ∈ V (d - w k) * A (w k)) ∧ coeffDet s (T ∘ P) ≠ 0}

variable (hγ : 0 < γ) (hS : IsLowerSet S) (hF₀ : F ≠ 0) (hFS : F ∈ supported K S)
  (lightest : Minimal (· ∈ cofactorWeights p S γ Q θ N d) w)
include hγ hS hF₀ hFS lightest

private theorem coeffDet_eq_zero_of_add_le (hF : F ∈ V γ * A c) {u b : s → JetRing K dep}
    {α : s → ↥Sᶜ →₀ ℕ} (hu : ∀ k, u k ∈ V (d - w k)) (le : ∀ k, outerWeight p (α k) ≤ w k)
    {j : s} (room : outerWeight p (α j) + (γ + c) ≤ w j) :
    coeffDet s (fun k ↦ T (u k) * monomial (α k) (b k)) = 0 := by
  refine (coeffDet s).map_mem_of_mem_span (W := ⊥) (fun x hx ↦ ?_)
    fun k ↦ partialTaylor_mul_monomial_mem_span (p := p) (hu k) le_rfl (b k)
  choose P mem x_eq using hx
  obtain rfl : T ∘ P = x := funext x_eq
  have hP (k) : P k ∈ V (d - w k) * A (w k) := mul_le_mul_right (weightLE_mono (le k)) _ (mem k)
  obtain ⟨e, w_eq⟩ : ∃ e, w j = e + γ := Nat.exists_eq_add_of_le' (by lia)
  have lighter : F * P j ∈ V (d - e) * A e := by
    have small : V γ * V (d - w j) ≤ V (d - e) := Submodule.mul_le.2 fun _ hv _ hu ↦ by
      simpa [w_eq, ← add_div, ← sub_sub] using SetLike.mul_mem_graded hv hu
    have cofactors : A c * A (outerWeight p (α j)) ≤ A e :=
      Submodule.mul_le.2 fun _ hg _ hg' ↦ weightLE_mono (by lia) (mul_mem_weightLE hg hg')
    refine mul_le_mul' small cofactors ?_
    rw [mul_mul_mul_comm]
    exact Submodule.mul_mem_mul hF (mem j)
  have det_eq : coeffDet s (T ∘ Function.update P j (F * P j)) = F * coeffDet s (T ∘ P) := by
    rw [Function.comp_update, map_mul, partialTaylor_eq_C hS hFS, ← smul_eq_C_mul,
      MultilinearMap.map_update_smul, ← Function.comp_update]
    simp
  by_contra ne
  refine lightest.not_prop_of_lt (y := Function.update w j e) (by simpa [w_eq])
    ⟨_, fun k ↦ ?_, det_eq.trans_ne (mul_ne_zero hF₀ ne)⟩
  obtain rfl | ne := eq_or_ne k j
  · simpa using lighter
  · simpa [ne] using hP k

private theorem coeffDet_partialTaylor_mem_smallWherever (hF : F ∈ V γ * A c)
    (hN : 0 < N) (hL : L = γ + c) (hd : (N + 2) * L ≤ d) {P : s → JetRing K dep}
    (hP : ∀ k, P k ∈ V (d - w k) * A (w k)) :
    coeffDet s (T ∘ P) ∈
      smallWherever p Q γ θ (s.card * d, {β ∈ s | outerWeight p β ≤ L}.card * (L / N)) := by
  let rows k := {x | ∃ u ∈ V (d - w k), ∃ b ∈ A (w k), ∃ α,
    outerWeight p α ≤ w k ∧ T u * monomial α b = x}
  have expand (k) : T (P k) ∈ Submodule.span K (rows k) := by
    refine Submodule.mul_induction_on (hP k) (fun u hu g hg ↦ ?_) (by simp +contextual [add_mem])
    rw [map_mul, (T g).as_sum, Finset.mul_sum]
    simp only [coeff_partialTaylor]
    exact sum_mem fun α hα ↦ Submodule.subset_span
      ⟨u, hu, _, hasseDeriv_mem_totalWeightLE hg _, α, outerWeight_le_of_mem_support hg hα, rfl⟩
  refine ((coeffDet s).restrictScalars K).map_mem_of_mem_span (fun x hx ↦ ?_) expand
  choose u hu b hb α le x_eq using hx
  obtain rfl := funext x_eq
  by_cases! heavy : ∃ j, outerWeight p (α j) + L ≤ w j
  ·
    obtain ⟨j, room⟩ := heavy
    simp [coeffDet_eq_zero_of_add_le hγ hS hF₀ hFS lightest hF hu le (j := j) (by lia)]
  ·
    let η (β : ↥Sᶜ →₀ ℕ) : ℝ := if outerWeight p β ≤ L then L / N else 0
    have entry (k β : s) :
        (T (u k) * monomial (α k) (b k)).coeff β ∈ smallWherever p Q γ θ (d, η β) :=
      coeff_partialTaylor_mul_mem_smallWherever hN hd (hu k) (hb k) (heavy k).le β
    have sum_eq : {β ∈ s | outerWeight p β ≤ L}.card * (L / N) = ∑ β : s, η β := by
      simp [s.sum_attach η, η, Finset.sum_ite]
    simpa [sum_eq, ← prod_mk_sum] using! Matrix.det_mem_graded_sum_add_sum (smallWherever p Q γ θ)
      (r := 0) (c := fun β : s ↦ (d, η β)) (by simpa using entry)

end MinimalWeight

theorem exists_eliminant [Fintype ι] (hN : 0 < N) (hγ : 0 < γ) (hS : IsLowerSet S)
    (hF₀ : F ≠ 0) (hFS : F ∈ supported K S) (hF : F ∈ Ideal.span (V γ : Set _)) :
    ∃ y : ℕ, 0 < y ∧ ∃ R ∈ supported K S,
      R ≠ 0 ∧ R ∈ smallWherever p Q γ θ (y, y / (N + 2) ^ (Sᶜ.ncard + 2)) := by
  classical
  obtain ⟨c, hF⟩ : ∃ c, F ∈ V γ * A c := by
    obtain ⟨n, b, g, rfl⟩ := Submodule.mem_span_set'.mp hF
    choose y hy using fun k ↦ exists_mem_weightLE (coordWeight p dep (1 : ι → ℕ)) (b k)
    obtain ⟨c, le⟩ := Finite.exists_le y
    exact ⟨c, sum_mem fun k _ ↦ Submodule.mul_mem_mul_rev (g k).2 (weightLE_mono (le k) (hy k))⟩
  let L := γ + c
  let d := (N + 2) * L
  have hw (v : ↥Sᶜ) := coordWeight_one_ne_zero (p := p) v.1
  obtain ⟨s, hs⟩ := (Finsupp.finite_of_nat_weight_le _ hw d).exists_finset_coe
  have monomials (k : s) : outerMonomial K k.1 ∈ V (d - d) * A d := by
    simpa using! Submodule.mul_mem_mul (SetLike.one_mem_graded (smallWherever p Q γ θ))
      (outerMonomial_mem (hs.le k.2))
  obtain ⟨w, lightest⟩ := exists_minimal_of_wellFoundedLT (· ∈ cofactorWeights p S γ Q θ N d)
    ⟨fun _ : s ↦ d, _, monomials, coeffDet_partialTaylor_outerMonomial.trans_ne one_ne_zero⟩
  obtain ⟨P, hP, ne⟩ := lightest.prop
  have weight_le (k) : P k ∈ A d := by
    refine Submodule.mul_le.2 (fun u hu g hg ↦ ?_) (hP k)
    rw [← mem_ball_weightValuation_natCast] at hg ⊢
    simpa using Valuation.mul_mem_ball hu.1 hg
  have mem : coeffDet s (T ∘ P) ∈ supported K S :=
    coeffDet_partialTaylor_mem_supported hS hs.symm weight_le
  let low := {β ∈ s | outerWeight p β ≤ L}
  have small : coeffDet s (T ∘ P) ∈ smallWherever p Q γ θ (s.card * d, low.card * (L / N)) :=
    coeffDet_partialTaylor_mem_smallWherever hγ hS hF₀ hFS lightest hF hN rfl le_rfl hP
  have low_eq : (low : Set (↥Sᶜ →₀ ℕ)) = {β | outerWeight p β ≤ L} := by
    ext β
    simpa [low, ← Finset.mem_coe (s := s), hs] using
      (Nat.le_mul_of_pos_left _ (N + 1).succ_pos).trans'
  have share : s.card ≤ (N + 2) ^ Sᶜ.ncard * low.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hs, low_eq]
    exact Finsupp.ncard_weight_le_mul_le hw (N + 1).succ_pos L
  have card_pos : 0 < s.card := Finset.card_pos.2 ⟨0, by simp [← Finset.mem_coe, hs]⟩
  refine ⟨s.card * d, by positivity, _, mem, ne, ?_⟩
  rw [Nat.cast_mul]
  refine smallWherever_anti ?_ small
  calc (s.card * d / (N + 2) ^ (Sᶜ.ncard + 2) : ℝ)
    _ ≤ low.card * (L / (N + 2)) := by
        grw [share]
        exact le_of_eq (by push_cast [d]; field)
    _ ≤ low.card * (L / N) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)

end WittJet
