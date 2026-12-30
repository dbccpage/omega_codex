import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.MacaulayPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.GenericLinearFormHyperplaneSection
section
namespace FermatProofs.S_MvPolynomial_mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span

set_option autoImplicit false

namespace GotzmannLinearColon

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] {n : ℕ}

theorem decompose_eq (q : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) q d : MvPolynomial (Fin (n + 1)) K) =
      homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

theorem homogeneousComponent_mul_add {G : MvPolynomial (Fin (n + 1)) K} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    homogeneousComponent (m + d) (a * G) = homogeneousComponent d a * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) K)
    (a := a) (show G ∈ homogeneousSubmodule (Fin (n + 1)) K m from hG) (Nat.le_add_right m d)
  rw [decompose_eq, decompose_eq, Nat.add_sub_cancel_left] at this
  exact this

theorem homogeneousComponent_mul_of_lt {G : MvPolynomial (Fin (n + 1)) K} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) K) {d : ℕ} (hd : d < m) :
    homogeneousComponent d (a * G) = 0 := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_not_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) K)
    (a := a) (show G ∈ homogeneousSubmodule (Fin (n + 1)) K m from hG) (Nat.not_le.mpr hd)
  rw [decompose_eq] at this
  exact this

theorem isHomogeneous_of_linear_mul {ℓ w : MvPolynomial (Fin (n + 1)) K} (hℓ : ℓ.IsHomogeneous 1)
    (hℓ0 : ℓ ≠ 0) {N : ℕ} (h : (ℓ * w).IsHomogeneous (N + 1)) : w.IsHomogeneous N := by
  intro μ hμ
  by_contra hne

  set e := μ.degree with he
  have hcomp : homogeneousComponent e w ≠ 0 := by
    intro h0
    have := congrArg (coeff μ) h0
    rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, if_pos rfl, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    exact hμ this
  have h1 : homogeneousComponent (1 + e) (w * ℓ) = homogeneousComponent e w * ℓ :=
    homogeneousComponent_mul_add hℓ w e
  have h2 : homogeneousComponent (1 + e) (w * ℓ) = 0 := by
    rw [mul_comm w ℓ, homogeneousComponent_of_mem (show ℓ * w ∈ homogeneousSubmodule (Fin (n + 1)) K (N + 1)
      from h), if_neg]
    intro h12
    apply hne
    change (Finsupp.weight 1) μ = N
    have : μ.degree = N := by omega
    rw [← this, Finsupp.degree_eq_weight_one]; rfl
  rw [h2] at h1
  exact hcomp ((mul_eq_zero.mp h1.symm).resolve_right hℓ0)

theorem eq_zero_of_linear_mul {ℓ w : MvPolynomial (Fin (n + 1)) K} (hℓ : ℓ.IsHomogeneous 1)
    (hℓ0 : ℓ ≠ 0) (h : (ℓ * w).IsHomogeneous 0) : w = 0 := by
  have h0 : homogeneousComponent 0 (w * ℓ) = 0 := homogeneousComponent_mul_of_lt hℓ w Nat.zero_lt_one
  have h1 : homogeneousComponent 0 (w * ℓ) = w * ℓ := by
    rw [homogeneousComponent_of_mem (show w * ℓ ∈ homogeneousSubmodule (Fin (n + 1)) K 0 by
      rw [mul_comm]; exact h), if_pos rfl]
  rw [h1] at h0
  exact (mul_eq_zero.mp h0).resolve_right hℓ0

theorem exists_hom_coeffs {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) {m : ℕ}
    (hF : ∀ i, (F i).IsHomogeneous m) {p : MvPolynomial (Fin (n + 1)) K} {k : ℕ}
    (hp : p.IsHomogeneous (m + k)) (h : p ∈ Ideal.span (Set.range F)) :
    ∃ c : Fin g → MvPolynomial (Fin (n + 1)) K, (∀ i, (c i).IsHomogeneous k) ∧ ∑ i, c i * F i = p := by
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  refine ⟨fun i => homogeneousComponent k (c₀ i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  calc ∑ i, homogeneousComponent k (c₀ i) * F i = ∑ i, homogeneousComponent (m + k) (c₀ i * F i) :=
        Finset.sum_congr rfl fun i _ => (homogeneousComponent_mul_add (hF i) (c₀ i) k).symm
    _ = homogeneousComponent (m + k) p := by rw [← map_sum, hc₀]
    _ = p := by
        rw [homogeneousComponent_of_mem (show p ∈ homogeneousSubmodule (Fin (n + 1)) K (m + k) from hp), if_pos rfl]

theorem exists_hom_coeffs_span {g : ℕ} {T : Set (Fin g → MvPolynomial (Fin (n + 1)) K)}
    (deg : (Fin g → MvPolynomial (Fin (n + 1)) K) → ℕ) (hT : ∀ τ ∈ T, ∀ i, (τ i).IsHomogeneous (deg τ))
    {c : Fin g → MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hc : ∀ i, (c i).IsHomogeneous d)
    (h : c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K) T) :
    ∃ (N : ℕ) (τ : Fin N → (Fin g → MvPolynomial (Fin (n + 1)) K)) (a : Fin N → MvPolynomial (Fin (n + 1)) K),
      (∀ j, τ j ∈ T) ∧ (∀ j, deg (τ j) ≤ d → (a j).IsHomogeneous (d - deg (τ j))) ∧
      (∀ j, d < deg (τ j) → a j = 0) ∧ c = ∑ j, a j • τ j := by
  classical
  obtain ⟨N, f, gs, hsum⟩ := Submodule.mem_span_set'.mp h
  refine ⟨N, fun j => (gs j : Fin g → MvPolynomial (Fin (n + 1)) K),
    fun j => if deg (gs j : Fin g → MvPolynomial (Fin (n + 1)) K) ≤ d then
      homogeneousComponent (d - deg (gs j : Fin g → MvPolynomial (Fin (n + 1)) K)) (f j) else 0,
    fun j => (gs j).2, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp only [if_pos hj]; exact homogeneousComponent_isHomogeneous _ _
  · simp only [if_neg (Nat.not_le.mpr hj)]
  · funext i
    have hci : c i = homogeneousComponent d (c i) := by
      rw [homogeneousComponent_of_mem (show c i ∈ homogeneousSubmodule (Fin (n + 1)) K d from hc i), if_pos rfl]
    rw [hci, ← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : deg (gs j : Fin g → MvPolynomial (Fin (n + 1)) K) ≤ d
    · rw [if_pos hj]
      have := homogeneousComponent_mul_add (hT _ (gs j).2 i) (f j) (d - deg (gs j : Fin g → _))
      rw [Nat.add_sub_cancel' hj] at this
      exact this
    · rw [if_neg hj, zero_mul]
      exact homogeneousComponent_mul_of_lt (hT _ (gs j).2 i) (f j) (Nat.not_le.mp hj)

theorem exists_eq_sum_X_mul (k : ℕ) (g : MvPolynomial (Fin (n + 1)) K) (hg : g.IsHomogeneous (k + 1)) :
    ∃ q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K, (∀ i, (q i).IsHomogeneous k) ∧ g = ∑ i, X i * q i := by
  classical
  have hg' : g ∈ (Submodule.span K ((fun μ : Fin (n + 1) →₀ ℕ => monomial μ (1 : K)) ''
      {μ : Fin (n + 1) →₀ ℕ | μ.degree = k + 1}) : Submodule K (MvPolynomial (Fin (n + 1)) K)) := by
    have : g ∈ homogeneousSubmodule (Fin (n + 1)) K (k + 1) := hg
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single] at this
    exact this
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨μ, hμ, rfl⟩ := hx
      have hμ' : μ.degree = k + 1 := hμ
      have hne : μ ≠ 0 := by rintro rfl; simp at hμ'
      obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finsupp.ext h)
      have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hdeg : (μ - Finsupp.single i 1).degree = k := by
        have h1 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have h2 := congrArg Finsupp.degree h1
        rw [map_add, Finsupp.degree_single, hμ'] at h2
        omega
      refine ⟨Pi.single i (monomial (μ - Finsupp.single i 1) 1), fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Pi.single_eq_same]; exact isHomogeneous_monomial _ hdeg
        · rw [Pi.single_eq_of_ne hj]; exact isHomogeneous_zero _ _ _
      · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
        show (monomial μ (1 : K)) = monomial (Finsupp.single i 1) 1 * monomial (μ - Finsupp.single i 1) 1
        rw [monomial_mul, one_mul, add_tsub_cancel_of_le hle]
  | zero => exact ⟨0, fun _ => isHomogeneous_zero _ _ _, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, rfl⟩ := hx
      obtain ⟨q₂, hq₂, rfl⟩ := hy
      exact ⟨q₁ + q₂, fun i => (hq₁ i).add (hq₂ i), by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]⟩
  | smul c x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      refine ⟨fun i => C c * q i, fun i => (hq i).C_mul c, ?_⟩
      rw [smul_eq_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem mem_of_forall_mem (I : Ideal (MvPolynomial (Fin (n + 1)) K)) {m : ℕ}
    (h : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m → f ∈ I) :
    ∀ (j : ℕ) (f : MvPolynomial (Fin (n + 1)) K), f.IsHomogeneous (m + j) → f ∈ I
  | 0, f, hf => h f hf
  | j + 1, f, hf => by
      obtain ⟨q, hq, rfl⟩ := exists_eq_sum_X_mul (m + j) f hf
      exact I.sum_mem fun i _ => I.mul_mem_left _ (mem_of_forall_mem I h j (q i) (hq i))

theorem sum_mul_mem_span {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (c : Fin g → MvPolynomial (Fin (n + 1)) K) : ∑ i, c i * F i ∈ Ideal.span (Set.range F) :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem main (m g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (k : ℕ) (hk : m ≤ k) (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous k)
    (h : ℓ * f ∈ Ideal.span (Set.range F)) : f ∈ Ideal.span (Set.range F) := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  by_cases hℓ0 : ℓ = 0
  ·
    refine mem_of_forall_mem (Ideal.span (Set.range F)) (fun p hp => hcol p hp ?_) j f hf
    rw [hℓ0, zero_mul]; exact Ideal.zero_mem _

  have hℓf : (ℓ * f).IsHomogeneous (m + (j + 1)) := by
    have := hℓ.mul hf; rwa [show 1 + (m + j) = m + (j + 1) by omega] at this
  obtain ⟨c, hc, hcF⟩ := exists_hom_coeffs F hF hℓf h

  have hcT := hrel (j + 1) c hc (by rw [hcF]; exact Ideal.mem_span_singleton'.mpr ⟨f, mul_comm f ℓ⟩)
  let deg : (Fin g → MvPolynomial (Fin (n + 1)) K) → ℕ := fun l => if ∀ i, (l i).IsHomogeneous 0 then 0 else 1
  have hT : ∀ τ ∈ {l : Fin g → MvPolynomial (Fin (n + 1)) K |
      (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}}, ∀ i, (τ i).IsHomogeneous (deg τ) := by
    rintro τ ⟨⟨d', hd', hτ⟩, -⟩
    by_cases h0 : ∀ i, (τ i).IsHomogeneous 0
    · simp only [deg, if_pos h0]; exact h0
    · simp only [deg, if_neg h0]
      interval_cases d'
      · exact absurd hτ h0
      · exact hτ
  obtain ⟨N, τ, a, hτT, ha, -, hcsum⟩ := exists_hom_coeffs_span deg hT hc hcT

  have hw : ∀ jj : Fin N, ∃ w, w * ℓ = ∑ i, τ jj i * F i := fun jj => Ideal.mem_span_singleton'.mp (hτT jj).2
  choose w hw using hw
  have hwI : ∀ jj, ℓ * w jj ∈ Ideal.span (Set.range F) := fun jj => by
    rw [mul_comm, hw]; exact sum_mul_mem_span F _

  have key : ∀ jj, a jj * w jj ∈ Ideal.span (Set.range F) := by
    intro jj
    by_cases h0 : ∀ i, (τ jj i).IsHomogeneous 0
    ·
      have hdeg : deg (τ jj) = 0 := by simp only [deg, if_pos h0]
      have hsum : (ℓ * w jj).IsHomogeneous m := by
        rw [mul_comm, hw]
        have := IsHomogeneous.sum Finset.univ (fun i => τ jj i * F i) m fun i _ => by
          have := (h0 i).mul (hF i); rwa [Nat.zero_add] at this
        exact this
      have haj : (a jj).IsHomogeneous (j + 1) := by
        have := ha jj (by rw [hdeg]; exact Nat.zero_le _); rwa [hdeg, Nat.sub_zero] at this
      obtain ⟨q, hq, hqa⟩ := exists_eq_sum_X_mul j (a jj) haj
      have hXw : ∀ ν, X ν * w jj ∈ Ideal.span (Set.range F) := by
        intro ν
        rcases Nat.eq_zero_or_eq_succ_pred m with hm | hm
        · rw [hm] at hsum
          rw [eq_zero_of_linear_mul hℓ hℓ0 hsum, mul_zero]; exact Ideal.zero_mem _
        · rw [hm] at hsum
          have hwh : (w jj).IsHomogeneous m.pred := isHomogeneous_of_linear_mul hℓ hℓ0 hsum
          refine hcol _ ?_ ?_
          · have := (isHomogeneous_X K ν).mul hwh; rwa [show 1 + m.pred = m by omega] at this
          · rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (hwI jj)
      rw [hqa, Finset.sum_mul]
      refine Ideal.sum_mem _ fun ν _ => ?_
      rw [mul_comm (X ν) (q ν), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hXw ν)
    ·
      have hdeg : deg (τ jj) = 1 := by simp only [deg, if_neg h0]
      have h1 : ∀ i, (τ jj i).IsHomogeneous 1 := by have := hT _ (hτT jj); rwa [hdeg] at this
      have hsum : (ℓ * w jj).IsHomogeneous (m + 1) := by
        rw [mul_comm, hw]
        exact IsHomogeneous.sum Finset.univ (fun i => τ jj i * F i) (m + 1) fun i _ => by
          have := (h1 i).mul (hF i); rwa [show 1 + m = m + 1 by omega] at this
      have hwh : (w jj).IsHomogeneous m := isHomogeneous_of_linear_mul hℓ hℓ0 hsum
      exact Ideal.mul_mem_left _ _ (hcol _ hwh (hwI jj))

  have hf_eq : ℓ * f = ℓ * ∑ jj, a jj * w jj := by
    rw [hcF.symm, hcsum, Finset.mul_sum]
    calc ∑ i, (∑ jj, a jj • τ jj) i * F i = ∑ i, ∑ jj, a jj * τ jj i * F i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun jj _ => by rw [Pi.smul_apply, smul_eq_mul]
      _ = ∑ jj, ∑ i, a jj * τ jj i * F i := Finset.sum_comm
      _ = ∑ jj, ℓ * (a jj * w jj) := by
          refine Finset.sum_congr rfl fun jj _ => ?_
          rw [mul_left_comm, mul_comm ℓ (w jj), hw, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  rw [mul_left_cancel₀ hℓ0 hf_eq]
  exact Ideal.sum_mem _ fun jj _ => key jj

end GotzmannLinearColon

open MvPolynomial in
theorem solution
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (k : ℕ) (hk : m ≤ k) (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous k)
    (h : ℓ * f ∈ Ideal.span (Set.range F)) : f ∈ Ideal.span (Set.range F) :=
  GotzmannLinearColon.main m g F hF ℓ hℓ hcol hrel k hk f hf h
end S_MvPolynomial_mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial

theorem MvPolynomial.mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (k : ℕ) (hk : m ≤ k) (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous k)
    (h : ℓ * f ∈ Ideal.span (Set.range F)) : f ∈ Ideal.span (Set.range F) := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span.solution
end
section
namespace FermatProofs.S_MvPolynomial_relation_mem_span_of_linear_of_forall_relation_modulo_mem_span

set_option autoImplicit false

namespace GotzmannRelationLifting

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] {n : ℕ}

theorem decompose_eq (q : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) q d : MvPolynomial (Fin (n + 1)) K) =
      homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

theorem homogeneousComponent_mul_add {G : MvPolynomial (Fin (n + 1)) K} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) K) (d : ℕ) :
    homogeneousComponent (m + d) (a * G) = homogeneousComponent d a * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) K)
    (a := a) (show G ∈ homogeneousSubmodule (Fin (n + 1)) K m from hG) (Nat.le_add_right m d)
  rw [decompose_eq, decompose_eq, Nat.add_sub_cancel_left] at this
  exact this

theorem homogeneousComponent_mul_of_lt {G : MvPolynomial (Fin (n + 1)) K} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) K) {d : ℕ} (hd : d < m) :
    homogeneousComponent d (a * G) = 0 := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_not_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) K)
    (a := a) (show G ∈ homogeneousSubmodule (Fin (n + 1)) K m from hG) (Nat.not_le.mpr hd)
  rw [decompose_eq] at this
  exact this

theorem isHomogeneous_of_linear_mul {ℓ w : MvPolynomial (Fin (n + 1)) K} (hℓ : ℓ.IsHomogeneous 1)
    (hℓ0 : ℓ ≠ 0) {N : ℕ} (h : (ℓ * w).IsHomogeneous (N + 1)) : w.IsHomogeneous N := by
  intro μ hμ
  by_contra hne

  set e := μ.degree with he
  have hcomp : homogeneousComponent e w ≠ 0 := by
    intro h0
    have := congrArg (coeff μ) h0
    rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, if_pos rfl, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    exact hμ this
  have h1 : homogeneousComponent (1 + e) (w * ℓ) = homogeneousComponent e w * ℓ :=
    homogeneousComponent_mul_add hℓ w e
  have h2 : homogeneousComponent (1 + e) (w * ℓ) = 0 := by
    rw [mul_comm w ℓ, homogeneousComponent_of_mem (show ℓ * w ∈ homogeneousSubmodule (Fin (n + 1)) K (N + 1)
      from h), if_neg]
    intro h12
    apply hne
    change (Finsupp.weight 1) μ = N
    have : μ.degree = N := by omega
    rw [← this, Finsupp.degree_eq_weight_one]; rfl
  rw [h2] at h1
  exact hcomp ((mul_eq_zero.mp h1.symm).resolve_right hℓ0)

theorem eq_zero_of_linear_mul {ℓ w : MvPolynomial (Fin (n + 1)) K} (hℓ : ℓ.IsHomogeneous 1)
    (hℓ0 : ℓ ≠ 0) (h : (ℓ * w).IsHomogeneous 0) : w = 0 := by
  have h0 : homogeneousComponent 0 (w * ℓ) = 0 := homogeneousComponent_mul_of_lt hℓ w Nat.zero_lt_one
  have h1 : homogeneousComponent 0 (w * ℓ) = w * ℓ := by
    rw [homogeneousComponent_of_mem (show w * ℓ ∈ homogeneousSubmodule (Fin (n + 1)) K 0 by
      rw [mul_comm]; exact h), if_pos rfl]
  rw [h1] at h0
  exact (mul_eq_zero.mp h0).resolve_right hℓ0

theorem exists_hom_coeffs {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) {m : ℕ}
    (hF : ∀ i, (F i).IsHomogeneous m) {p : MvPolynomial (Fin (n + 1)) K} {k : ℕ}
    (hp : p.IsHomogeneous (m + k)) (h : p ∈ Ideal.span (Set.range F)) :
    ∃ c : Fin g → MvPolynomial (Fin (n + 1)) K, (∀ i, (c i).IsHomogeneous k) ∧ ∑ i, c i * F i = p := by
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  refine ⟨fun i => homogeneousComponent k (c₀ i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  calc ∑ i, homogeneousComponent k (c₀ i) * F i = ∑ i, homogeneousComponent (m + k) (c₀ i * F i) :=
        Finset.sum_congr rfl fun i _ => (homogeneousComponent_mul_add (hF i) (c₀ i) k).symm
    _ = homogeneousComponent (m + k) p := by rw [← map_sum, hc₀]
    _ = p := by
        rw [homogeneousComponent_of_mem (show p ∈ homogeneousSubmodule (Fin (n + 1)) K (m + k) from hp), if_pos rfl]

theorem exists_hom_coeffs_span {g : ℕ} {T : Set (Fin g → MvPolynomial (Fin (n + 1)) K)}
    (deg : (Fin g → MvPolynomial (Fin (n + 1)) K) → ℕ) (hT : ∀ τ ∈ T, ∀ i, (τ i).IsHomogeneous (deg τ))
    {c : Fin g → MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hc : ∀ i, (c i).IsHomogeneous d)
    (h : c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K) T) :
    ∃ (N : ℕ) (τ : Fin N → (Fin g → MvPolynomial (Fin (n + 1)) K)) (a : Fin N → MvPolynomial (Fin (n + 1)) K),
      (∀ j, τ j ∈ T) ∧ (∀ j, deg (τ j) ≤ d → (a j).IsHomogeneous (d - deg (τ j))) ∧
      (∀ j, d < deg (τ j) → a j = 0) ∧ c = ∑ j, a j • τ j := by
  classical
  obtain ⟨N, f, gs, hsum⟩ := Submodule.mem_span_set'.mp h
  refine ⟨N, fun j => (gs j : Fin g → MvPolynomial (Fin (n + 1)) K),
    fun j => if deg (gs j : Fin g → MvPolynomial (Fin (n + 1)) K) ≤ d then
      homogeneousComponent (d - deg (gs j : Fin g → MvPolynomial (Fin (n + 1)) K)) (f j) else 0,
    fun j => (gs j).2, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp only [if_pos hj]; exact homogeneousComponent_isHomogeneous _ _
  · simp only [if_neg (Nat.not_le.mpr hj)]
  · funext i
    have hci : c i = homogeneousComponent d (c i) := by
      rw [homogeneousComponent_of_mem (show c i ∈ homogeneousSubmodule (Fin (n + 1)) K d from hc i), if_pos rfl]
    rw [hci, ← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : deg (gs j : Fin g → MvPolynomial (Fin (n + 1)) K) ≤ d
    · rw [if_pos hj]
      have := homogeneousComponent_mul_add (hT _ (gs j).2 i) (f j) (d - deg (gs j : Fin g → _))
      rw [Nat.add_sub_cancel' hj] at this
      exact this
    · rw [if_neg hj, zero_mul]
      exact homogeneousComponent_mul_of_lt (hT _ (gs j).2 i) (f j) (Nat.not_le.mp hj)

theorem exists_eq_sum_X_mul (k : ℕ) (g : MvPolynomial (Fin (n + 1)) K) (hg : g.IsHomogeneous (k + 1)) :
    ∃ q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K, (∀ i, (q i).IsHomogeneous k) ∧ g = ∑ i, X i * q i := by
  classical
  have hg' : g ∈ (Submodule.span K ((fun μ : Fin (n + 1) →₀ ℕ => monomial μ (1 : K)) ''
      {μ : Fin (n + 1) →₀ ℕ | μ.degree = k + 1}) : Submodule K (MvPolynomial (Fin (n + 1)) K)) := by
    have : g ∈ homogeneousSubmodule (Fin (n + 1)) K (k + 1) := hg
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single] at this
    exact this
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨μ, hμ, rfl⟩ := hx
      have hμ' : μ.degree = k + 1 := hμ
      have hne : μ ≠ 0 := by rintro rfl; simp at hμ'
      obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finsupp.ext h)
      have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hdeg : (μ - Finsupp.single i 1).degree = k := by
        have h1 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have h2 := congrArg Finsupp.degree h1
        rw [map_add, Finsupp.degree_single, hμ'] at h2
        omega
      refine ⟨Pi.single i (monomial (μ - Finsupp.single i 1) 1), fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Pi.single_eq_same]; exact isHomogeneous_monomial _ hdeg
        · rw [Pi.single_eq_of_ne hj]; exact isHomogeneous_zero _ _ _
      · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
        show (monomial μ (1 : K)) = monomial (Finsupp.single i 1) 1 * monomial (μ - Finsupp.single i 1) 1
        rw [monomial_mul, one_mul, add_tsub_cancel_of_le hle]
  | zero => exact ⟨0, fun _ => isHomogeneous_zero _ _ _, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, rfl⟩ := hx
      obtain ⟨q₂, hq₂, rfl⟩ := hy
      exact ⟨q₁ + q₂, fun i => (hq₁ i).add (hq₂ i), by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]⟩
  | smul c x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      refine ⟨fun i => C c * q i, fun i => (hq i).C_mul c, ?_⟩
      rw [smul_eq_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem mem_of_forall_mem (I : Ideal (MvPolynomial (Fin (n + 1)) K)) {m : ℕ}
    (h : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m → f ∈ I) :
    ∀ (j : ℕ) (f : MvPolynomial (Fin (n + 1)) K), f.IsHomogeneous (m + j) → f ∈ I
  | 0, f, hf => h f hf
  | j + 1, f, hf => by
      obtain ⟨q, hq, rfl⟩ := exists_eq_sum_X_mul (m + j) f hf
      exact I.sum_mem fun i _ => I.mul_mem_left _ (mem_of_forall_mem I h j (q i) (hq i))

theorem sum_mul_mem_span {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (c : Fin g → MvPolynomial (Fin (n + 1)) K) : ∑ i, c i * F i ∈ Ideal.span (Set.range F) :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

noncomputable def ev {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) :
    (Fin g → MvPolynomial (Fin (n + 1)) K) →ₗ[MvPolynomial (Fin (n + 1)) K] MvPolynomial (Fin (n + 1)) K where
  toFun v := ∑ i, v i * F i
  map_add' v w := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_mul]
  map_smul' r v := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem ev_apply {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K) (v : Fin g → MvPolynomial (Fin (n + 1)) K) :
    ev F v = ∑ i, v i * F i := rfl

theorem ev_eq_zero_of_mem_span {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    {v : Fin g → MvPolynomial (Fin (n + 1)) K}
    (hv : v ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0}) :
    ∑ i, v i * F i = 0 := by
  have hle : Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} ≤
      LinearMap.ker (ev F) := Submodule.span_le.mpr fun l hl => hl.2
  exact hle hv

theorem main (m g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}}) :
    ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro c hc hcF

  by_cases hd : d ≤ 1
  · exact Submodule.subset_span ⟨⟨d, hd, hc⟩, hcF⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩

  by_cases hℓ0 : ℓ = 0
  · have hbot : Ideal.span ({ℓ} : Set (MvPolynomial (Fin (n + 1)) K)) = ⊥ := Ideal.span_singleton_eq_bot.mpr hℓ0
    have hset : {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}} =
        {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} := by
      ext l; simp only [Set.mem_setOf_eq, hbot, Ideal.mem_bot]
    have := hrel (e + 2) c hc (by rw [hcF]; exact Ideal.zero_mem _)
    rwa [hset] at this

  have hcT := hrel (e + 2) c hc (by rw [hcF]; exact Ideal.zero_mem _)
  let deg : (Fin g → MvPolynomial (Fin (n + 1)) K) → ℕ := fun l => if ∀ i, (l i).IsHomogeneous 0 then 0 else 1
  have hT : ∀ τ ∈ {l : Fin g → MvPolynomial (Fin (n + 1)) K |
      (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}}, ∀ i, (τ i).IsHomogeneous (deg τ) := by
    rintro τ ⟨⟨d', hd', hτ⟩, -⟩
    by_cases h0 : ∀ i, (τ i).IsHomogeneous 0
    · simp only [deg, if_pos h0]; exact h0
    · simp only [deg, if_neg h0]
      interval_cases d'
      · exact absurd hτ h0
      · exact hτ
  obtain ⟨N, τ, a, hτT, ha, -, hcsum⟩ := exists_hom_coeffs_span deg hT hc hcT
  have hw : ∀ jj : Fin N, ∃ w, w * ℓ = ∑ i, τ jj i * F i := fun jj => Ideal.mem_span_singleton'.mp (hτT jj).2
  choose w hw using hw
  have hwI : ∀ jj, ℓ * w jj ∈ Ideal.span (Set.range F) := fun jj => by
    rw [mul_comm, hw]; exact sum_mul_mem_span F _

  set L := Submodule.span (MvPolynomial (Fin (n + 1)) K)
    {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0}
    with hLdef

  have step : ∀ jj, ∃ v : Fin g → MvPolynomial (Fin (n + 1)) K,
      (∀ i, (v i).IsHomogeneous (e + 1)) ∧ a jj • τ jj - ℓ • v ∈ L := by
    intro jj
    by_cases h0 : ∀ i, (τ jj i).IsHomogeneous 0
    ·
      have hdeg : deg (τ jj) = 0 := by simp only [deg, if_pos h0]
      have haj : (a jj).IsHomogeneous (e + 1 + 1) := by
        have := ha jj (by rw [hdeg]; exact Nat.zero_le _); rwa [hdeg, Nat.sub_zero] at this
      have hsum : (ℓ * w jj).IsHomogeneous m := by
        rw [mul_comm, hw]
        exact IsHomogeneous.sum Finset.univ (fun i => τ jj i * F i) m fun i _ => by
          have := (h0 i).mul (hF i); rwa [Nat.zero_add] at this
      rcases Nat.eq_zero_or_eq_succ_pred m with hm | hm
      ·
        rw [hm] at hsum
        have hw0 : w jj = 0 := eq_zero_of_linear_mul hℓ hℓ0 hsum
        refine ⟨0, fun _ => isHomogeneous_zero _ _ _, ?_⟩
        rw [smul_zero, sub_zero]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, Nat.zero_le _, h0⟩, ?_⟩)
        rw [← hw, hw0, zero_mul]
      · rw [hm] at hsum
        have hwh : (w jj).IsHomogeneous m.pred := isHomogeneous_of_linear_mul hℓ hℓ0 hsum

        have hXw : ∀ ν, ∃ κ : Fin g → MvPolynomial (Fin (n + 1)) K,
            (∀ i, (κ i).IsHomogeneous 0) ∧ ∑ i, κ i * F i = X ν * w jj := by
          intro ν
          have hXh : (X ν * w jj).IsHomogeneous (m + 0) := by
            have := (isHomogeneous_X K ν).mul hwh; rwa [show 1 + m.pred = m + 0 by omega] at this
          refine exists_hom_coeffs F hF hXh (hcol _ ?_ ?_)
          · exact hXh
          · rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (hwI jj)
        choose κ hκ hκF using hXw
        obtain ⟨b, hb, hab⟩ := exists_eq_sum_X_mul (e + 1) (a jj) haj
        refine ⟨∑ ν, b ν • κ ν, fun i => ?_, ?_⟩
        · rw [Finset.sum_apply]
          exact IsHomogeneous.sum Finset.univ (fun ν => (b ν • κ ν) i) (e + 1) fun ν _ => by
            simp only [Pi.smul_apply, smul_eq_mul]
            exact (hb ν).mul (hκ ν i)
        ·
          have hid : a jj • τ jj - ℓ • ∑ ν, b ν • κ ν =
              ∑ ν, b ν • ((X ν : MvPolynomial (Fin (n + 1)) K) • τ jj - ℓ • κ ν) := by
            rw [hab, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [smul_sub, mul_comm (X ν) (b ν), mul_smul, smul_comm (b ν) ℓ]
          rw [hid]
          refine Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, le_rfl, ?_⟩, ?_⟩)
          · intro i
            rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
            refine ((isHomogeneous_X K ν).mul (h0 i)).sub ?_
            have := hℓ.mul (hκ ν i); exact this
          · calc ∑ i, (X ν • τ jj - ℓ • κ ν) i * F i = X ν * ∑ i, τ jj i * F i - ℓ * ∑ i, κ ν i * F i := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, sub_mul,
                    mul_assoc, mul_assoc]
              _ = 0 := by rw [← hw, hκF]; ring
    ·
      have hdeg : deg (τ jj) = 1 := by simp only [deg, if_neg h0]
      have h1 : ∀ i, (τ jj i).IsHomogeneous 1 := by have := hT _ (hτT jj); rwa [hdeg] at this
      have haj : (a jj).IsHomogeneous (e + 1) := by
        have := ha jj (by rw [hdeg]; omega); rwa [hdeg, show e + 2 - 1 = e + 1 by omega] at this
      have hsum : (ℓ * w jj).IsHomogeneous (m + 1) := by
        rw [mul_comm, hw]
        exact IsHomogeneous.sum Finset.univ (fun i => τ jj i * F i) (m + 1) fun i _ => by
          have := (h1 i).mul (hF i); rwa [show 1 + m = m + 1 by omega] at this
      have hwh : (w jj).IsHomogeneous (m + 0) := by
        exact isHomogeneous_of_linear_mul hℓ hℓ0 hsum
      obtain ⟨κ, hκ, hκF⟩ := exists_hom_coeffs F hF hwh (hcol _ hwh (hwI jj))
      refine ⟨a jj • κ, fun i => ?_, ?_⟩
      · rw [Pi.smul_apply, smul_eq_mul]
        exact haj.mul (hκ i)
      · have hid : a jj • τ jj - ℓ • (a jj • κ) = a jj • (τ jj - ℓ • κ) := by
          rw [smul_sub, smul_comm ℓ (a jj)]
        rw [hid]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, le_rfl, fun i => ?_⟩, ?_⟩)
        · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          refine (h1 i).sub ?_
          have := hℓ.mul (hκ i); exact this
        · calc ∑ i, (τ jj - ℓ • κ) i * F i = ∑ i, τ jj i * F i - ℓ * ∑ i, κ i * F i := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
            _ = 0 := by rw [← hw, hκF, mul_comm (w jj) ℓ, sub_self]
  choose v hv hvL using step

  set V := ∑ jj, v jj with hVdef
  have hcV : c - ℓ • V ∈ L := by
    have : c - ℓ • V = ∑ jj, (a jj • τ jj - ℓ • v jj) := by
      rw [hcsum, hVdef, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [this]; exact Submodule.sum_mem _ fun jj _ => hvL jj
  have hVh : ∀ i, (V i).IsHomogeneous (e + 1) := fun i => by
    rw [hVdef, Finset.sum_apply]; exact IsHomogeneous.sum Finset.univ (fun jj => v jj i) (e + 1) fun jj _ => hv jj i
  have hVrel : ∑ i, V i * F i = 0 := by
    have h1 : ∑ i, (c - ℓ • V) i * F i = 0 := ev_eq_zero_of_mem_span F hcV
    have h2 : ∑ i, (c - ℓ • V) i * F i = ∑ i, c i * F i - ℓ * ∑ i, V i * F i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
    rw [h2, hcF, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hℓ0
  have hVL : V ∈ L := ih (e + 1) (by omega) V hVh hVrel
  have : c = (c - ℓ • V) + ℓ • V := by rw [sub_add_cancel]
  rw [this]
  exact L.add_mem hcV (L.smul_mem ℓ hVL)

end GotzmannRelationLifting

open MvPolynomial in
theorem solution
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} :=
  GotzmannRelationLifting.main m g F hF ℓ hℓ hcol hrel d c hc hcF
end S_MvPolynomial_relation_mem_span_of_linear_of_forall_relation_modulo_mem_span
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial

theorem MvPolynomial.relation_mem_span_of_linear_of_forall_relation_modulo_mem_span
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m) (ℓ : MvPolynomial (Fin (n + 1)) K) (hℓ : ℓ.IsHomogeneous 1)
    (hcol : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
        {l : Fin g → MvPolynomial (Fin (n + 1)) K |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}})
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_relation_mem_span_of_linear_of_forall_relation_modulo_mem_span.solution
end
section
namespace FermatProofs.S_MvPolynomial_exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero

set_option autoImplicit false

open scoped TensorProduct

namespace KoszulSkewSyzygy
namespace K1

open MvPolynomial

universe u

theorem mem_span_range_X_iff {σ : Type*} {R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    p ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ↔ constantCoeff p = 0 := by
  classical
  rw [← Set.image_univ, mem_ideal_span_X_image, constantCoeff_eq]
  constructor
  · intro h
    by_contra hne
    have h0 : (0 : σ →₀ ℕ) ∈ p.support := by rwa [mem_support_iff]
    obtain ⟨i, -, hi⟩ := h 0 h0
    exact hi rfl
  · intro h mono hm
    by_contra hall
    push Not at hall
    have : mono = 0 := Finsupp.ext fun i => hall i (Set.mem_univ i)
    subst this
    rw [mem_support_iff] at hm
    exact hm h

theorem aux : ∀ (m : ℕ) (B : Type u) [CommRing B] (c : Fin m → MvPolynomial (Fin m) B),
    ∑ j, c j * X j = 0 →
    ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
      (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * X k := by
  intro m
  induction m with
  | zero =>
    intro B _ c _
    exact ⟨fun _ _ => 0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro B _ c hc
    classical

    let ψ : MvPolynomial (Fin (n + 1)) B ≃ₐ[B] MvPolynomial (Fin n) (Polynomial B) :=
      (renameEquiv B (_root_.finSuccEquiv n)).trans (optionEquivRight B (Fin n))
    have hψ0 : ψ (X 0) = C Polynomial.X := by
      simp [ψ, renameEquiv, rename_X, finSuccEquiv_zero]
    have hψs : ∀ i : Fin n, ψ (X i.succ) = X i := by
      intro i
      simp [ψ, renameEquiv, rename_X, finSuccEquiv_succ]

    have hrel : ψ (c 0) * C Polynomial.X + ∑ i : Fin n, ψ (c i.succ) * X i = 0 := by
      have h := congrArg ψ hc
      rw [map_sum, Fin.sum_univ_succ, map_zero, map_mul, hψ0] at h
      simpa only [map_mul, hψs] using h

    have hmem : ψ (c 0) ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) (Polynomial B))) := by
      have h1 : ψ (c 0) * C Polynomial.X ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) (Polynomial B))) := by
        rw [eq_neg_of_add_eq_zero_left hrel]
        exact Submodule.neg_mem _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      rw [mem_span_range_X_iff] at h1 ⊢
      rw [map_mul, constantCoeff_C] at h1
      refine Polynomial.isRegular_X.right ?_
      show constantCoeff (ψ (c 0)) * Polynomial.X = 0 * Polynomial.X
      rw [h1, zero_mul]
    obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem

    have hc' : ∑ i, (ψ (c i.succ) + u i * C Polynomial.X) * X i = 0 := by
      have hsum : ∑ i, u i * C Polynomial.X * X i = ψ (c 0) * C Polynomial.X := by
        rw [← hu, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      simp only [add_mul, Finset.sum_add_distrib, hsum]
      rw [add_comm]
      exact hrel
    obtain ⟨e', hskew', hdiag', he'⟩ := ih (Polynomial B) (fun i => ψ (c i.succ) + u i * C Polynomial.X) hc'

    let E : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) B := fun j k =>
      Fin.cases (Fin.cases 0 (fun k' => ψ.symm (u k')) k)
        (fun j' => Fin.cases (-ψ.symm (u j')) (fun k' => ψ.symm (e' j' k')) k) j
    have hE00 : E 0 0 = 0 := rfl
    have hE0s : ∀ k', E 0 (Fin.succ k') = ψ.symm (u k') := fun _ => rfl
    have hEs0 : ∀ j', E (Fin.succ j') 0 = -ψ.symm (u j') := fun _ => rfl
    have hEss : ∀ j' k', E (Fin.succ j') (Fin.succ k') = ψ.symm (e' j' k') := fun _ _ => rfl
    refine ⟨E, ?_, ?_, ?_⟩
    · intro j k
      refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun k' => ?_) k
      · rw [hE00, neg_zero]
      · rw [hE0s, hEs0, neg_neg]
      · rw [hEs0, hE0s]
      · rw [hEss, hEss, hskew' j' k', map_neg]
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact hE00
      · rw [hEss, hdiag' j', map_zero]
    · intro j
      apply ψ.injective
      rw [map_sum, Fin.sum_univ_succ, map_mul, hψ0]
      simp only [map_mul, hψs]
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [hE00, map_zero, zero_mul, zero_add]
        simp only [hE0s, AlgEquiv.apply_symm_apply]
        exact hu.symm
      · rw [hEs0, map_neg, AlgEquiv.apply_symm_apply]
        simp only [hEss, AlgEquiv.apply_symm_apply]
        rw [← he' j']
        ring

theorem main (B : Type*) [CommRing B] {m : ℕ} (c : Fin m → MvPolynomial (Fin m) B)
    (hc : ∑ j, c j * MvPolynomial.X j = 0) :
    ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
      (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * MvPolynomial.X k :=
  aux m B c hc

end KoszulSkewSyzygy.K1

theorem solution
    (B : Type*) [CommRing B] {m : ℕ} (c : Fin m → MvPolynomial (Fin m) B)
    (hc : ∑ j, c j * MvPolynomial.X j = 0) :
    ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
      (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * MvPolynomial.X k :=
  KoszulSkewSyzygy.K1.main B c hc
end S_MvPolynomial_exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

theorem MvPolynomial.exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero
    (B : Type*) [CommRing B] {m : ℕ} (c : Fin m → MvPolynomial (Fin m) B)
    (hc : ∑ j, c j * MvPolynomial.X j = 0) :
    ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
      (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * MvPolynomial.X k := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero.solution
end
section
namespace FermatProofs.S_MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span

set_option autoImplicit false

namespace GotzmannHomogeneousRelations

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type} [Field L] {n : ℕ}

theorem decompose_eq (q : MvPolynomial (Fin (n + 1)) L) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) L) q d : MvPolynomial (Fin (n + 1)) L) =
      homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

theorem homogeneousComponent_mul_add {G : MvPolynomial (Fin (n + 1)) L} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) L) (d : ℕ) :
    homogeneousComponent (m + d) (a * G) = homogeneousComponent d a * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) L)
    (a := a) (show G ∈ homogeneousSubmodule (Fin (n + 1)) L m from hG) (Nat.le_add_right m d)
  rw [decompose_eq, decompose_eq, Nat.add_sub_cancel_left] at this
  exact this

theorem exists_eq_sum_X_mul (k : ℕ) (g : MvPolynomial (Fin (n + 1)) L) (hg : g.IsHomogeneous (k + 1)) :
    ∃ q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) L, (∀ i, (q i).IsHomogeneous k) ∧ g = ∑ i, X i * q i := by
  classical
  have hg' : g ∈ (Submodule.span L ((fun μ : Fin (n + 1) →₀ ℕ => monomial μ (1 : L)) ''
      {μ : Fin (n + 1) →₀ ℕ | μ.degree = k + 1}) : Submodule L (MvPolynomial (Fin (n + 1)) L)) := by
    have : g ∈ homogeneousSubmodule (Fin (n + 1)) L (k + 1) := hg
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single] at this
    exact this
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨μ, hμ, rfl⟩ := hx
      have hμ' : μ.degree = k + 1 := hμ
      have hne : μ ≠ 0 := by rintro rfl; simp at hμ'
      obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finsupp.ext h)
      have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hdeg : (μ - Finsupp.single i 1).degree = k := by
        have h1 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have h2 := congrArg Finsupp.degree h1
        rw [map_add, Finsupp.degree_single, hμ'] at h2
        omega
      refine ⟨Pi.single i (monomial (μ - Finsupp.single i 1) 1), fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Pi.single_eq_same]; exact isHomogeneous_monomial _ hdeg
        · rw [Pi.single_eq_of_ne hj]; exact isHomogeneous_zero _ _ _
      · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
        show (monomial μ (1 : L)) = monomial (Finsupp.single i 1) 1 * monomial (μ - Finsupp.single i 1) 1
        rw [monomial_mul, one_mul, add_tsub_cancel_of_le hle]
  | zero => exact ⟨0, fun _ => isHomogeneous_zero _ _ _, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, rfl⟩ := hx
      obtain ⟨q₂, hq₂, rfl⟩ := hy
      exact ⟨q₁ + q₂, fun i => (hq₁ i).add (hq₂ i), by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]⟩
  | smul c x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      refine ⟨fun i => C c * q i, fun i => (hq i).C_mul c, ?_⟩
      rw [smul_eq_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem exists_eq_sum_mul_of_span {N q : ℕ} (u : Fin N → MvPolynomial (Fin (n + 1)) L)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) L, w.IsHomogeneous q → w ∈ Submodule.span L (Set.range u)) :
    ∀ (p : ℕ) (w : MvPolynomial (Fin (n + 1)) L), w.IsHomogeneous (q + p) →
      ∃ d : Fin N → MvPolynomial (Fin (n + 1)) L, (∀ j, (d j).IsHomogeneous p) ∧ w = ∑ j, d j * u j
  | 0, w, hw => by
      obtain ⟨κ, hκ⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (hspan w hw)
      refine ⟨fun j => C (κ j), fun j => isHomogeneous_C _ _, ?_⟩
      rw [← hκ]; exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_C_mul]
  | p + 1, w, hw => by
      obtain ⟨r, hr, rfl⟩ := exists_eq_sum_X_mul (q + p) w hw
      have ih := fun i => exists_eq_sum_mul_of_span u hspan p (r i) (hr i)
      choose d hd hrd using ih
      refine ⟨fun j => ∑ i, X i * d i j, fun j => IsHomogeneous.sum _ _ _ fun i _ => ?_, ?_⟩
      · have := (isHomogeneous_X L i).mul (hd i j); rwa [Nat.add_comm 1 p] at this
      · calc ∑ i, X i * r i = ∑ i, ∑ j, X i * d i j * u j := Finset.sum_congr rfl fun i _ => by
              rw [hrd i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
          _ = ∑ j, (∑ i, X i * d i j) * u j := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

theorem sum_sum_eq_zero_of_alternating {M : Type} [AddCommGroup M] {N : ℕ} (f : Fin N → Fin N → M)
    (hskew : ∀ ν μ, f ν μ = -f μ ν) (hdiag : ∀ ν, f ν ν = 0) : ∑ ν, ∑ μ, f ν μ = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution Prod.swap (fun a => ?_) (fun a ha => ?_) (fun a => Finset.mem_univ _)
    (fun a => Prod.swap_swap a)
  · rw [Prod.fst_swap, Prod.snd_swap, hskew a.1 a.2, neg_add_cancel]
  · intro h
    apply ha
    have : a.1 = a.2 := by have := congrArg Prod.fst h; simpa using this.symm
    rw [this]; exact hdiag _

theorem main (m g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) L) (hF : ∀ i, (F i).IsHomogeneous m)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) L, w.IsHomogeneous m → w ∈ Submodule.span L (Set.range F)) :
    ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) L), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) L)
        {l : Fin g → MvPolynomial (Fin (n + 1)) L | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} := by
  classical
  intro d
  induction d with
  | zero => exact fun c hc hcF => Submodule.subset_span ⟨⟨0, Nat.zero_le _, hc⟩, hcF⟩
  | succ d ih =>
  intro c hc hcF
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0; exact Submodule.subset_span ⟨⟨1, le_rfl, hc⟩, hcF⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  set Lrel := Submodule.span (MvPolynomial (Fin (n + 1)) L)
    {l : Fin g → MvPolynomial (Fin (n + 1)) L | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0}
    with hLdef

  have hb := fun i => exists_eq_sum_X_mul (e + 1) (c i) (hc i)
  choose b hb hcb using hb

  set P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) L := fun ν => ∑ i, b i ν * F i with hPdef
  have hPh : ∀ ν, (P ν).IsHomogeneous (e + 1 + m) := fun ν =>
    IsHomogeneous.sum _ _ _ fun i _ => (hb i ν).mul (hF i)
  have hPX : ∑ ν, P ν * X ν = 0 := by
    calc ∑ ν, P ν * X ν = ∑ ν, ∑ i, X ν * b i ν * F i := Finset.sum_congr rfl fun ν _ => by
            rw [hPdef]; simp only []
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, c i * F i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by rw [hcb i, Finset.sum_mul]
      _ = 0 := hcF

  obtain ⟨E, hEskew, hEdiag, hEP⟩ := MvPolynomial.exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero L P hPX
  set A : Fin (n + 1) → Fin (n + 1) → MvPolynomial (Fin (n + 1)) L :=
    fun ν μ => homogeneousComponent (e + m) (E ν μ) with hAdef
  have hAskew : ∀ ν μ, A ν μ = -A μ ν := fun ν μ => by simp only [hAdef]; rw [hEskew ν μ, map_neg]
  have hAdiag : ∀ ν, A ν ν = 0 := fun ν => by simp only [hAdef]; rw [hEdiag, map_zero]
  have hAh : ∀ ν μ, (A ν μ).IsHomogeneous (m + e) := fun ν μ => by
    rw [show m + e = e + m by omega]; exact homogeneousComponent_isHomogeneous _ _
  have hAP : ∀ ν, P ν = ∑ μ, A ν μ * X μ := by
    intro ν
    have h1 : P ν = homogeneousComponent (1 + (e + m)) (P ν) := by
      rw [homogeneousComponent_of_mem (show P ν ∈ homogeneousSubmodule (Fin (n + 1)) L (e + 1 + m) from hPh ν),
        if_pos (by omega)]
    rw [h1, hEP ν, map_sum]
    exact Finset.sum_congr rfl fun μ _ => homogeneousComponent_mul_add (isHomogeneous_X L μ) (E ν μ) (e + m)

  have ha := fun ν μ => exists_eq_sum_mul_of_span F hspan e (A ν μ) (hAh ν μ)
  choose a₀ ha₀ hAa₀ using ha
  let a : Fin (n + 1) → Fin (n + 1) → Fin g → MvPolynomial (Fin (n + 1)) L :=
    fun ν μ => if ν < μ then a₀ ν μ else if μ < ν then -a₀ μ ν else 0
  have haskew : ∀ ν μ, a ν μ = -a μ ν := by
    intro ν μ
    rcases lt_trichotomy ν μ with h | rfl | h
    · simp only [a, if_pos h, if_neg (lt_asymm h), neg_neg]
    · simp only [a, lt_irrefl, if_false, neg_zero]
    · simp only [a, if_pos h, if_neg (lt_asymm h)]
  have hadiag : ∀ ν, a ν ν = 0 := fun ν => by simp only [a, lt_irrefl, if_false]
  have hah : ∀ ν μ i, (a ν μ i).IsHomogeneous e := by
    intro ν μ i
    rcases lt_trichotomy ν μ with h | rfl | h
    · simp only [a, if_pos h]; exact ha₀ ν μ i
    · simp only [a, lt_irrefl, if_false]; exact isHomogeneous_zero _ _ _
    · simp only [a, if_pos h, if_neg (lt_asymm h)]; rw [Pi.neg_apply]; exact (ha₀ μ ν i).neg
  have hAa : ∀ ν μ, A ν μ = ∑ i, a ν μ i * F i := by
    intro ν μ
    rcases lt_trichotomy ν μ with h | rfl | h
    · simp only [a, if_pos h]; exact hAa₀ ν μ
    · simp only [a, lt_irrefl, if_false]; rw [hAdiag]; simp
    · simp only [a, if_pos h, if_neg (lt_asymm h)]
      rw [hAskew, hAa₀ μ ν, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, neg_mul]

  set b' : Fin g → Fin (n + 1) → MvPolynomial (Fin (n + 1)) L :=
    fun i ν => b i ν - ∑ μ, a ν μ i * X μ with hb'def
  have hb'h : ∀ i ν, (b' i ν).IsHomogeneous (e + 1) := fun i ν =>
    (hb i ν).sub (IsHomogeneous.sum _ _ _ fun μ _ => (hah ν μ i).mul (isHomogeneous_X L μ))
  have hb'rel : ∀ ν, ∑ i, b' i ν * F i = 0 := by
    intro ν
    calc ∑ i, b' i ν * F i = P ν - ∑ μ, (∑ i, a ν μ i * F i) * X μ := by
          rw [hPdef]; simp only [hb'def]
          have hswap : ∑ μ, (∑ i, a ν μ i * F i) * X μ = ∑ i, (∑ μ, a ν μ i * X μ) * F i := by
            calc ∑ μ, (∑ i, a ν μ i * F i) * X μ = ∑ μ, ∑ i, a ν μ i * X μ * F i :=
                  Finset.sum_congr rfl fun μ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i, (∑ μ, a ν μ i * X μ) * F i := by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
          rw [hswap, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [sub_mul]
      _ = 0 := by
          rw [hAP ν, ← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun μ _ => by rw [hAa ν μ, sub_self]
  have hb'L : ∀ ν, (fun i => b' i ν) ∈ Lrel := fun ν => ih _ (fun i => hb'h i ν) (hb'rel ν)

  have hc_eq : c = ∑ ν, (X ν : MvPolynomial (Fin (n + 1)) L) • fun i => b' i ν := by
    funext i
    rw [Finset.sum_apply, hcb i]
    simp only [Pi.smul_apply, smul_eq_mul, hb'def, mul_sub, Finset.sum_sub_distrib]
    rw [eq_comm, sub_eq_self]
    have : ∑ ν, X ν * ∑ μ, a ν μ i * X μ = ∑ ν, ∑ μ, a ν μ i * (X ν * X μ) := Finset.sum_congr rfl fun ν _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
    rw [this]
    refine sum_sum_eq_zero_of_alternating (fun ν μ => a ν μ i * (X ν * X μ)) (fun ν μ => ?_) (fun ν => ?_)
    · show a ν μ i * (X ν * X μ) = -(a μ ν i * (X μ * X ν))
      rw [haskew ν μ, Pi.neg_apply, neg_mul, mul_comm (X ν) (X μ)]
    · show a ν ν i * (X ν * X ν) = 0
      rw [hadiag, Pi.zero_apply, zero_mul]
  rw [hc_eq]
  exact Submodule.sum_mem _ fun ν _ => Submodule.smul_mem _ _ (hb'L ν)

end GotzmannHomogeneousRelations

open MvPolynomial in
theorem solution
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) K, w.IsHomogeneous m → w ∈ Submodule.span K (Set.range F))
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} :=
  GotzmannHomogeneousRelations.main m g F hF hspan d c hc hcF
end S_MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "MvPolynomial~exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero"

theorem MvPolynomial.relation_mem_span_of_forall_isHomogeneous_mem_span
    (n m g : ℕ) (K : Type) [Field K] (F : Fin g → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ i, (F i).IsHomogeneous m)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) K, w.IsHomogeneous m → w ∈ Submodule.span K (Set.range F))
    (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K) (hc : ∀ i, (c i).IsHomogeneous d)
    (hcF : ∑ i, c i * F i = 0) :
    c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
      {l : Fin g → MvPolynomial (Fin (n + 1)) K |
        (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span.solution
end
section
namespace FermatProofs.S_MvPolynomial_exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow

set_option autoImplicit false

namespace GotzmannRegularityMaximalGrowth

namespace Mac

def top (d a : ℕ) : ℕ := Nat.findGreatest (fun k => k.choose (d + 1) ≤ a) (a + d + 1)

def rem (d a : ℕ) : ℕ := a - (top d a).choose (d + 1)

theorem macaulayPow_zero (a : ℕ) : Nat.macaulayPow 0 a = 0 := by simp [Nat.macaulayPow]

theorem macaulayPow_succ (d a : ℕ) :
    Nat.macaulayPow (d + 1) a = (top d a + 1).choose (d + 2) + Nat.macaulayPow d (rem d a) := by
  rw [Nat.macaulayPow]; rfl

theorem sub_le_choose (d : ℕ) : ∀ k : ℕ, k - d ≤ k.choose (d + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.choose_succ_succ']
      have ih := sub_le_choose d k
      rcases lt_or_ge k d with h | h
      · have : k + 1 - d = 0 := by omega
        omega
      · have hpos : 1 ≤ k.choose d := Nat.choose_pos h
        omega

theorem choose_top_le (d a : ℕ) : (top d a).choose (d + 1) ≤ a :=
  Nat.findGreatest_spec (P := fun k => k.choose (d + 1) ≤ a) (Nat.zero_le _) (by simp)

theorem lt_choose_of_top_lt (d a : ℕ) {k : ℕ} (hk : top d a < k) : a < k.choose (d + 1) := by
  rcases le_or_gt k (a + d + 1) with h | h
  · have := Nat.findGreatest_is_greatest (P := fun k => k.choose (d + 1) ≤ a) hk h
    simpa using this
  · have := sub_le_choose d k
    omega

theorem lt_choose_top_succ (d a : ℕ) : a < (top d a + 1).choose (d + 1) :=
  lt_choose_of_top_lt d a (Nat.lt_succ_self _)

theorem top_eq_of (d a k : ℕ) (h₁ : k.choose (d + 1) ≤ a) (h₂ : a < (k + 1).choose (d + 1)) :
    top d a = k := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have : (k + 1).choose (d + 1) ≤ (top d a).choose (d + 1) := Nat.choose_le_choose _ h
    have := choose_top_le d a
    omega
  · by_contra h
    push Not at h
    have := lt_choose_of_top_lt d a h
    omega

theorem le_top_of_choose_le (d a k : ℕ) (h : k.choose (d + 1) ≤ a) : k ≤ top d a := by
  by_contra h'
  push Not at h'
  have := lt_choose_of_top_lt d a h'
  omega

theorem top_lt_of_lt_choose (d a k : ℕ) (h : a < k.choose (d + 1)) : top d a < k := by
  by_contra h'
  push Not at h'
  have : k.choose (d + 1) ≤ (top d a).choose (d + 1) := Nat.choose_le_choose _ h'
  have := choose_top_le d a
  omega

theorem d_le_top (d a : ℕ) : d ≤ top d a := le_top_of_choose_le d a d (by simp)

theorem top_zero_right (d : ℕ) : top d 0 = d := top_eq_of d 0 d (by simp) (by simp)

theorem d_lt_top_of_pos (d a : ℕ) (ha : 0 < a) : d < top d a := by
  have := le_top_of_choose_le d a (d + 1) (by simp; omega)
  omega

theorem top_zero_left (a : ℕ) : top 0 a = a := top_eq_of 0 a a (by simp) (by simp)

theorem rem_zero_left (a : ℕ) : rem 0 a = 0 := by simp [rem, top_zero_left]

theorem rem_zero_right (d : ℕ) : rem d 0 = 0 := by simp [rem]

theorem rem_add_choose (d a : ℕ) : rem d a + (top d a).choose (d + 1) = a := by
  unfold rem; have := choose_top_le d a; omega

theorem rem_lt (d a : ℕ) : rem d a < (top d a).choose d := by
  have h := lt_choose_top_succ d a
  rw [Nat.choose_succ_succ'] at h
  unfold rem; have := choose_top_le d a; omega

theorem macaulayPow_lt_choose : ∀ (d m r : ℕ), r < m.choose d →
    Nat.macaulayPow d r < (m + 1).choose (d + 1)
  | 0, m, r, _ => by simp [macaulayPow_zero]
  | d + 1, m, r, h => by
      rw [macaulayPow_succ]
      show _ < (m + 1).choose (d + 2)
      have hK : top d r < m := top_lt_of_lt_choose d r m h
      have hrem : Nat.macaulayPow d (rem d r) < (top d r + 1).choose (d + 1) :=
        macaulayPow_lt_choose d (top d r) (rem d r) (rem_lt d r)
      have h1 : (top d r + 1).choose (d + 2) + (top d r + 1).choose (d + 1) =
          (top d r + 2).choose (d + 2) := by
        rw [Nat.choose_succ_succ' (top d r + 1) (d + 1), add_comm]
      have h2 : (top d r + 2).choose (d + 2) ≤ (m + 1).choose (d + 2) :=
        Nat.choose_le_choose _ (by omega)
      omega

theorem macaulayPow_mono : ∀ (d : ℕ) {a b : ℕ}, a ≤ b → Nat.macaulayPow d a ≤ Nat.macaulayPow d b
  | 0, a, b, _ => by simp [macaulayPow_zero]
  | d + 1, a, b, h => by
      have ht : top d a ≤ top d b := le_top_of_choose_le d b _ ((choose_top_le d a).trans h)
      rcases ht.eq_or_lt with ht | ht
      · rw [macaulayPow_succ, macaulayPow_succ, ht]
        have hr : rem d a ≤ rem d b := by
          have ha := rem_add_choose d a; have hb := rem_add_choose d b; rw [ht] at ha; omega
        have := macaulayPow_mono d hr
        omega
      · have h1 : Nat.macaulayPow (d + 1) a < (top d a + 1 + 1).choose (d + 1 + 1) :=
          macaulayPow_lt_choose (d + 1) (top d a + 1) a (lt_choose_top_succ d a)
        have h2 : (top d a + 1 + 1).choose (d + 1 + 1) ≤ (top d b + 1).choose (d + 1 + 1) :=
          Nat.choose_le_choose _ (by omega)
        have h3 : (top d b + 1).choose (d + 1 + 1) ≤ Nat.macaulayPow (d + 1) b := by
          rw [macaulayPow_succ]; exact Nat.le_add_right _ _
        omega

theorem macaulayPow_zero_right : ∀ d : ℕ, Nat.macaulayPow d 0 = 0
  | 0 => macaulayPow_zero 0
  | d + 1 => by
      rw [macaulayPow_succ, top_zero_right, rem_zero_right, macaulayPow_zero_right d,
        Nat.choose_eq_zero_of_lt (by omega)]

theorem lt_of_macaulayPow_add_le {d t s : ℕ} (h : Nat.macaulayPow d t + s ≤ Nat.macaulayPow d s) (hs : 0 < s) :
    t < s := by
  by_contra ht
  have := macaulayPow_mono d (not_lt.mp ht)
  omega

end Mac

open MvPolynomial AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type} [Field L] {n : ℕ}

noncomputable def Ik (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) :
    Submodule L ↥(homogeneousSubmodule (Fin (n + 1)) L d) :=
  Submodule.comap (homogeneousSubmodule (Fin (n + 1)) L d).subtype (I.restrictScalars L)

theorem mem_Ik {I : Ideal (MvPolynomial (Fin (n + 1)) L)} {d : ℕ}
    (x : ↥(homogeneousSubmodule (Fin (n + 1)) L d)) :
    x ∈ Ik I d ↔ (x : MvPolynomial (Fin (n + 1)) L) ∈ I := Iff.rfl

theorem idealDegreePart_mono {I I' : Ideal (MvPolynomial (Fin (n + 1)) L)} (h : I ≤ I') (d : ℕ) : Ik I d ≤ Ik I' d :=
  fun x hx => (mem_Ik x).mpr (h ((mem_Ik x).mp hx))

scoped instance finite_homogeneousSubmodule (d : ℕ) :
    Module.Finite L ↥(homogeneousSubmodule (Fin (n + 1)) L d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport L {x : Fin (n + 1) →₀ ℕ | x.degree = d})

noncomputable def Jk (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) : Submodule L (MvPolynomial (Fin (n + 1)) L) :=
  I.restrictScalars L ⊓ homogeneousSubmodule (Fin (n + 1)) L d

scoped instance finite_degreeSubmodule (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) : Module.Finite L ↥(Jk I d) :=
  Module.Finite.of_injective (Submodule.inclusion (inf_le_right : Jk I d ≤ _)) (Submodule.inclusion_injective _)

theorem finrank_piece_add (I : Ideal (MvPolynomial (Fin (n + 1)) L)) (d : ℕ) :
    Module.finrank L (piece I d) + Module.finrank L ↥(Ik I d) =
      Module.finrank L ↥(homogeneousSubmodule (Fin (n + 1)) L d) := by
  unfold Ik; exact Submodule.finrank_quotient_add_finrank _

theorem finrank_piece_eq_of_degreePart_eq {I I' : Ideal (MvPolynomial (Fin (n + 1)) L)} {d : ℕ} (h : Ik I d = Ik I' d) :
    Module.finrank L (piece I d) = Module.finrank L (piece I' d) := by
  unfold Ik at h; exact (Submodule.quotEquivOfEq _ _ h).finrank_eq

theorem mem_of_finrank_piece_eq_zero {I : Ideal (MvPolynomial (Fin (n + 1)) L)} {d : ℕ}
    (h : Module.finrank L (piece I d) = 0) (f : MvPolynomial (Fin (n + 1)) L) (hf : f.IsHomogeneous d) :
    f ∈ I := by
  have h1 := finrank_piece_add I d
  rw [h, zero_add] at h1
  have htop : Ik I d = ⊤ := Submodule.eq_top_of_finrank_eq h1
  have : (⟨f, hf⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) L d)) ∈ Ik I d := by rw [htop]; trivial
  exact (mem_Ik _).mp this

theorem decompose_eq (q : MvPolynomial (Fin (n + 1)) L) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) L) q d : MvPolynomial (Fin (n + 1)) L) =
      homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

theorem homogeneousComponent_mul_add {G : MvPolynomial (Fin (n + 1)) L} {m : ℕ} (hG : G.IsHomogeneous m)
    (a : MvPolynomial (Fin (n + 1)) L) (d : ℕ) :
    homogeneousComponent (m + d) (a * G) = homogeneousComponent d a * G := by
  have := DirectSum.coe_decompose_mul_of_right_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) L)
    (a := a) (show G ∈ homogeneousSubmodule (Fin (n + 1)) L m from hG) (Nat.le_add_right m d)
  rw [decompose_eq, decompose_eq, Nat.add_sub_cancel_left] at this
  exact this

theorem span_homogeneous (s : Set (MvPolynomial (Fin (n + 1)) L))
    (hs : ∀ p ∈ s, ∃ i : ℕ, p.IsHomogeneous i) :
    ∀ p ∈ Ideal.span s, ∀ d : ℕ, homogeneousComponent d p ∈ Ideal.span s := by
  intro p hp d
  have H := Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) L) s (fun x hx => hs x hx)
  have := H d hp
  rwa [decompose_eq] at this

theorem exists_eq_sum_X_mul (k : ℕ) (g : MvPolynomial (Fin (n + 1)) L) (hg : g.IsHomogeneous (k + 1)) :
    ∃ q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) L, (∀ i, (q i).IsHomogeneous k) ∧ g = ∑ i, X i * q i := by
  classical
  have hg' : g ∈ (Submodule.span L ((fun μ : Fin (n + 1) →₀ ℕ => monomial μ (1 : L)) ''
      {μ : Fin (n + 1) →₀ ℕ | μ.degree = k + 1}) : Submodule L (MvPolynomial (Fin (n + 1)) L)) := by
    have : g ∈ homogeneousSubmodule (Fin (n + 1)) L (k + 1) := hg
    rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single] at this
    exact this
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨μ, hμ, rfl⟩ := hx
      have hμ' : μ.degree = k + 1 := hμ
      have hne : μ ≠ 0 := by rintro rfl; simp at hμ'
      obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finsupp.ext h)
      have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hdeg : (μ - Finsupp.single i 1).degree = k := by
        have h1 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have h2 := congrArg Finsupp.degree h1
        rw [map_add, Finsupp.degree_single, hμ'] at h2
        omega
      refine ⟨Pi.single i (monomial (μ - Finsupp.single i 1) 1), fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Pi.single_eq_same]; exact isHomogeneous_monomial _ hdeg
        · rw [Pi.single_eq_of_ne hj]; exact isHomogeneous_zero _ _ _
      · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
        show (monomial μ (1 : L)) = monomial (Finsupp.single i 1) 1 * monomial (μ - Finsupp.single i 1) 1
        rw [monomial_mul, one_mul, add_tsub_cancel_of_le hle]
  | zero => exact ⟨0, fun _ => isHomogeneous_zero _ _ _, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, rfl⟩ := hx
      obtain ⟨q₂, hq₂, rfl⟩ := hy
      exact ⟨q₁ + q₂, fun i => (hq₁ i).add (hq₂ i), by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]⟩
  | smul c x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      refine ⟨fun i => C c * q i, fun i => (hq i).C_mul c, ?_⟩
      rw [smul_eq_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem exists_eq_sum_mul_of_span {N q : ℕ} (u : Fin N → MvPolynomial (Fin (n + 1)) L)
    (hspan : ∀ w : MvPolynomial (Fin (n + 1)) L, w.IsHomogeneous q → w ∈ Submodule.span L (Set.range u)) :
    ∀ (p : ℕ) (w : MvPolynomial (Fin (n + 1)) L), w.IsHomogeneous (q + p) →
      ∃ d : Fin N → MvPolynomial (Fin (n + 1)) L, (∀ j, (d j).IsHomogeneous p) ∧ w = ∑ j, d j * u j
  | 0, w, hw => by
      obtain ⟨κ, hκ⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (hspan w hw)
      refine ⟨fun j => C (κ j), fun j => isHomogeneous_C _ _, ?_⟩
      rw [← hκ]; exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_C_mul]
  | p + 1, w, hw => by
      obtain ⟨r, hr, rfl⟩ := exists_eq_sum_X_mul (q + p) w hw
      have ih := fun i => exists_eq_sum_mul_of_span u hspan p (r i) (hr i)
      choose d hd hrd using ih
      refine ⟨fun j => ∑ i, X i * d i j, fun j => IsHomogeneous.sum _ _ _ fun i _ => ?_, ?_⟩
      · have := (isHomogeneous_X L i).mul (hd i j); rwa [Nat.add_comm 1 p] at this
      · calc ∑ i, X i * r i = ∑ i, ∑ j, X i * d i j * u j := Finset.sum_congr rfl fun i _ => by
              rw [hrd i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
          _ = ∑ j, (∑ i, X i * d i j) * u j := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

theorem span_of_basis {q : ℕ} {ι : Type} (b : Module.Basis ι L ↥(homogeneousSubmodule (Fin (n + 1)) L q))
    (w : MvPolynomial (Fin (n + 1)) L) (hw : w.IsHomogeneous q) :
    w ∈ Submodule.span L (Set.range fun j => (b j : MvPolynomial (Fin (n + 1)) L)) := by
  have hx : (⟨w, hw⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) L q)) ∈ Submodule.span L (Set.range b) := by
    rw [b.span_eq]; trivial
  have := Submodule.mem_map_of_mem (f := (homogeneousSubmodule (Fin (n + 1)) L q).subtype) hx
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact this

variable {m : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) L))
  (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)

include hJ in
theorem homogeneous_of_gen : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J := by
  obtain ⟨s, hs, rfl⟩ := hJ
  exact span_homogeneous s fun p hp => ⟨m, hs p hp⟩

include hJ in

theorem eq_top_of_zero (hm : m = 0) (h1 : Module.finrank L (piece J 1) = 0) : J = ⊤ := by
  obtain ⟨s, hs, rfl⟩ := hJ
  subst hm
  have hX : (X 0 : MvPolynomial (Fin (n + 1)) L) ∈ Ideal.span s :=
    mem_of_finrank_piece_eq_zero h1 (X 0) (isHomogeneous_X L 0)
  by_contra hne
  have hs0 : ∀ p ∈ s, p = 0 := by
    intro p hp
    have hpC : p = C (coeff 0 p) := (totalDegree_eq_zero_iff_eq_C).mp (by
      have := (hs p hp).totalDegree_le; omega)
    by_contra hp0
    have hc : coeff 0 p ≠ 0 := fun h => hp0 (by rw [hpC, h, C_0])
    apply hne
    apply Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span hp)
    rw [hpC]; exact (isUnit_iff_ne_zero.mpr hc).map C
  have hbot : Ideal.span s = ⊥ := Ideal.span_eq_bot.mpr hs0
  rw [hbot, Ideal.mem_bot] at hX
  exact X_ne_zero 0 hX

include hJ in

theorem span_range_eq {ι : Type} (b : Module.Basis ι L ↥(Jk J m)) :
    Ideal.span (Set.range fun i => (b i : MvPolynomial (Fin (n + 1)) L)) = J := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b i).2.1
  · obtain ⟨s, hs, rfl⟩ := hJ
    refine Ideal.span_le.mpr fun p hp => ?_
    have hx : (⟨p, Ideal.subset_span hp, hs p hp⟩ : ↥(Jk (Ideal.span s) m)) ∈ Submodule.span L (Set.range b) := by
      rw [b.span_eq]; trivial
    have := Submodule.mem_map_of_mem (f := (Jk (Ideal.span s) m).subtype) hx
    rw [Submodule.map_span, ← Set.range_comp] at this

    have hle : Submodule.span L (Set.range (⇑(Jk (Ideal.span s) m).subtype ∘ ⇑b)) ≤
        (Ideal.span (Set.range fun i => (b i : MvPolynomial (Fin (n + 1)) L))).restrictScalars L :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i, rfl⟩)
    exact hle this

theorem isHomogeneous_linearForm (a : Fin (n + 1) → L) :
    (∑ i, C (a i) * X i : MvPolynomial (Fin (n + 1)) L).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (a i) i

theorem mem_span_of_mem {g m : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) L) (hF : ∀ i, (F i).IsHomogeneous m)
    {w : MvPolynomial (Fin (n + 1)) L} (hw : w.IsHomogeneous m) (h : w ∈ Ideal.span (Set.range F)) :
    w ∈ Submodule.span L (Set.range F) := by
  obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have hsum : ∑ i, homogeneousComponent 0 (c₀ i) * F i = w := by
    calc ∑ i, homogeneousComponent 0 (c₀ i) * F i = ∑ i, homogeneousComponent (m + 0) (c₀ i * F i) :=
          Finset.sum_congr rfl fun i _ => (homogeneousComponent_mul_add (hF i) (c₀ i) 0).symm
      _ = homogeneousComponent (m + 0) w := by rw [← map_sum, hc₀]
      _ = w := by rw [homogeneousComponent_of_mem (show w ∈ homogeneousSubmodule (Fin (n + 1)) L (m + 0) from hw), if_pos rfl]
  rw [← hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h0 : homogeneousComponent 0 (c₀ i) = C (coeff 0 (homogeneousComponent 0 (c₀ i))) :=
    (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp (homogeneousComponent_isHomogeneous 0 (c₀ i)).totalDegree_le)
  rw [h0, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_eval_ne_zero [Infinite L] {G : MvPolynomial (Fin (n + 1)) L} (hG : G ≠ 0) :
    ∃ a : Fin (n + 1) → L, MvPolynomial.eval a G ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hG (MvPolynomial.funext fun a => by rw [hcon a, map_zero])

section SectionFamily

variable (m' : ℕ) {g : ℕ} (F : Fin g → MvPolynomial (Fin (n + 1)) L) (hF : ∀ i, (F i).IsHomogeneous (m' + 1))
  (ℓ : MvPolynomial (Fin (n + 1)) L) (hℓ : ℓ.IsHomogeneous 1)

noncomputable def NU (L : Type) [Field L] (n m' : ℕ) : ℕ :=
  Module.finrank L ↥(homogeneousSubmodule (Fin (n + 1)) L m')

noncomputable def uB (L : Type) [Field L] (n m' : ℕ) : Fin (NU L n m') → MvPolynomial (Fin (n + 1)) L :=
  fun j => (Module.finBasis L ↥(homogeneousSubmodule (Fin (n + 1)) L m') j : MvPolynomial (Fin (n + 1)) L)

theorem formFamily_isHomogeneous (j : Fin (NU L n m')) : (uB L n m' j).IsHomogeneous m' :=
  (Module.finBasis L ↥(homogeneousSubmodule (Fin (n + 1)) L m') j).2

theorem mem_span_formFamily_of_isHomogeneous (w : MvPolynomial (Fin (n + 1)) L) (hw : w.IsHomogeneous m') :
    w ∈ Submodule.span L (Set.range (uB L n m')) :=
  span_of_basis (Module.finBasis L ↥(homogeneousSubmodule (Fin (n + 1)) L m')) w hw

noncomputable def secF : Fin (g + NU L n m') → MvPolynomial (Fin (n + 1)) L :=
  Fin.append F fun j => ℓ * uB L n m' j

theorem sectionGenerators_castAdd (i : Fin g) : secF m' F ℓ (Fin.castAdd (NU L n m') i) = F i := Fin.append_left F _ i

theorem sectionGenerators_natAdd (j : Fin (NU L n m')) : secF m' F ℓ (Fin.natAdd g j) = ℓ * uB L n m' j := Fin.append_right F _ j

include hF hℓ in
theorem isHomogeneous_sectionGenerators : ∀ i, (secF m' F ℓ i).IsHomogeneous (m' + 1) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_)
  · rw [sectionGenerators_castAdd]; exact hF i
  · rw [sectionGenerators_natAdd]; have := hℓ.mul (formFamily_isHomogeneous m' j); rwa [show 1 + m' = m' + 1 by omega] at this

theorem span_le_span_sectionGenerators : Ideal.span (Set.range F) ≤ Ideal.span (Set.range (secF m' F ℓ)) := by
  refine Ideal.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castAdd _ i, sectionGenerators_castAdd m' F ℓ i⟩

theorem span_sectionGenerators_le_sup : Ideal.span (Set.range (secF m' F ℓ)) ≤ Ideal.span (Set.range F) ⊔ Ideal.span {ℓ} := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [sectionGenerators_castAdd]; exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  · rw [sectionGenerators_natAdd]; exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ℓ))

include hF hℓ in

theorem degreePiece_span_secF_eq_sup (j : ℕ) :
    Ik (Ideal.span (Set.range (secF m' F ℓ))) (m' + 1 + j) = Ik (Ideal.span (Set.range F) ⊔ Ideal.span {ℓ}) (m' + 1 + j) := by
  apply le_antisymm (idealDegreePart_mono (span_sectionGenerators_le_sup m' F ℓ) _)
  intro x hx
  rw [mem_Ik] at hx ⊢
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
  obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hx1 : (x : MvPolynomial (Fin (n + 1)) L) = homogeneousComponent (m' + 1 + j) x := by
    rw [homogeneousComponent_of_mem x.2, if_pos rfl]
  have hgl : homogeneousComponent (m' + 1 + j) (g' * ℓ) = homogeneousComponent (m' + j) g' * ℓ := by
    rw [show m' + 1 + j = 1 + (m' + j) by omega]; exact homogeneousComponent_mul_add hℓ g' (m' + j)
  rw [hx1, ← hyz, map_add, hgl]
  have hFh : ∀ p ∈ Ideal.span (Set.range F), ∀ i : ℕ, homogeneousComponent i p ∈ Ideal.span (Set.range F) :=
    span_homogeneous _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, hF i⟩)
  refine Ideal.add_mem _ (span_le_span_sectionGenerators m' F ℓ (hFh y hy _)) ?_
  obtain ⟨d, hd, hgd⟩ := exists_eq_sum_mul_of_span (uB L n m') (mem_span_formFamily_of_isHomogeneous m') j (homogeneousComponent (m' + j) g')
    (homogeneousComponent_isHomogeneous _ _)
  rw [hgd, Finset.sum_mul]
  refine Ideal.sum_mem _ fun jj _ => ?_
  rw [mul_assoc, mul_comm (uB L n m' jj) ℓ, ← sectionGenerators_natAdd m' F ℓ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

include hF hℓ in
theorem finrank_piece_sectionGenerators (j : ℕ) :
    Module.finrank L (piece (Ideal.span (Set.range (secF m' F ℓ))) (m' + 1 + j)) =
      Module.finrank L (piece (Ideal.span (Set.range F) ⊔ Ideal.span {ℓ}) (m' + 1 + j)) :=
  finrank_piece_eq_of_degreePart_eq (degreePiece_span_secF_eq_sup m' F hF ℓ hℓ j)

include hF hℓ in

theorem rel_mod_of_lp
    (hLP : ∀ (d : ℕ) (c : Fin (g + NU L n m') → MvPolynomial (Fin (n + 1)) L), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * secF m' F ℓ i = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) L)
        {l : Fin (g + NU L n m') → MvPolynomial (Fin (n + 1)) L |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * secF m' F ℓ i = 0}) :
    ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) L), (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * F i ∈ Ideal.span {ℓ} →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) L)
        {l : Fin g → MvPolynomial (Fin (n + 1)) L |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i ∈ Ideal.span {ℓ}} := by
  intro d c hc hcℓ
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hcℓ

  have hcFh : (∑ i, c i * F i).IsHomogeneous (1 + (m' + d)) :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      have := (hc i).mul (hF i); rwa [show d + (m' + 1) = 1 + (m' + d) by omega] at this
  set w' := homogeneousComponent (m' + d) w with hw'def
  have hw' : w' * ℓ = ∑ i, c i * F i := by
    rw [hw'def, ← homogeneousComponent_mul_add hℓ w (m' + d), hw, homogeneousComponent_of_mem hcFh, if_pos rfl]
  obtain ⟨e, he, hwe⟩ := exists_eq_sum_mul_of_span (uB L n m') (mem_span_formFamily_of_isHomogeneous m') d w' (homogeneousComponent_isHomogeneous _ _)

  let c' : Fin (g + NU L n m') → MvPolynomial (Fin (n + 1)) L := Fin.append c fun j => -e j
  have hc'l : ∀ i, c' (Fin.castAdd (NU L n m') i) = c i := fun i => Fin.append_left c _ i
  have hc'r : ∀ j, c' (Fin.natAdd g j) = -e j := fun j => Fin.append_right c _ j
  have hc' : ∀ i, (c' i).IsHomogeneous d := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · rw [hc'l]; exact hc i
    · rw [hc'r]; exact (he j).neg
  have hc'F' : ∑ i, c' i * secF m' F ℓ i = 0 := by
    have h1 : ∀ i : Fin g, c' (Fin.castAdd (NU L n m') i) * secF m' F ℓ (Fin.castAdd (NU L n m') i) = c i * F i :=
      fun i => by rw [hc'l, sectionGenerators_castAdd]
    have h2 : ∀ j : Fin (NU L n m'), c' (Fin.natAdd g j) * secF m' F ℓ (Fin.natAdd g j) = -(e j * uB L n m' j * ℓ) :=
      fun j => by rw [hc'r, sectionGenerators_natAdd]; ring
    rw [Fin.sum_univ_add, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun j _ => h2 j, ← hw', hwe,
      Finset.sum_mul, Finset.sum_neg_distrib, add_neg_cancel]
  have hmem := hLP d c' hc' hc'F'

  let π := LinearMap.funLeft (MvPolynomial (Fin (n + 1)) L) (MvPolynomial (Fin (n + 1)) L)
    (Fin.castAdd (NU L n m') (n := g))
  have hπc : π c' = c := funext fun i => by rw [LinearMap.funLeft_apply, hc'l]
  rw [← hπc]
  have := Submodule.mem_map_of_mem (f := π) hmem
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨l, ⟨⟨d', hd', hl⟩, hl0⟩, rfl⟩
  refine ⟨⟨d', hd', fun i => by rw [LinearMap.funLeft_apply]; exact hl _⟩, ?_⟩
  have h1 : ∀ i : Fin g, l (Fin.castAdd (NU L n m') i) * secF m' F ℓ (Fin.castAdd (NU L n m') i) = π l i * F i :=
    fun i => by rw [LinearMap.funLeft_apply, sectionGenerators_castAdd]
  have h2 : ∀ j : Fin (NU L n m'), l (Fin.natAdd g j) * secF m' F ℓ (Fin.natAdd g j) =
      l (Fin.natAdd g j) * uB L n m' j * ℓ := fun j => by rw [sectionGenerators_natAdd]; ring
  rw [Fin.sum_univ_add, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun j _ => h2 j,
    ← Finset.sum_mul] at hl0
  refine Ideal.mem_span_singleton'.mpr ⟨-(∑ j, l (Fin.natAdd g j) * uB L n m' j), ?_⟩
  rw [eq_neg_of_add_eq_zero_left hl0, neg_mul]

end SectionFamily

theorem lp_of_maximal_growth (n m' : ℕ) (K : Type) [Field K] [Infinite K] :
    ∀ (N g : ℕ) (F : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (F i).IsHomogeneous (m' + 1)) →
      Module.finrank K (piece (Ideal.span (Set.range F)) (m' + 1)) ≤ N →
      Module.finrank K (piece (Ideal.span (Set.range F)) (m' + 1 + 1)) =
        Nat.macaulayPow (m' + 1) (Module.finrank K (piece (Ideal.span (Set.range F)) (m' + 1))) →
      ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) K), (∀ i, (c i).IsHomogeneous d) →
        ∑ i, c i * F i = 0 →
        c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) K)
          {l : Fin g → MvPolynomial (Fin (n + 1)) K | (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧ ∑ i, l i * F i = 0} := by
  intro N
  induction N with
  | zero =>
      intro g F hF hN _ d c hc hcF

      have h0 : Module.finrank K (piece (Ideal.span (Set.range F)) (m' + 1)) = 0 := Nat.le_zero.mp hN
      refine MvPolynomial.relation_mem_span_of_forall_isHomogeneous_mem_span n (m' + 1) g K F hF
        (fun w hw => mem_span_of_mem F hF hw (mem_of_finrank_piece_eq_zero h0 w hw)) d c hc hcF
  | succ N ih =>
      intro g F hF hN hmax
      by_cases hs : Module.finrank K (piece (Ideal.span (Set.range F)) (m' + 1)) ≤ N
      · exact ih g F hF hs hmax
      have hs0 : 0 < Module.finrank K (piece (Ideal.span (Set.range F)) (m' + 1)) := by omega
      set J := Ideal.span (Set.range F) with hJdef
      have hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous (m' + 1)) ∧ J = Ideal.span s :=
        ⟨Set.range F, by rintro _ ⟨i, rfl⟩; exact hF i, rfl⟩

      obtain ⟨G, hG, H⟩ :=
        MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow n (m' + 1) K J hJ
          hmax
      obtain ⟨a, ha⟩ := exists_eval_ne_zero hG
      obtain ⟨hcolm, hgrow, heq⟩ := H a ha
      set ℓ : MvPolynomial (Fin (n + 1)) K := ∑ i, C (a i) * X i with hℓdef
      have hℓ : ℓ.IsHomogeneous 1 := isHomogeneous_linearForm a
      have hlt : Module.finrank K (piece (J ⊔ Ideal.span {ℓ}) (m' + 1)) <
          Module.finrank K (piece J (m' + 1)) := Mac.lt_of_macaulayPow_add_le heq.le hs0

      have hp0 := finrank_piece_sectionGenerators m' F hF ℓ hℓ 0
      have hp1 := finrank_piece_sectionGenerators m' F hF ℓ hℓ 1
      simp only [Nat.add_zero] at hp0
      rw [← hJdef] at hp0 hp1
      have hLP := ih (g + NU K n m') (secF m' F ℓ) (isHomogeneous_sectionGenerators m' F hF ℓ hℓ) (by rw [hp0]; omega)
        (by rw [hp0, hp1]; exact hgrow)

      have hrel := rel_mod_of_lp m' F hF ℓ hℓ hLP
      exact MvPolynomial.relation_mem_span_of_linear_of_forall_relation_modulo_mem_span n (m' + 1) g K F hF ℓ hℓ
        hcolm hrel

theorem main (n m : ℕ) (K : Type) [Field K] [Infinite K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ ∀ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 →
      ∀ k : ℕ, m ≤ k → ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous k →
        (∑ i, C (a i) * X i) * f ∈ J → f ∈ J := by
  classical
  rcases Nat.eq_zero_or_eq_succ_pred m with hm | hm
  ·
    subst hm
    have h0 : Nat.macaulayPow 0 (Module.finrank K (piece J 0)) = 0 := by simp [Nat.macaulayPow]
    rw [h0] at hmax
    have htop : J = ⊤ := eq_top_of_zero J hJ rfl hmax
    exact ⟨1, one_ne_zero, fun a _ k _ f _ _ => by rw [htop]; exact Submodule.mem_top⟩

  set m' := m.pred with hm'def
  rw [hm] at hJ hmax ⊢
  obtain ⟨G, hG, H⟩ :=
    MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow n (m' + 1) K J hJ hmax
  refine ⟨G, hG, fun a ha k hk f hf hℓf => ?_⟩
  obtain ⟨hcolm, hgrow, -⟩ := H a ha
  set ℓ : MvPolynomial (Fin (n + 1)) K := ∑ i, C (a i) * X i with hℓdef
  have hℓ : ℓ.IsHomogeneous 1 := isHomogeneous_linearForm a

  let bJ := Module.finBasis K ↥(Jk J (m' + 1))
  set g := Module.finrank K ↥(Jk J (m' + 1)) with hgdef
  let F : Fin g → MvPolynomial (Fin (n + 1)) K := fun i => (bJ i : MvPolynomial (Fin (n + 1)) K)
  have hF : ∀ i, (F i).IsHomogeneous (m' + 1) := fun i => (bJ i).2.2
  have hFJ : Ideal.span (Set.range F) = J := span_range_eq J hJ bJ

  have hp0 := finrank_piece_sectionGenerators m' F hF ℓ hℓ 0
  have hp1 := finrank_piece_sectionGenerators m' F hF ℓ hℓ 1
  simp only [Nat.add_zero] at hp0
  rw [hFJ] at hp0
  rw [hFJ] at hp1
  have hLP := lp_of_maximal_growth n m' K _ (g + NU K n m') (secF m' F ℓ) (isHomogeneous_sectionGenerators m' F hF ℓ hℓ) (le_of_eq hp0)
    (by rw [hp0, hp1]; exact hgrow)

  have hrel := rel_mod_of_lp m' F hF ℓ hℓ hLP
  have hcolF : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous (m' + 1) →
      ℓ * f ∈ Ideal.span (Set.range F) → f ∈ Ideal.span (Set.range F) := by
    rw [hFJ]; exact hcolm
  have hf' : ℓ * f ∈ Ideal.span (Set.range F) := by rw [hFJ]; exact hℓf
  have := MvPolynomial.mem_span_of_linear_mul_mem_of_forall_relation_modulo_mem_span n (m' + 1) g K F hF ℓ hℓ
    hcolF hrel k hk f hf hf'
  rwa [hFJ] at this

end GotzmannRegularityMaximalGrowth
p2m_reactivate "FermatProofs.S_MvPolynomial_exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow.GotzmannRegularityMaximalGrowth"

open MvPolynomial AlgebraicGeometry.HilbertFunctor in
theorem solution
    (n m : ℕ) (K : Type) [Field K] [Infinite K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ ∀ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 →
      ∀ k : ℕ, m ≤ k → ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous k →
        (∑ i, C (a i) * X i) * f ∈ J → f ∈ J :=
  GotzmannRegularityMaximalGrowth.main n m K J hJ hmax
end S_MvPolynomial_exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "MvPolynomial~exists_forall_eval_ne_zero_macaulayPow_finrank_piece_sup_add_le AlgebraicGeometry.HilbertFunctor"

theorem MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow
    (n m : ℕ) (K : Type) [Field K] [Infinite K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ ∀ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 →
      ∀ k : ℕ, m ≤ k → ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous k →
        (∑ i, C (a i) * X i) * f ∈ J → f ∈ J := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow.solution
end
