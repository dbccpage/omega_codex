import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.ProductOverEmbeddings

noncomputable section

namespace PadicSections.G.BoundedAnnihilatingPolynomial

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.IntegralOfValuationBound PadicSections.G.ValuationBoundedElements PadicSections.G.ValuationBoundedPolynomials PadicSections.G.MinpolyDegreeBoundStatements
open PadicSections.G.IntegralPowerLifting PadicSections.G.FixedElementsCharP Polynomial

theorem natDegree_C_mul_X_pow_sub_C {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (q : ℕ) :
    (C a * X ^ q - C b).natDegree = q := by
  rw [natDegree_sub_C, natDegree_C_mul_X_pow q a ha]

theorem C_mul_X_pow_sub_C_ne_zero {k : Type} [Field k] {a b : k} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (C a * X ^ q - C b) ≠ 0 :=
  Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_C_mul_X_pow_sub_C ha q]; exact hq)

theorem exists_poly_natDegree_eq_and_bounded (hC : BoundedUnderConjugation) (hF : FixedElementPowerInBase) (p d : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra (MvRatFuncZMod p d) k] [IsAlgClosure (MvRatFuncZMod p d) k] (E : ℕ) (t y₀ y₁ : k) (h0 : y₀ ≠ 0)
    (h01 : t * y₀ = y₁) (hb0 : Bd p d k E y₀) (hb1 : Bd p d k E y₁) :
    ∃ P1 : (MvRatFuncZMod p d)[X], (∀ z : k, (P1.map (algebraMap (MvRatFuncZMod p d) k)).IsRoot z →
        aeval z (minpoly (MvRatFuncZMod p d) t) = 0) ∧
      ∃ M : ℕ, 0 < M ∧ P1.natDegree = M ∧ PBd p d k (M * E) (P1.map (algebraMap (MvRatFuncZMod p d) k)) := by
  classical
  haveI := charP_of_algebra_rationalFunctionField p d k
  haveI : ExpChar k p := ExpChar.prime (Fact.out)
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set R := MvRatFuncZMod p d
  let L := IntermediateField.adjoin R ({y₀, y₁} : Set k)
  haveI : FiniteDimensional R L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let a0 : L := ⟨y₀, IntermediateField.subset_adjoin R _ (by simp)⟩
  let a1 : L := ⟨y₁, IntermediateField.subset_adjoin R _ (by simp)⟩
  have ha0 : a0 ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  let F := ∏ τ : L →ₐ[R] k, (C (τ a0) * X - C (τ a1))
  have hn : ∀ j, ∃ n, (F.coeff j) ^ (p ^ n) ∈ (algebraMap R k).range :=
    fun j => hF p d k _ (fun σ => algEquiv_coeff_prod_embeddings p d k L a0 a1 σ j)
  choose n hn using hn
  let N := (Finset.range (F.natDegree + 1)).sup n
  have hN : ∀ j, (F.coeff j) ^ (p ^ N) ∈ (algebraMap R k).range := by
    intro j
    by_cases hj : j ≤ F.natDegree
    · have hle : n j ≤ N := Finset.le_sup (f := n) (Finset.mem_range.mpr (by omega))
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hle
      rw [hm', pow_add, pow_mul]
      exact Subring.pow_mem _ (hn j) _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (pow_ne_zero _ hp0.ne')]
      exact Subring.zero_mem _
  set q := p ^ N with hqdef
  have hq0 : 0 < q := pow_pos hp0 N
  let G := F.map (iterateFrobenius k p N)
  have hG : G ∈ Polynomial.lifts (algebraMap R k) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    have := hN j
    rw [RingHom.mem_range] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [ha, coeff_map, iterateFrobenius_def]⟩
  obtain ⟨P0, hP0⟩ := (Polynomial.mem_lifts G).mp hG
  have hΦ : (expand R q P0).map (algebraMap R k) =
      ∏ τ : L →ₐ[R] k, (C (τ a0 ^ q) * X ^ q - C (τ a1 ^ q)) := by
    rw [map_expand, hP0]
    simp only [G, F, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, map_prod, map_sub, map_mul, expand_C, expand_X,
      iterateFrobenius_def]
    rfl
  have hu : ∀ τ : L →ₐ[R] k, τ a0 ≠ 0 := fun τ h => ha0 (τ.injective (by rw [map_zero]; exact h))
  have hbd : ∀ τ : L →ₐ[R] k, Bd p d k E (τ a0) ∧ Bd p d k E (τ a1) := by
    intro τ
    have e0 := AlgHom.liftNormal_commutes τ k a0
    have e1 := AlgHom.liftNormal_commutes τ k a1
    constructor
    · have := hC p d k (τ.liftNormal k) E y₀ hb0
      rwa [show y₀ = algebraMap L k a0 from rfl, e0] at this
    · have := hC p d k (τ.liftNormal k) E y₁ hb1
      rwa [show y₁ = algebraMap L k a1 from rfl, e1] at this
  refine ⟨expand R q P0, ?_, Fintype.card (L →ₐ[R] k) * q, ?_, ?_, ?_⟩
  · intro z hz
    rw [hΦ, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨τ, -, hτ⟩ := hz
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hτ
    have h2 : (τ a0 * z - τ a1) ^ q = 0 := by
      rw [sub_pow_expChar_pow, mul_pow]; exact hτ
    have h3 : z = τ (a1 / a0) := by
      rw [map_div₀]
      have := pow_eq_zero_iff (n := q) hq0.ne' |>.mp h2
      field_simp [hu τ]
      linear_combination this
    have ht : t = algebraMap L k (a1 / a0) := by
      rw [map_div₀]
      change t = y₁ / y₀
      rw [← h01]; field_simp
    rw [h3, ht, minpoly.algebraMap_eq (algebraMap L k).injective, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  · exact Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨L.val⟩) hq0
  · rw [← natDegree_map (algebraMap R k), hΦ, natDegree_prod _ _ (fun τ _ =>
      C_mul_X_pow_sub_C_ne_zero (pow_ne_zero _ (hu τ)) hq0)]
    simp only [natDegree_C_mul_X_pow_sub_C (pow_ne_zero _ (hu _)) q, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  · rw [hΦ]
    have := boundedCoeffs_prod (p := p) (d := d) (k := k) Finset.univ (q * E) _
      (fun τ _ => boundedCoeffs_C_mul_X_pow_sub_C (boundedElement_pow (hbd τ).1 q) (boundedElement_pow (hbd τ).2 q) q)
    rw [Finset.card_univ, ← mul_assoc] at this
    exact this

end PadicSections.G.BoundedAnnihilatingPolynomial
