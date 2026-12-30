import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.GeometricallyIrreduciblePrime
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath Polynomial
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {E : PField p}

def incl (E : PField p) : IntegerSubring₂ E →+* E where
  toFun a := ofIntegers a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_smul_int {a : PadicAlgCl p} (ha : a ∈ E) : ∃ (N : ℕ) (a' : IntegerSubring₂ E), (p : PadicAlgCl p) ^ N * a = a'.1 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right ‖a‖ 1))) (DomainFamilyAlgebra.norm_p (p := p))
  refine ⟨N, ⟨(p : PadicAlgCl p) ^ N * a, mul_mem (pow_mem (natCast_mem E p) N) ha, ?_⟩, rfl⟩
  rw [norm_mul, norm_pow]
  have h1 : (0 : ℝ) < max ‖a‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  calc ‖(p : PadicAlgCl p)‖ ^ N * ‖a‖ ≤ (max ‖a‖ 1)⁻¹ * max ‖a‖ 1 :=
        mul_le_mul hN.le (le_max_left _ _) (norm_nonneg _) (inv_nonneg.2 h1.le)
    _ = 1 := inv_mul_cancel₀ h1.ne'

theorem exists_smul_poly (θ : PadicAlgCl p) (q : E[X]) :
    ∃ (N : ℕ) (e : (IntegerSubring₂ E)[X]), (p : PadicAlgCl p) ^ N * aeval θ q = e.eval₂ (IntegerSubring₂ E).subtype θ := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨N, e, he⟩ := ha
    obtain ⟨M, d, hd⟩ := hb
    refine ⟨N + M, C ((p : IntegerSubring₂ E) ^ M) * e + C ((p : IntegerSubring₂ E) ^ N) * d, ?_⟩
    simp only [map_add, eval₂_add, eval₂_mul, eval₂_C, ← he, ← hd]
    simp only [map_pow, map_natCast]
    ring
  | monomial i a =>
    obtain ⟨N, a', ha⟩ := exists_smul_int a.2
    refine ⟨N, monomial i a', ?_⟩
    rw [aeval_monomial, eval₂_monomial, Subring.subtype_apply, ← ha]
    exact (mul_assoc _ _ _).symm

theorem exists_rep {R : Type} [CommRing R] [Algebra (IntegerSubring₂ E) R] (c : PadicAlgCl p ⊗[IntegerSubring₂ E] R) :
    ∃ s : Finset (PadicAlgCl p), ∀ θ : PadicAlgCl p, (∀ x ∈ s, ∃ q : E[X], x = aeval θ q) →
      ∃ (N : ℕ) (P : R[X]), ∀ g : R →ₐ[IntegerSubring₂ E] PadicAlgCl p,
        (p : PadicAlgCl p) ^ N * geometricPointOfAlgHom g c = P.eval₂ (g : R →+* PadicAlgCl p) θ := by
  classical
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun θ _ => ⟨0, 0, fun g => by simp⟩⟩
  | tmul x r =>
    refine ⟨{x}, fun θ hθ => ?_⟩
    obtain ⟨q, hq⟩ := hθ x (Finset.mem_singleton_self x)
    obtain ⟨N, e, he⟩ := exists_smul_poly θ q
    refine ⟨N, C r * e.map (algebraMap (IntegerSubring₂ E) R), fun g => ?_⟩
    rw [eval₂_mul, eval₂_C, eval₂_map, AlgHom.comp_algebraMap, geometricPointOfAlgHom, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      ← mul_assoc, hq, he]
    exact mul_comm _ _
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    refine ⟨s ∪ t, fun θ hθ => ?_⟩
    obtain ⟨N, P, hP⟩ := hs θ fun x hx => hθ x (Finset.mem_union_left _ hx)
    obtain ⟨M, Q, hQ⟩ := ht θ fun x hx => hθ x (Finset.mem_union_right _ hx)
    refine ⟨N + M, C ((p : R) ^ M) * P + C ((p : R) ^ N) * Q, fun g => ?_⟩
    simp only [map_add, eval₂_add, eval₂_mul, eval₂_C, ← hP, ← hQ]
    simp only [map_pow, map_natCast]
    ring

theorem exists_theta (s : Finset (PadicAlgCl p)) :
    ∃ θ : PadicAlgCl p, ‖θ‖ ≤ 1 ∧ ∀ x ∈ s, ∃ q : E[X], x = aeval θ q := by
  let K : IntermediateField E (PadicAlgCl p) := IntermediateField.adjoin E (s : Set (PadicAlgCl p))
  have halg : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) E
  have : FiniteDimensional E K := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E K
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right ‖(α : PadicAlgCl p)‖ 1))) (DomainFamilyAlgebra.norm_p (p := p))
  refine ⟨(p : PadicAlgCl p) ^ N * α, ?_, fun x hx => ?_⟩
  · have h1 : (0 : ℝ) < max ‖(α : PadicAlgCl p)‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [norm_mul, norm_pow]
    calc ‖(p : PadicAlgCl p)‖ ^ N * ‖(α : PadicAlgCl p)‖ ≤ (max ‖(α : PadicAlgCl p)‖ 1)⁻¹ * max ‖(α : PadicAlgCl p)‖ 1 :=
          mul_le_mul hN.le (le_max_left _ _) (norm_nonneg _) (inv_nonneg.2 h1.le)
      _ = 1 := inv_mul_cancel₀ h1.ne'
  · have hxK : x ∈ K := IntermediateField.subset_adjoin E _ hx
    have hm : (⟨x, hxK⟩ : K) ∈ (IntermediateField.adjoin E {α}).toSubalgebra := by rw [hα]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite E α),
      Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨q, hq⟩ := hm
    refine ⟨q.comp (C ((p : E) ^ N)⁻¹ * Polynomial.X), ?_⟩
    have e : K.val (aeval α q) = x := congrArg K.val hq
    rw [← aeval_algHom_apply] at e
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_inv₀, map_pow, map_natCast, inv_mul_cancel_left₀
      (pow_ne_zero _ (NeZero.ne (p : PadicAlgCl p)))]
    exact e.symm

theorem exists_monic_integral_map_eq_minpoly (θ : PadicAlgCl p) (h : ‖θ‖ ≤ 1) :
    ∃ μ : (IntegerSubring₂ E)[X], μ.Monic ∧ μ.map (incl E) = minpoly E θ := by
  have halg : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) E
  have hint : IsIntegral E θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hint
  obtain ⟨q, qm, hq⟩ := (DomainFamilyAlgebra.integral_iff (p := p)).2 h
  let qE : E[X] := q.map ((algebraMap ℚ_[p] E).comp (algebraMap ℤ_[p] ℚ_[p]))
  have hd : minpoly E θ ∣ qE := minpoly.dvd E θ (by
    rw [aeval_def, eval₂_map]; exact hq)
  have hd' := Polynomial.map_dvd (algebraMap E (PadicAlgCl p)) hd
  have eq' : qE.map (algebraMap E (PadicAlgCl p)) = q.map (algebraMap ℤ_[p] (PadicAlgCl p)) := by
    rw [Polynomial.map_map]; rfl
  rw [eq'] at hd'
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map (PadicAlgCl p) qm (hm.map _) hd'
  have hc : ∀ i, ((minpoly E θ).coeff i : PadicAlgCl p) ∈ E ∧ ‖((minpoly E θ).coeff i : PadicAlgCl p)‖ ≤ 1 := fun i => by
    refine ⟨((minpoly E θ).coeff i).2, DomainFamilyAlgebra.integral_iff.1 ?_⟩
    obtain ⟨a, ha⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hl i
    rw [Polynomial.coeff_map] at ha
    show IsIntegral ℤ_[p] (algebraMap E (PadicAlgCl p) ((minpoly E θ).coeff i))
    rw [← ha]; exact a.2
  have hl' : minpoly E θ ∈ Polynomial.lifts (incl E) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨μ, hμ, -, μm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl' hm
  exact ⟨μ, μm, hμ⟩

end ArtinAllFieldsProofs.GeometricallyIrreduciblePrime
