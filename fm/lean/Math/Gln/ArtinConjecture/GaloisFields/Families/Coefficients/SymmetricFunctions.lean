import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Statement
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField

set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedFormCoefficients
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

theorem esymm_cons {R : Type} [CommRing R] (x : R) (s : Multiset R) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]

theorem esymm_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : Multiset R) (k : ℕ) :
    (s.map φ).esymm k = φ (s.esymm k) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, map_multiset_prod]

theorem esymm_top {R : Type} [CommRing R] (s : Multiset R) : s.esymm s.card = s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm]
  | cons x s ih =>
    rw [Multiset.card_cons, esymm_cons, ih, Multiset.prod_cons]
    simp [Multiset.esymm, Multiset.powersetCard_eq_empty]

theorem coeff_prod {R : Type} [CommRing R] (s : Multiset R) :
    ∀ k, (s.map fun z => 1 - Polynomial.C z * Polynomial.X).prod.coeff k = (-1) ^ k * s.esymm k := by
  induction s using Multiset.induction_on with
  | empty => intro k; rcases k with _ | k <;> simp [Multiset.esymm, Polynomial.coeff_one, Multiset.powersetCard_zero_right]
  | cons x s ih =>
    intro k
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_C_mul]
    rcases k with _ | k
    · simp [ih, Multiset.esymm]
    · rw [Polynomial.coeff_X_mul, ih, ih, esymm_cons, pow_succ]; ring

theorem esymm_norm {p : ℕ} [Fact p.Prime] (s : Multiset (Ql p)) (h : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ∀ k, ‖s.esymm k‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => intro k; rcases k with _ | k <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons x s ih =>
    have ih := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    intro k
    rcases k with _ | k
    · simp [Multiset.esymm]
    · rw [esymm_cons]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih _) ?_)
      rw [norm_mul]
      exact mul_le_one₀ (h x (Multiset.mem_cons_self x s)) (norm_nonneg _) (ih k)

theorem prod_norm {p : ℕ} [Fact p.Prime] (s : Multiset (Ql p)) (h : ∀ x ∈ s, ‖x‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, norm_mul, h x (Multiset.mem_cons_self x s), one_mul]
    exact ih fun y hy => h y (Multiset.mem_cons_of_mem hy)

theorem Oof_iff {B : Base} {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} {x : Ql B.p} :
    x ∈ Oof B Ep ↔ x ∈ Ep ∧ ‖x‖ ≤ 1 := by
  simp [Oof, Subring.mem_inf, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  try rfl

variable {B : Base} {D : Datum B} {c : Coef B}

theorem closed_O (c : Coef B) : IsClosed (Oof B c.Ep : Set (Ql B.p)) := by
  have := c.fin
  have : FiniteDimensional ℚ_[B.p] c.Ep.toSubalgebra.toSubmodule := c.fin
  have e : (Oof B c.Ep : Set (Ql B.p)) = (c.Ep.toSubalgebra.toSubmodule : Set (Ql B.p)) ∩ {x | ‖x‖ ≤ 1} := by
    ext x; exact Oof_iff
  rw [e]
  exact (Submodule.closed_of_finiteDimensional _).inter (isClosed_le continuous_norm continuous_const)

theorem weight_extension_mem_integers (χ : Arith D) (hμ : χ.μ = 1) {f : WeightIwasawaAlgebra D c →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) (x : WeightIwasawaAlgebra D c) :
    f x ∈ Oof B c.Ep := by
  refine (closed_O c).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hp : ((B.p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp
  obtain ⟨v, hv, h, -⟩ := ArtinGaloisProofs.ComplexRankBound.gen_approx (Oof B c.Ep) (fun a : c.O => (a : Ql B.p)) (fun g => (χ.μ g : Ql B.p))
    (fun a => a.2) (fun g => by rw [hμ]; exact one_mem _) f f hf.1 hf.1 hf.2.1 hf.2.1 _ (hf.2.2 k) (hf.2.2 k) x
  exact ⟨v, hv, by rw [dist_eq_norm]; exact lt_of_le_of_lt h hk⟩

theorem scalar_value_mem_integers (χ : Arith D) (hμ : χ.μ = 1) (hδ : χ.δ = 1) {n : ℕ} {g : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hg : EvS χ n g)
    (x : LevelWeightDiamondAlgebra D c n) : g x ∈ Oof B c.Ep := by
  induction x using ArtinGaloisProofs.ComplexRankBound.levelRing_induction_on with
  | single d a =>
    rw [map_mul, hg.2, hδ, MonoidHom.one_apply, Units.val_one, mul_one]
    exact weight_extension_mem_integers χ hμ hg.1 a
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

end ArtinGaloisProofs.DescendedFormCoefficients
