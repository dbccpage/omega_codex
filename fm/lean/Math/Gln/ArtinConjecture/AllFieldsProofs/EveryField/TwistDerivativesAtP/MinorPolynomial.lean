import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

theorem pow_eq_sum_range {R : Type} [CommRing R] {Q : Polynomial B} (hQ : Q.Monic) (h1 : Q ≠ 1) (f : B →+* R) (b : R)
    (hb : (Q.map f).IsRoot b) (m : ℕ) :
    b ^ m = ∑ i ∈ Finset.range Q.natDegree, f ((Polynomial.modByMonic (Polynomial.X ^ m) Q).coeff i) * b ^ i := by
  have h := congrArg (Polynomial.eval₂ f b) (Polynomial.modByMonic_add_div (Polynomial.X ^ m) Q)
  have hQ0 : Polynomial.eval₂ f b Q = 0 := by rw [← Polynomial.eval_map]; exact hb
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero, Polynomial.eval₂_X_pow] at h
  rw [← h, Polynomial.eval₂_eq_sum_range' f (Polynomial.natDegree_modByMonic_lt _ hQ h1)]

theorem minor_poly {A : Type} [CommRing A] [Algebra B A] {Q : Polynomial B} (d : Q.IsDistinguishedAt (maximalIdeal B))
    (x₁ x₂ x₃ x₄ : ℕ → A) : ∃ z : ℕ → A, ∀ {R V : Type} [CommRing R] [CommRing V] [Algebra R V] (f : B →+* R) (ρ : A →+* V),
      (∀ (c : B) x, ρ (c • x) = f c • ρ x) → ∀ b : R, (Q.map f).IsRoot b →
      (∑ j ∈ Finset.range Q.natDegree, b ^ j • ρ (x₁ j)) * (∑ j ∈ Finset.range Q.natDegree, b ^ j • ρ (x₂ j)) -
        (∑ j ∈ Finset.range Q.natDegree, b ^ j • ρ (x₃ j)) * (∑ j ∈ Finset.range Q.natDegree, b ^ j • ρ (x₄ j)) =
      ∑ i ∈ Finset.range Q.natDegree, b ^ i • ρ (z i) := by
  classical
  by_cases h1 : Q = 1
  · refine ⟨fun _ => 0, ?_⟩
    intro R V _ _ _ f ρ hρ b hb
    have : Q.natDegree = 0 := by rw [h1, Polynomial.natDegree_one]
    simp [this]
  refine ⟨fun i => ∑ j ∈ Finset.range Q.natDegree, ∑ l ∈ Finset.range Q.natDegree,
    (Polynomial.modByMonic (Polynomial.X ^ (j + l)) Q).coeff i • (x₁ j * x₂ l - x₃ j * x₄ l), ?_⟩
  intro R V _ _ _ f ρ hρ b hb
  have hp := pow_eq_sum_range d.monic h1 f b hb
  calc _ = ∑ j ∈ Finset.range Q.natDegree, ∑ l ∈ Finset.range Q.natDegree,
          b ^ (j + l) • ρ (x₁ j * x₂ l - x₃ j * x₄ l) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← smul_sub, map_sub, map_mul, map_mul]
    _ = ∑ j ∈ Finset.range Q.natDegree, ∑ l ∈ Finset.range Q.natDegree, ∑ i ∈ Finset.range Q.natDegree,
          b ^ i • ρ ((Polynomial.modByMonic (Polynomial.X ^ (j + l)) Q).coeff i • (x₁ j * x₂ l - x₃ j * x₄ l)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hp, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hρ, smul_smul, mul_comm (b ^ i)]
    _ = _ := by
        simp only [map_sum, Finset.smul_sum]
        exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)).symm


end ArtinAllFieldsProofs.KuranishiAtP
