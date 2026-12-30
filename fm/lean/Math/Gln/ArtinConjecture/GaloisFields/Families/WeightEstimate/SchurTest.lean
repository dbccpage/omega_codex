import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.CrossTerms
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem schur_sym {ι : Type} (F : Finset ι) (R : ι → ι → Prop) (hR : ∀ p q, R p q → R q p) (w : ι → ℝ) :
    ∑ p ∈ F, ∑ q ∈ F, (if R p q then w p * w q else 0) ≤
      ∑ p ∈ F, w p ^ 2 * ((F.filter (fun q => R p q)).card : ℝ) := by
  have h1 : ∀ p q, (if R p q then w p * w q else 0) ≤
      (1 / 2) * (if R p q then w p ^ 2 else 0) + (1 / 2) * (if R p q then w q ^ 2 else 0) := fun p q => by
    split_ifs
    · nlinarith [sq_nonneg (w p - w q)]
    · simp
  have h2 : ∑ p ∈ F, ∑ q ∈ F, (if R p q then w q ^ 2 else 0) = ∑ p ∈ F, ∑ q ∈ F, (if R p q then w p ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases h : R p q
    · rw [if_pos h, if_pos (hR p q h)]
    · rw [if_neg h, if_neg (fun h' => h (hR q p h'))]
  have h3 : ∀ p, ∑ q ∈ F, (if R p q then w p ^ 2 else 0) = w p ^ 2 * ((F.filter (fun q => R p q)).card : ℝ) := fun p => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ p ∈ F, ∑ q ∈ F, (if R p q then w p * w q else 0)
      ≤ ∑ p ∈ F, ∑ q ∈ F, ((1 / 2) * (if R p q then w p ^ 2 else 0) + (1 / 2) * (if R p q then w q ^ 2 else 0)) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h1 p q
    _ = (1 / 2) * ∑ p ∈ F, ∑ q ∈ F, (if R p q then w p ^ 2 else 0) +
          (1 / 2) * ∑ p ∈ F, ∑ q ∈ F, (if R p q then w q ^ 2 else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ p ∈ F, w p ^ 2 * ((F.filter (fun q => R p q)).card : ℝ) := by
        rw [h2, Finset.sum_congr rfl fun p _ => h3 p]; ring

theorem count_place {B : Base} (W : TowerWithFamilies B) (F : Finset B.P) (hF : ∀ p ∈ F, 2 * deg p ≤ W.n) (p : B.P) :
    ((F.filter (fun q => pl p = pl q)).card : ℝ) ≤ W.n := by
  have h : (F.filter (fun q => pl p = pl q)).card ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 (W.n / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.1.2.1, (q.1.2.2 : ℕ))) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
    · have hq' := Finset.mem_filter.1 hq
      have h1 := hF q hq'.1
      have h2 : 1 ≤ (q.1.2.2 : ℕ) := q.1.2.2.pos
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, Finset.coe_Icc, Set.mem_Icc, true_and]
      refine ⟨h2, ?_⟩
      unfold deg at h1
      omega
    · have a := (Finset.mem_filter.1 hq).2
      have b := (Finset.mem_filter.1 hq').2
      simp only [Prod.mk.injEq] at e
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext e.1 (PNat.coe_injective e.2))
      exact (a.symm.trans b)
  have hc : ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 (W.n / 2)).card ≤ W.n := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc]
    omega
  exact_mod_cast h.trans hc

end ArtinGaloisProofs.TraceWeightEstimate
