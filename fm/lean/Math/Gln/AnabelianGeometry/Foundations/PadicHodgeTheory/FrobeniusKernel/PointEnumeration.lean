import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.DivisorLemmas
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

def PointFrobeniusIndexEquiv (n N : ℕ) : Fin n × Fin N × Bool ≃ Fin (Fintype.card (Fin n × Fin N × Bool)) :=
  Fintype.equivFin _
def EnumeratedDiscIndex {n N : ℕ} (t : Fin (Fintype.card (Fin n × Fin N × Bool))) : Fin n := ((PointFrobeniusIndexEquiv n N).symm t).1
def EnumeratedPoint {B : Type} [Monoid B] {n N : ℕ} (y : Fin n → Fin N → B) (q : ℕ)
    (t : Fin (Fintype.card (Fin n × Fin N × Bool))) : B :=
  if ((PointFrobeniusIndexEquiv n N).symm t).2.2 then y ((PointFrobeniusIndexEquiv n N).symm t).1 ((PointFrobeniusIndexEquiv n N).symm t).2.1 ^ q
  else y ((PointFrobeniusIndexEquiv n N).symm t).1 ((PointFrobeniusIndexEquiv n N).symm t).2.1
def EnumeratedMultiplicity {n N : ℕ} (q : ℕ) (t : Fin (Fintype.card (Fin n × Fin N × Bool))) : ℤ :=
  if ((PointFrobeniusIndexEquiv n N).symm t).2.2 then 1 else -(q : ℤ)

theorem sum_enumeratedMultiplicity_smul {B A : Type} [Monoid B] [AddCommGroup A] {n N : ℕ} (X : Fin n → B → A) (y : Fin n → Fin N → B) (q : ℕ) :
    ∑ t, EnumeratedMultiplicity (n := n) (N := N) q t • X (EnumeratedDiscIndex t) (EnumeratedPoint y q t) =
      ∑ j, ∑ i, (X j (y j i ^ q) - q • X j (y j i)) := by
  have := Equiv.sum_comp (PointFrobeniusIndexEquiv n N).symm
    (fun p : Fin n × Fin N × Bool => (if p.2.2 then (1 : ℤ) else -(q : ℤ)) • X p.1 (if p.2.2 then y p.1 p.2.1 ^ q else y p.1 p.2.1))
  simp only [EnumeratedMultiplicity, EnumeratedDiscIndex, EnumeratedPoint]
  rw [this, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, one_smul, Bool.false_eq_true, if_false, neg_smul, natCast_zsmul, sub_eq_add_neg]

theorem norm_enumeratedPoint_lt_one {B : Type} [NormedField B] {n N : ℕ} (y : Fin n → Fin N → B) (q : ℕ) (hq : q ≠ 0)
    (hy : ∀ j i, ‖y j i‖ < 1) (t : Fin (Fintype.card (Fin n × Fin N × Bool))) : ‖EnumeratedPoint y q t‖ < 1 := by
  unfold EnumeratedPoint
  split_ifs
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hy _ _) hq
  · exact hy _ _
end PadicSections.G.LocalCurveModels
