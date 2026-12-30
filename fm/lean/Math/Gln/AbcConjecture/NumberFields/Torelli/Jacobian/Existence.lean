import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private lemma abelJacobi_sum_single_sub {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {Λ : AddSubgroup W} (c : Curve Λ) {n : ℕ} (P Q : Fin n → c.C) :
    c.aj (∑ k, (Finsupp.single (Q k) 1 - Finsupp.single (P k) 1)) =
      ∑ k, (c.x (Q k) - c.x (P k)) := by
  unfold Curve.aj
  rw [← Finsupp.sum_finsetSum_index (fun R => zero_smul ℤ (c.x R))
    (fun R i j => add_smul i j (c.x R))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.sum_sub_index (fun R i j => sub_smul i j (c.x R)),
    Finsupp.sum_single_index (zero_smul ℤ (c.x (Q k))),
    Finsupp.sum_single_index (zero_smul ℤ (c.x (P k))),
    one_smul, one_smul]

theorem Abel.top_proof [UptoEnergy] : BasisExists → Pairing → AbelMap → Onto → AbelDual → AbelSum → JacobianExists := by
  intro hB hP hM hO hD hS S
  obtain ⟨φ, hφ⟩ := hB S
  obtain ⟨hint, -, hdisc⟩ := hP S _ φ hφ
  obtain ⟨m, hmin, hx⟩ := hM S _ φ hφ
  refine ⟨S.lattice φ, m.curve,
    ⟨hdisc, fun v => ⟨fun hv y hy => hint v hv y hy, fun hvy => ?_⟩⟩, rfl, hmin⟩
  obtain ⟨n, P, Q, I, hJ, rfl⟩ := hO S _ φ v hφ
  obtain ⟨a, ha⟩ := hD S _ φ n P Q I hφ hJ hvy
  have hsum := hS _ (S.lattice φ) m.curve a _ ha
  rw [abelJacobi_sum_single_sub] at hsum
  have hsplit : ∑ k, S.vecOf φ (I k) = ∑ k, (m.curve.x (Q k) - m.curve.x (P k)) -
      ∑ k, (m.curve.x (Q k) - m.curve.x (P k) - S.vecOf φ (I k)) := by
    rw [← Finset.sum_sub_distrib]
    simp
  rw [hsplit]
  exact sub_mem hsum (sum_mem fun k _ => hx _ _ _ (hJ k))

end AbcNumberFields.Torelli
