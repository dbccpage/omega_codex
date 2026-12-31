import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Irreducibility

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_isIntegral_forall_aeval_eq (ka k : Type) [Field ka] [Finite ka] [Field k] [Algebra ka k] [Algebra.IsAlgebraic ka k]
    (T : Finset k) : ∃ a : k, IsIntegral ka a ∧ ∀ t ∈ T, ∃ p : ka[X], aeval a p = t := by
  let S := IntermediateField.adjoin ka (T : Set k)
  have : FiniteDimensional ka S :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot ka S
  refine ⟨(α : k), Algebra.IsIntegral.isIntegral _, fun t ht => ?_⟩
  have htS : t ∈ S := IntermediateField.subset_adjoin ka _ ht
  have h1 : (⟨t, htS⟩ : S) ∈ IntermediateField.adjoin ka {α} := by rw [hα]; trivial
  have h2 : (⟨t, htS⟩ : S) ∈ (IntermediateField.adjoin ka {α}).toSubalgebra := h1
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
    Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨p, hp⟩ := h2
  refine ⟨p, ?_⟩
  have := congrArg (fun z : S => (z : k)) hp
  simp only at this
  rw [← this]
  exact Polynomial.aeval_algHom_apply S.val α p

theorem minpoly_algebraMap_const_eq_map {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] [Field L]
    [Algebra k L] [Algebra K L] (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (hc : ∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a)) {a : k}
    (ha : IsIntegral ka a) : minpoly K (algebraMap k L a) = (minpoly ka a).map (algebraMap ka K) := by
  have hm := minpoly.monic ha
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_map_of_algebraically_closed_in hK hm (minpoly.irreducible ha)) ?_ (hm.map _)).symm
  have he : (algebraMap K L).comp (algebraMap ka K) = (algebraMap k L).comp (algebraMap ka k) := RingHom.ext hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, he, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem linearIndependent_pow_const {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] [Field L]
    [Algebra k L] [Algebra K L] (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (hc : ∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a)) {a : k}
    (ha : IsIntegral ka a) :
    LinearIndependent K fun i : Fin (minpoly ka a).natDegree => (algebraMap k L a) ^ (i : ℕ) := by
  have h := linearIndependent_pow (K := K) (algebraMap k L a)
  rw [minpoly_algebraMap_const_eq_map hK hc ha, (minpoly.monic ha).natDegree_map] at h
  exact h

theorem linearIndependent_algebraMap_geometric {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    [Algebra.IsAlgebraic ka k] [Field L] [Algebra k L] [Algebra K L]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (hc : ∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a)) {ι : Type}
    (b : ι → K) (hb : LinearIndependent ka b) : LinearIndependent k fun i => algebraMap K L (b i) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨a, ha, hT⟩ := exists_isIntegral_forall_aeval_eq ka k (s.image g)
  have hm : (minpoly ka a).Monic := minpoly.monic ha
  have hP1 : minpoly ka a ≠ 1 := minpoly.ne_one ka a
  choose! p hp using fun j (hj : j ∈ s) => hT (g j) (Finset.mem_image_of_mem g hj)
  have hr : ∀ j ∈ s, g j = ∑ m : Fin (minpoly ka a).natDegree,
      algebraMap ka k ((p j %ₘ minpoly ka a).coeff m) * a ^ (m : ℕ) := by
    intro j hj
    rw [← hp j hj, ← aeval_modByMonic_eq_self_of_root (minpoly.aeval ka a),
      aeval_eq_sum_range' (natDegree_modByMonic_lt _ hm hP1), Finset.sum_range]
    simp only [Algebra.smul_def]
  have key : ∑ m : Fin (minpoly ka a).natDegree,
      (∑ j ∈ s, (p j %ₘ minpoly ka a).coeff m • b j) • (algebraMap k L a) ^ (m : ℕ) = 0 := by
    rw [← hg, Finset.sum_congr rfl (fun j hj => congrArg (· • algebraMap K L (b j)) (hr j hj))]
    simp only [Algebra.smul_def, Finset.sum_mul, map_sum, map_mul, map_pow, hc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_pow_const hK hc ha)
    (fun m => ∑ j ∈ s, (p j %ₘ minpoly ka a).coeff m • b j) key
  have hcz : ∀ m : Fin (minpoly ka a).natDegree, ∀ j ∈ s, (p j %ₘ minpoly ka a).coeff m = 0 :=
    fun m => linearIndependent_iff'.1 hb s (fun j => (p j %ₘ minpoly ka a).coeff m) (h0 m)
  rw [hr i hi]
  simp [hcz _ i hi]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
