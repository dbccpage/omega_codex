import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.SeparatingRootCounts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexPlaceFiniteSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.SphericalZetaIntegral GeneralLinearForms.ComplexPlaces

def HasFiniteSupportOffZero (o : ℂ → ℤ) : Prop := {z : ℂ | z ≠ 0 ∧ o z ≠ 0}.Finite

theorem HasFiniteSupportOffZero.add {a b : ℂ → ℤ} (ha : HasFiniteSupportOffZero a) (hb : HasFiniteSupportOffZero b) : HasFiniteSupportOffZero fun z => a z + b z := by
  refine (ha.union hb).subset fun z hz => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
  exact hz.2 (by show a z + b z = 0; rw [h.1 hz.1, h.2 hz.1, add_zero])
theorem HasFiniteSupportOffZero.sub {a b : ℂ → ℤ} (ha : HasFiniteSupportOffZero a) (hb : HasFiniteSupportOffZero b) : HasFiniteSupportOffZero fun z => a z - b z := by
  refine (ha.union hb).subset fun z hz => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
  exact hz.2 (by show a z - b z = 0; rw [h.1 hz.1, h.2 hz.1, sub_zero])
theorem HasFiniteSupportOffZero.sum {ι : Type} (s : Finset ι) (a : ι → ℂ → ℤ) (h : ∀ i ∈ s, HasFiniteSupportOffZero (a i)) : HasFiniteSupportOffZero fun z => ∑ i ∈ s, a i z := by
  induction s using Finset.induction_on with
  | empty => simp [HasFiniteSupportOffZero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem fs_form (α : List ℂ) (p : Multiset ℂ) (Q : ℂ) (hQ : Q ≠ 0) (o : ℂ → ℤ) (h : ∀ z ≠ 0, o z = (α.count z : ℤ) - α.count (z / Q) - p.count z) : HasFiniteSupportOffZero o := by
  refine ((α.toFinset ∪ α.toFinset.image (· * Q) ∪ p.toFinset).finite_toSet).subset fun z hz => ?_
  by_contra hn
  simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe, List.mem_toFinset, Set.mem_image, Multiset.mem_toFinset, not_or, not_exists, not_and] at hn
  refine hz.2 ?_
  rw [h z hz.1, List.count_eq_zero_of_not_mem hn.1.1, List.count_eq_zero_of_not_mem (fun hm => hn.1.2 _ hm (div_mul_cancel₀ z hQ)), Multiset.count_eq_zero_of_notMem hn.2]
  simp

theorem hasFiniteSupportOffZero_of_hasRationalZetaIntegral (hq1 : NumberFieldPlaces.St_q1) (ho4 : WhittakerRays.St_o4) {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (o : ℂ → ℤ) (ho : HasRationalZetaIntegral v f o) (hE : Eigen f) : HasFiniteSupportOffZero o := by
  obtain ⟨α, p, _, _, _, _, h⟩ := ho4 k v f o ho hE
  refine fs_form α p (q v) ?_ o h
  have := (hq1 k).1 v
  exact_mod_cast (by linarith : q v ≠ 0)

end GeneralLinearForms.Proofs₂.ComplexPlaceFiniteSupport
