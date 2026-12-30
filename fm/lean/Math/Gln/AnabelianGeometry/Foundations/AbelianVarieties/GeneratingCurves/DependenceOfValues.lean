import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.PolynomialDependence
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical Polynomial

namespace PadicSections.G.DependentValues

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem aeval_mem_adj (L : IntermediateField K Ω) (y : Ω) {q : Polynomial Ω}
    (hq : ∀ j, q.coeff j ∈ L) : aeval y q ∈ IntermediateField.adjoin L {y} := by
  have hl : q ∈ Polynomial.lifts (algebraMap L Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩
  obtain ⟨q', hq'⟩ := hl
  rw [← hq', Polynomial.coe_mapRingHom, aeval_map_algebraMap]
  exact IntermediateField.algebra_adjoin_le_adjoin L {y} (Polynomial.aeval_mem_adjoin_singleton L y)

theorem dep_vals (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω)
    (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (P : C.CurvePlace₂) (hP : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P.1) {t : C.F} (htL : t ∈ C.FunctionSubfieldOver L)
    (htc : t ∉ Set.range (algebraMap Ω C.F)) (htr : Transcendental L (C.vl P t)) :
    ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (x : ι → C.F), (∀ i, x i ∈ C.FunctionSubfieldOver L) → N < Fintype.card ι →
      ∃ c : ι → Ω, (∀ i, c i ∈ IntermediateField.adjoin L {C.vl P t}) ∧ (∃ i, c i ≠ 0) ∧
        ∑ i, c i * C.vl P (x i) = 0 := by
  obtain ⟨N, hN⟩ := PadicSections.G.AlgebraicOverParameter.dep_t hF (PadicSections.G.CurveTranscendenceDegree.transc hF htc)
  refine ⟨N, fun ι _ x hx hcard => ?_⟩
  obtain ⟨p, ⟨i0, hi0⟩, hsum⟩ := hN ι x hcard
  have hp0 : p i0 ≠ 0 := fun h => hi0 (by rw [h, map_zero])
  set M := ∑ i, (p i).natDegree with hM
  have hdeg : ∀ i, (p i).natDegree < M + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i => (p i).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set e := Fintype.equivFin (ι × Fin (M + 1))
  set y : Fin (Fintype.card (ι × Fin (M + 1))) → C.F :=
    fun k => t ^ ((e.symm k).2 : ℕ) * x (e.symm k).1 with hy
  have hre : ∀ b : ι → ℕ → Ω, ∑ k, b (e.symm k).1 (e.symm k).2 • y k =
      ∑ i, ∑ j ∈ Finset.range (M + 1), b i j • (t ^ j * x i) := by
    intro b
    rw [Equiv.sum_comp e.symm (fun s : ι × Fin (M + 1) => b s.1 s.2 • (t ^ (s.2 : ℕ) * x s.1)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun j => b i j • (t ^ j * x i)) (M + 1)
  have hexp : ∀ q : ι → Polynomial Ω, (∀ i, (q i).natDegree < M + 1) →
      ∑ i, aeval t (q i) * x i = ∑ i, ∑ j ∈ Finset.range (M + 1), (q i).coeff j • (t ^ j * x i) := by
    intro q hq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_eq_sum_range' (hq i), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _
  have h1 : ∑ k, (p (e.symm k).1).coeff (e.symm k).2 • y k = 0 := by
    rw [hre (fun i j => (p i).coeff j), ← hexp p hdeg, hsum]
  set c0 := (p i0).coeff (p i0).natDegree with hc0
  have hyp375 : c0 ≠ 0 := by
    rw [hc0, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.2 hp0
  obtain ⟨π, hπ⟩ : ∃ π : Module.Dual L Ω, π c0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hyp375 ((Module.forall_dual_apply_eq_zero_iff L c0).1 hcon)
  have hyL : ∀ k, y k ∈ C.FunctionSubfieldOver L := fun k => mul_mem (pow_mem htL _) (hx _)
  have h2 := hLD π _ _ _ hyL h1
  rw [hre (fun i j => ((π ((p i).coeff j) : L) : Ω))] at h2
  set q : ι → Polynomial Ω := fun i =>
    ∑ j ∈ Finset.range (M + 1), monomial j ((π ((p i).coeff j) : L) : Ω) with hq
  have hqc : ∀ i j, (q i).coeff j = if j ∈ Finset.range (M + 1) then ((π ((p i).coeff j) : L) : Ω) else 0 := by
    intro i j
    rw [hq]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  have hqL : ∀ i j, (q i).coeff j ∈ L := by
    intro i j; rw [hqc]; split_ifs
    · exact (π _).2
    · exact IntermediateField.zero_mem _
  have hqdeg : ∀ i, (q i).natDegree < M + 1 := by
    intro i
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_) (Nat.lt_succ_self M)
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have h3 : ∑ i, aeval t (q i) * x i = 0 := by
    rw [hexp q hqdeg, ← h2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [hqc, if_pos hj]
  have hq0 : q i0 ≠ 0 := by
    intro h0
    have h4 := congrArg (fun r : Polynomial Ω => r.coeff (p i0).natDegree) h0
    simp only [hqc, Polynomial.coeff_zero, Finset.mem_range.2 (hdeg i0), if_true] at h4
    exact hπ (by exact_mod_cast h4)
  have hxP : ∀ i, x i ∈ P.1 := fun i => hP _ (hx i)
  have htP : t ∈ P.1 := hP _ htL
  have hmem : ∀ i, aeval t (q i) * x i ∈ P.1 := fun i =>
    mul_mem ((C.placeValue_aeval hF hΩ P htP (q i)).1) (hxP i)
  have hv := (C.placeValue_sum hF hΩ P Finset.univ _ fun i _ => hmem i).2
  rw [h3] at hv
  have hv0 : C.vl P 0 = 0 := by
    have := (C.placeValue_aeval hF hΩ P htP 0).2
    simpa using this
  rw [hv0] at hv
  refine ⟨fun i => aeval (C.vl P t) (q i), fun i => aeval_mem_adj L _ (hqL i), ⟨i0, fun h => htr ?_⟩, ?_⟩
  · exact PadicSections.G.ThetaVarieties.isAlgebraic_of_coeff_mem_of_aeval_eq_zero L (p := q i0) (hqL i0) hq0 h
  · rw [hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.placeValue_mul₃ hF hΩ P ((C.placeValue_aeval hF hΩ P htP (q i)).1) (hxP i),
      (C.placeValue_aeval hF hΩ P htP (q i)).2]

end PadicSections.G.DependentValues
