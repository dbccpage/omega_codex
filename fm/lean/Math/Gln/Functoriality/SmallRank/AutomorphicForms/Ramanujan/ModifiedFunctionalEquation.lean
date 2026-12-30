import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.SegmentMultiplicativity
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanStrings
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LPolynomialDegree
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.HermitianForms
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.GeneralLinearLocalCase
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.UnramifiedBlockEpsilon
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
def LR {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {n N : ℕ} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) v)) (f f' : SymplecticTransfer.Fam n v)
    (z : Fin f.β.r → ℂ) (z' : Fin f'.β.r → ℂ) (R Rd : ℂ[X]) : Prop :=
  ∀ (P Pd : Fin f.β.r → ℂ[X]) (ε : Fin f.β.r → ℂ → ℂ) (P' Pd' : Fin f'.β.r → ℂ[X]) (ε' : Fin f'.β.r → ℂ → ℂ),
    (∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) (ψv v) (P i) (Pd i) (ε i)) →
    (∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f'.δ i))) (ψv v) (P' i) (Pd' i) (ε' i)) → ∀ s : ℂ,
    (∏ i, evq v (P i) (s + z i)) = (∏ i, evq v (P' i) (s + z' i)) * evq v R s ∧
    (∏ i, evq v (Pd i) (s - z i)) = (∏ i, evq v (Pd' i) (s - z' i)) * evq v Rd s ∧
    (∏ i, ε i (s + z i)) * evq v R s = (∏ i, ε' i (s + z' i)) * evq v Rd (1 - s)
theorem poly_evq_polynomial {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) (P : ℂ[X]) : RankinSelbergTheory.Poly (evq v P) := fun a b => by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ((SymplecticTransfer.qv v : ℝ) ^ (-a))).exists_bound_of_continuousOn P.continuous.continuousOn
  refine ⟨C, 0, fun s h1 h2 => ?_⟩
  simp only [pow_zero, mul_one]
  refine hC _ ?_
  rw [mem_closedBall_zero_iff, show ((SymplecticTransfer.qv v : ℂ)) = ((SymplecticTransfer.qv v : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]
  exact Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le (by simpa using h1)
theorem poly_prod {ι : Type} (W : Finset ι) (f : ι → ℂ → ℂ) (h : ∀ i ∈ W, RankinSelbergTheory.Poly (f i)) : RankinSelbergTheory.Poly fun s => ∏ i ∈ W, f i s := by
  induction W using Finset.induction_on with
  | empty => exact fun a b => ⟨1, 0, fun s _ _ => by simp⟩
  | insert i W hi ih =>
    simp only [Finset.prod_insert hi]
    exact BaseChangeAndInduction.Cv.poly_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
variable {k : Fld} [NumberField k] [IsCMField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {n N : ℕ} {b0 : ℝ}
theorem functional_equation_of_modified_places {φ φ' : AutomorphicTensorProduct.Datum S n b0} {τ : Cusp k (Fin N)} (W : Finset (SymplecticTransfer.Pf k S)) (R Rd : SymplecticTransfer.Pf k S → ℂ[X])
    (hW : ∀ v ∉ W, R v = 1 ∧ Rd v = 1)
    (hL : ∀ v, LR (τ.loc v.1) (φ.fam v) (φ'.fam v) (φ.z v) (φ'.z v) (R v) (Rd v))
    (hex : ∃ P Pd ε, φ.HasRankinSelbergLocalFactors τ P Pd ε)
    (hnz : ∀ P Pd ε, φ.HasRankinSelbergLocalFactors τ P Pd ε → ∀ v ∈ W, ∀ s : ℂ, b0 + 2 ≤ s.re →
      (∏ i, evq v.1 (P v i) (s + φ.z v i)) ≠ 0 ∧ (∏ i, evq v.1 (Pd v i) (s - φ.z v i)) ≠ 0)
    (hfin : ∀ P Pd ε, φ.HasRankinSelbergLocalFactors τ P Pd ε → ∀ t : ℂ, (Function.mulSupport fun v => ∏ i, ε v i (t + φ.z v i)).Finite)
    {g E : ℂ → ℂ} (h : φ.IsFunctionalEquationContinuation τ g E) : φ'.IsFunctionalEquationContinuation τ g (fun s => E s * ∏ v ∈ W, evq v.1 (R v) s) := by
  obtain ⟨dE, pE, fE⟩ := h
  refine ⟨dE.mul (Differentiable.fun_finset_prod fun v _ => BaseChangeAndInduction.G.differentiable_evalQPow (x := ptV k v.1) _),
    BaseChangeAndInduction.Cv.poly_mul pE (poly_prod _ _ fun v _ => poly_evq_polynomial _ _), fun P' Pd' ε' hL' s hs => ?_⟩
  obtain ⟨P, Pd, ε, hP⟩ := hex
  obtain ⟨d, h1, h2, h3⟩ := fE P Pd ε hP s hs
  have one : ∀ v ∉ W, ∀ u : ℂ, evq v.1 (R v) u = 1 ∧ evq v.1 (Rd v) u = 1 := fun v hv u => by
    rw [(hW v hv).1, (hW v hv).2]; simp [evq]
  have loc := fun v u => hL v (P v) (Pd v) (ε v) (P' v) (Pd' v) (ε' v) (hP v) (hL' v) u
  have c1 : ∀ v, (∏ i, evq v.1 (P' v i) (s + φ'.z v i))⁻¹ = (∏ i, evq v.1 (P v i) (s + φ.z v i))⁻¹ * evq v.1 (R v) s := fun v => by
    rw [(loc v s).1]
    by_cases hv : v ∈ W
    · have a := (hnz P Pd ε hP v hv s hs).1
      rw [(loc v s).1] at a
      have := right_ne_zero_of_mul a
      have := left_ne_zero_of_mul a
      field_simp
    · simp [(one v hv s).1]
  have c2 : ∀ v, (∏ i, evq v.1 (Pd' v i) (s - φ'.z v i))⁻¹ = (∏ i, evq v.1 (Pd v i) (s - φ.z v i))⁻¹ * evq v.1 (Rd v) s := fun v => by
    rw [(loc v s).2.1]
    by_cases hv : v ∈ W
    · have a := (hnz P Pd ε hP v hv s hs).2
      rw [(loc v s).2.1] at a
      have := right_ne_zero_of_mul a
      have := left_ne_zero_of_mul a
      field_simp
    · simp [(one v hv s).2]
  have p1 : HasProd (fun v => evq v.1 (R v) s) (∏ v ∈ W, evq v.1 (R v) s) :=
    hasProd_prod_of_ne_finset_one fun v hv => (one v hv s).1
  have p2 : HasProd (fun v => evq v.1 (Rd v) s) (∏ v ∈ W, evq v.1 (Rd v) s) :=
    hasProd_prod_of_ne_finset_one fun v hv => (one v hv s).2
  refine ⟨d * ∏ v ∈ W, evq v.1 (Rd v) s, ?_, ?_, ?_⟩
  · simpa only [c1] using h1.mul p1
  · simpa only [c2] using h2.mul p2
  · set A : SymplecticTransfer.Pf k S → ℂ := fun v => ∏ i, ε v i (1 - s + φ.z v i)
    set B : SymplecticTransfer.Pf k S → ℂ := fun v => ∏ i, ε' v i (1 - s + φ'.z v i)
    set C : SymplecticTransfer.Pf k S → ℂ := fun v => evq v.1 (R v) (1 - s)
    set D : SymplecticTransfer.Pf k S → ℂ := fun v => evq v.1 (Rd v) s
    have e : ∀ v, A v * C v = B v * D v := fun v => by
      have := (loc v (1 - s)).2.2
      simpa only [sub_sub_cancel] using this
    have fA : (Function.mulSupport A).Finite := hfin P Pd ε hP (1 - s)
    have fC : (Function.mulSupport C).Finite := W.finite_toSet.subset fun v hv => by
      by_contra c
      exact hv (one v (by simpa using c) _).1
    have fD : (Function.mulSupport D).Finite := W.finite_toSet.subset fun v hv => by
      by_contra c
      exact hv (one v (by simpa using c) _).2
    have fB : (Function.mulSupport B).Finite := (fA.union W.finite_toSet).subset fun v hv => by
      by_contra c
      simp only [Set.mem_union, not_or, Function.mem_mulSupport, not_not, Finset.mem_coe] at c
      apply hv
      have := e v
      rw [c.1, show C v = 1 from (one v c.2 _).1, show D v = 1 from (one v c.2 _).2] at this
      simpa using this.symm
    have pC : ∏ᶠ v, C v = ∏ v ∈ W, C v := finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra c
      exact hv (one v (by simpa using c) _).1
    have pD : ∏ᶠ v, D v = ∏ v ∈ W, D v := finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra c
      exact hv (one v (by simpa using c) _).2
    have m : (∏ᶠ v, A v) * ∏ v ∈ W, C v = (∏ᶠ v, B v) * ∏ v ∈ W, D v := by
      rw [← pC, ← pD, ← finprod_mul_distrib fA fC, ← finprod_mul_distrib fB fD]
      exact finprod_congr e
    show E (1 - s) * ∏ v ∈ W, C v = g s * (∏ᶠ v, B v) * (d * ∏ v ∈ W, D v)
    rw [h3]
    calc g s * (∏ᶠ v, A v) * d * ∏ v ∈ W, C v = g s * ((∏ᶠ v, A v) * ∏ v ∈ W, C v) * d := by ring
      _ = g s * ((∏ᶠ v, B v) * ∏ v ∈ W, D v) * d := by rw [m]
      _ = _ := by ring
end CyclicBaseChange.UnramifiedBlockEpsilon
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.UnramifiedBlockEpsilon
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (unramifiedTwistClass unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add nx)
open AutomorphicTensorProduct.TowerSupportLifts (SegmentPoleCount FF_singleton_tw_nu_eq_shift)
variable {x : Pt} {a b c : Cl x} {M M' N : Multiset (Cl x × ℕ)} {p q r : Cl x × ℕ}
def IsUnionIntersectionMove (p q u : Cl x × ℕ) (I : Multiset (Cl x × ℕ)) : Prop := Cu u.1 ∧ CuspidalMultisegment I ∧
  str p + str q = str u + I.bind str ∧
  (∀ t, min t (u.2 + 1) + (I.map fun s => min t (s.2 + 1)).sum ≤ min t (p.2 + 1) + min t (q.2 + 1)) ∧
  ∃ t, t ≤ max (p.2 + 1) (q.2 + 1) ∧ min t (u.2 + 1) + (I.map fun s => min t (s.2 + 1)).sum < min t (p.2 + 1) + min t (q.2 + 1)
theorem IsUnionIntersectionMove.symm {u I} : IsUnionIntersectionMove p q u I → IsUnionIntersectionMove q p u I := fun ⟨h1, h2, h3, h4, t, h5, h6⟩ =>
  ⟨h1, h2, by rw [add_comm, h3], fun t => by have := h4 t; omega, t, by omega, by omega⟩
def MvD (p q u : Cl x × ℕ) (I : Multiset (Cl x × ℕ)) : Prop := ∃ (r : Cl x × ℕ) (i j a b : ℕ), Cu r.1 ∧ p = cbS r i a ∧
  q = cbS r j b ∧ i < j ∧ i + a < j + b ∧ j ≤ i + a + 1 ∧ u = cbS r i (j + b - i) ∧
  I = if j ≤ i + a then {cbS r j (i + a - j)} else 0
theorem mv_aux (hr : Cu r.1) {i j a b : ℕ} (hp : p = cbS r i a) (hq : q = cbS r j b) (h1 : i < j) (h2 : i + a < j + b)
    (h3 : j ≤ i + a + 1) : ∃ u I, IsUnionIntersectionMove p q u I ∧ MvD p q u I := by
  subst hp hq
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1.le
  by_cases h4 : i + c ≤ i + a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ a by omega)
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ b by omega)
    refine ⟨cbS r i (c + d + 1 + f), {cbS r (i + c) d}, ⟨cuspidal_subsegment hr _ _, by simpa [CuspidalMultisegment] using cuspidal_subsegment hr _ _, ?_, fun t => ?_,
      max (c + d + 1) (d + 1 + f + 1), ?_, ?_⟩, r, i, i + c, c + d, d + 1 + f, hr, rfl, rfl, h1, h2, h3, ?_, ?_⟩
    · simp only [str_S, Multiset.singleton_bind]
      rw [show c + d + 1 + f + 1 = c + (d + 1) + (f + 1) by omega, show d + 1 + f + 1 = (d + 1) + (f + 1) by omega,
        show c + d + 1 = c + (d + 1) by omega, map_range_add_multiset, map_range_add_multiset, map_range_add_multiset]
      simp only [map_range_add_multiset, add_assoc]
      abel
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
    · congr 1; omega
    · rw [if_pos h4]; congr 2; omega
  · obtain rfl : c = a + 1 := by omega
    refine ⟨cbS r i (a + 1 + b), 0, ⟨cuspidal_subsegment hr _ _, by simp [CuspidalMultisegment], ?_, fun t => ?_, max (a + 1) (b + 1), ?_, ?_⟩,
      r, i, i + (a + 1), a, b, hr, rfl, rfl, h1, h2, h3, ?_, ?_⟩
    · simp only [str_S, Multiset.zero_bind, add_zero]
      rw [show a + 1 + b + 1 = (a + 1) + (b + 1) by omega, map_range_add_multiset _ (a + 1) (b + 1)]
      simp only [add_assoc]
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
    · congr 1; omega
    · rw [if_neg h4]
theorem exists_unionIntersectionMove_of_linked (h : LinkedSegments₂ p q) : ∃ u I, IsUnionIntersectionMove p q u I ∧ (MvD p q u I ∨ MvD q p u I) := by
  obtain ⟨h1, h2, r, c, h⟩ := h
  obtain ⟨i, li, ei⟩ := eq_subsegment_of_string_subset (p := p) c fun d m => (h d).2 (.inl m)
  obtain ⟨j, lj, ej⟩ := eq_subsegment_of_string_subset (p := q) c fun d m => (h d).2 (.inr m)
  have cov : ∀ k ≤ r.2, (i ≤ k ∧ k ≤ i + p.2) ∨ (j ≤ k ∧ k ≤ j + q.2) := fun k l => by
    have m : segmentLinePoint r k ∈ str r := mem_str.2 ⟨k, l, rfl⟩
    rcases (h _).1 m with m | m
    · rw [ei] at m
      obtain ⟨k', a1, a2, a3⟩ := mem_string_subsegment_iff.1 m
      obtain rfl := segmentLinePoint_injective c a3
      exact .inl ⟨a1, a2⟩
    · rw [ej] at m
      obtain ⟨k', a1, a2, a3⟩ := mem_string_subsegment_iff.1 m
      obtain rfl := segmentLinePoint_injective c a3
      exact .inr ⟨a1, a2⟩
  have sub : ∀ {i j a b : ℕ}, j ≤ i → i + a ≤ j + b → str (cbS r i a) ⊆ str (cbS r j b) := fun {i j a b} l l' d m => by
    obtain ⟨k, a1, a2, a3⟩ := mem_string_subsegment_iff.1 m
    exact mem_string_subsegment_iff.2 ⟨k, by omega, by omega, a3⟩
  have n1 : ¬ (j ≤ i ∧ i + p.2 ≤ j + q.2) := fun ⟨l, l'⟩ => h1 (by rw [ei, ej]; simpa [cbS] using sub l l')
  have n2 : ¬ (i ≤ j ∧ j + q.2 ≤ i + p.2) := fun ⟨l, l'⟩ => h2 (by rw [ei, ej]; simpa [cbS] using sub l l')
  by_cases l : i < j
  · obtain ⟨u, I, a1, a2⟩ := mv_aux c ei ej l (by omega) (by
      by_contra z
      have := cov (i + p.2 + 1) (by omega)
      omega)
    exact ⟨u, I, a1, .inl a2⟩
  · obtain ⟨u, I, a1, a2⟩ := mv_aux c ej ei (by omega) (by omega) (by
      by_contra z
      have := cov (j + q.2 + 1) (by omega)
      omega)
    exact ⟨u, I, a1.symm, .inr a2⟩
theorem mv_ind (P : Multiset (Cl x × ℕ) → Prop)
    (hs : ∀ p q u I R, MvD p q u I → P (p ::ₘ q ::ₘ R) → P (u ::ₘ (I + R))) (cM : CuspidalMultisegment M) (uM : IsUnlinked M)
    (N : Multiset (Cl x × ℕ)) (cN : CuspidalMultisegment N) (e : N.bind str = M.bind str) (hP : P N) : P M := by
  obtain ⟨D, hD⟩ : ∃ D, D = Multiset.card (M.bind str) := ⟨_, rfl⟩
  induction hm : ∑ t ∈ Finset.range (D + 1), truncatedLengthSum N t using Nat.strong_induction_on generalizing N with
  | _ m ih =>
  by_cases u : IsUnlinked N
  · rw [unlinked_eq_of_bind_string_eq cM uM cN u e] at hP; exact hP
  simp only [IsUnlinked, LinkedSegments₂, not_forall, not_not] at u
  obtain ⟨p, mp, q, mq, l⟩ := u
  have pq : p ≠ q := by rintro rfl; exact l.1 (Multiset.Subset.refl _)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem mp
  obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 mq).resolve_left pq.symm)
  obtain ⟨u, I, ⟨cu, cI, es, le, t0, ht, lt⟩, mv⟩ := exists_unionIntersectionMove_of_linked l
  have dN : ∀ t, truncatedLengthSum (p ::ₘ q ::ₘ R') t = min t (p.2 + 1) + min t (q.2 + 1) + truncatedLengthSum R' t := fun t => by simp [truncatedLengthSum, add_assoc]
  have dN' : ∀ t, truncatedLengthSum (u ::ₘ (I + R')) t = min t (u.2 + 1) + (I.map fun s => min t (s.2 + 1)).sum + truncatedLengthSum R' t := fun t => by
    simp [truncatedLengthSum, add_assoc]
  have cN' : CuspidalMultisegment (u ::ₘ (I + R')) := fun s m => by
    rcases Multiset.mem_cons.1 m with rfl | m
    · exact cu
    rcases Multiset.mem_add.1 m with m | m
    · exact cI s m
    · exact cN s (by simp [m])
  have e' : (u ::ₘ (I + R')).bind str = M.bind str := by
    rw [← e]; simp only [Multiset.cons_bind, Multiset.add_bind]; rw [← add_assoc, ← es, add_assoc]
  have hc : D = p.2 + 1 + (q.2 + 1 + Multiset.card (R'.bind str)) := by
    rw [hD, ← e]; simp [str, Multiset.card_bind]; omega
  have sl : ∑ t ∈ Finset.range (D + 1), truncatedLengthSum (u ::ₘ (I + R')) t < m := by
    rw [← hm]
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t0, Finset.mem_range.2 (by omega), ?_⟩
    · rw [dN, dN']; have := le t; omega
    · rw [dN, dN']; omega
  refine ih _ sl _ cN' e' ?_ rfl
  rcases mv with mv | mv
  · exact hs _ _ _ _ _ mv hP
  · exact hs _ _ _ _ _ mv (by rw [Multiset.cons_swap]; exact hP)
theorem nx_cbS_eq_add (hr : Cu r.1) (i l : ℕ) : nx (cbS r i l).1 = nx r.1 + ((i : ℝ) - r.2 / 2 + l / 2) := by
  simp only [cbS]; exact nx_twc_eq_add hr.pos _
theorem nx_mem_interval_of_mvD {u I} (h : MvD p q u I) {lo hi : ℝ} (a1 : lo ≤ nx p.1 ∧ nx p.1 ≤ hi) (a2 : lo ≤ nx q.1 ∧ nx q.1 ≤ hi) :
    ∀ t ∈ u ::ₘ I, lo ≤ nx t.1 ∧ nx t.1 ≤ hi := by
  obtain ⟨r, i, j, a, b, hr, rfl, rfl, h1, h2, h3, rfl, rfl⟩ := h
  rw [nx_cbS_eq_add hr] at a1 a2
  have h1' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h1
  have h2' : (i : ℝ) + a + 1 ≤ j + b := by exact_mod_cast h2
  intro t ht
  rcases Multiset.mem_cons.1 ht with rfl | ht
  · rw [nx_cbS_eq_add hr, Nat.cast_sub (by omega)]; push_cast; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · split_ifs at ht with c
    · obtain rfl := Multiset.mem_singleton.1 ht
      rw [nx_cbS_eq_add hr, Nat.cast_sub c]; push_cast; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · simp at ht
theorem FF_twc_right (c d : Cl x) (t : ℝ) (u : ℂ) : FF {c} {unramifiedTwistClass d t} u = FF {c} {d} (u + t) := by
  have := twistDualCount_map_twist (S := {c}) (T := {d}) (nu x t) u
  simp only [Multiset.map_singleton] at this
  rw [← tw_re, ← this, FF_singleton_tw_nu_eq_shift]
def SegmentPairPoleOrderTerm (p p' : Cl x × ℕ) (s : ℂ) : ℕ := ∑ i ∈ Finset.range (min p.2 p'.2 + 1), FF {p.1} {p'.1} (s + ((p.2 + p'.2 : ℂ) / 2 - i))
def gg (p r : Cl x × ℕ) (s : ℂ) (j : ℕ) : ℕ := FF {p.1} {r.1} (s + ((p.2 : ℂ) / 2 - r.2 / 2 + j))
theorem win (g : ℕ → ℕ) (l0 i l K : ℕ) (hK : i + l < K) :
    ∑ m ∈ Finset.range (min l0 l + 1), g (i + l - m) =
      ∑ t ∈ Finset.range K, if i ≤ t ∧ t ≤ i + l ∧ i + l ≤ t + l0 then g t else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun m => i + l - m) (fun t => i + l - t) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range, Finset.mem_filter] at *; omega
  · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at *; omega
  · intro m hm; simp only [Finset.mem_range, Finset.mem_filter] at *; omega
  · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at *; omega
  · intro m _; rfl
theorem segmentPairPoleOrderTerm_eq_sum (p r : Cl x × ℕ) (i l K : ℕ) (hK : i + l < K) (s : ℂ) : SegmentPairPoleOrderTerm p (cbS r i l) s =
    ∑ t ∈ Finset.range K, if i ≤ t ∧ t ≤ i + l ∧ i + l ≤ t + p.2 then gg p r s t else 0 := by
  rw [← win _ _ _ _ _ hK, SegmentPairPoleOrderTerm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ l := by
    have := Finset.mem_range.1 hm
    omega
  simp only [cbS, gg]
  rw [FF_twc_right]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast; ring
theorem Tt_mv {u I} (h : MvD p q u I) (p0 : Cl x × ℕ) (s : ℂ) :
    SegmentPairPoleOrderTerm p0 u s + (I.map fun t => SegmentPairPoleOrderTerm p0 t s).sum ≤ SegmentPairPoleOrderTerm p0 p s + SegmentPairPoleOrderTerm p0 q s := by
  obtain ⟨r, i, j, a, b, hr, rfl, rfl, h1, h2, h3, rfl, rfl⟩ := h
  set K := j + b + 1
  rw [segmentPairPoleOrderTerm_eq_sum p0 r i a K (by omega), segmentPairPoleOrderTerm_eq_sum p0 r j b K (by omega), segmentPairPoleOrderTerm_eq_sum p0 r i (j + b - i) K (by omega)]
  split_ifs with c
  · simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rw [segmentPairPoleOrderTerm_eq_sum p0 r j (i + a - j) K (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs <;> omega
  · simp only [Multiset.map_zero, Multiset.sum_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs <;> omega
theorem poleOrder_eq_sum_segmentPair (Nb N : Multiset (Cl x × ℕ)) (s : ℂ) : SegmentPoleCount Nb N s = (Nb.map fun p => (N.map fun t => SegmentPairPoleOrderTerm p t s).sum).sum := rfl
theorem poleOrder_move_le {u I} (h : MvD p q u I) (Nb R : Multiset (Cl x × ℕ)) (s : ℂ) :
    SegmentPoleCount Nb (u ::ₘ (I + R)) s ≤ SegmentPoleCount Nb (p ::ₘ q ::ₘ R) s := by
  rw [poleOrder_eq_sum_segmentPair, poleOrder_eq_sum_segmentPair]
  refine Multiset.sum_map_le_sum_map _ _ fun p0 _ => ?_
  have := Tt_mv h p0 s
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add]
  omega
theorem unlinked_bounds_and_poleOrder_le (cM : CuspidalMultisegment M) (uM : IsUnlinked M) (cN : CuspidalMultisegment N) (e : N.bind str = M.bind str) :
    (∀ lo hi : ℝ, (∀ p ∈ N, lo ≤ nx p.1 ∧ nx p.1 ≤ hi) → ∀ p ∈ M, lo ≤ nx p.1 ∧ nx p.1 ≤ hi) ∧
    ∀ Nb s, SegmentPoleCount Nb M s ≤ SegmentPoleCount Nb N s := by
  refine ⟨fun lo hi h => mv_ind (fun N => ∀ p ∈ N, lo ≤ nx p.1 ∧ nx p.1 ≤ hi) (fun p q u I R mv hP t ht => ?_) cM uM N cN e h,
    fun Nb s => mv_ind (fun N' => SegmentPoleCount Nb N' s ≤ SegmentPoleCount Nb N s) (fun p q u I R mv hP => (poleOrder_move_le mv Nb R s).trans hP) cM uM N cN e le_rfl⟩
  have n := nx_mem_interval_of_mvD mv (hP p (by simp)) (hP q (by simp))
  rcases Multiset.mem_cons.1 ht with rfl | ht
  · exact n _ (by simp)
  rcases Multiset.mem_add.1 ht with m | m
  · exact n _ (Multiset.mem_cons_of_mem m)
  · exact hP _ (by simp [m])
end CyclicBaseChange.UnramifiedBlockEpsilon
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.UnramifiedBlockEpsilon
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct Dat)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct.TowerSupportLifts (SegmentPoleCount localFactorPoleOrder₂ oL_eq_PO_of_segments)
variable {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ}
theorem blk (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) (i) :
    ∃ p : Cl x × ℕ, Cu p.1 ∧ qs p = cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) ∧ nx p.1 = (z i).re := by
  have : Nonempty (f.β.B i) := AutomorphicRepresentationsGL.Lc.ne_B f.β i
  obtain ⟨⟨c, k, s⟩, e0⟩ := LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ (UnitaryLift.LPolynomialDegreeBound.squareIntegrableRep_mem_discrete (f.δ i))
  have cu := s.cu
  have q0 : qs (c, k) = cl (AutomorphicComparison.squareIntegrableRep (f.δ i)) := segmentClass_eq_of_isSegment s
  have hp : 0 < dm (qs (c, k)) := dm_qs_pos (p := (c, k)) cu
  have st := (isUnlinkedSegmentProduct_qs_singleton (p := (c, k)) cu).tw hp (nu_cont (z i))
  have cu' : Cu (tw (nu x (z i)) c) := st.cu (tw (nu x (z i)) c, k) (by simp)
  refine ⟨(tw (nu x (z i)) c, k), cu', ?_, ?_⟩
  · rw [segmentClass_twist (p := (c, k)) (nu_cont _) cu, q0, BaseChangeAndInduction.tw_nu]
  · show nx (tw (nu x (z i)) c) = _
    rw [BaseChangeAndInduction.Cv.exponent_twist_nu cu, ← s.nx, e0, zero_add]
theorem segment_poleOrder_add (Nb A B : Multiset (Cl x × ℕ)) (s : ℂ) : SegmentPoleCount Nb (A + B) s = SegmentPoleCount Nb A s + SegmentPoleCount Nb B s := by
  simp [poleOrder_eq_sum_segmentPair, Multiset.sum_map_add]
theorem segment_poleOrder_map {ι : Type} (Nb : Multiset (Cl x × ℕ)) (m : Multiset ι) (p : ι → Cl x × ℕ) (s : ℂ) :
    SegmentPoleCount Nb (m.map p) s = (m.map fun i => SegmentPoleCount Nb {p i} s).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [poleOrder_eq_sum_segmentPair]
  | cons a m ih => rw [Multiset.map_cons, ← Multiset.singleton_add, segment_poleOrder_add, ih]; simp
theorem q_surj {r : ℂ} (hr : r ≠ 0) : ∃ s : ℂ, (SymplecticTransfer.qv x.v : ℂ) ^ (-s) = r := by
  have hq : (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne'
  have hl : Complex.log (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ x.v).le]; exact_mod_cast (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ x.v)).ne'
  refine ⟨-(Complex.log r / Complex.log (SymplecticTransfer.qv x.v : ℂ)), ?_⟩
  rw [Complex.cpow_def_of_ne_zero hq, neg_neg, mul_div_cancel₀ _ hl, Complex.exp_log hr]
theorem lp_dvd (G : GoodPsi x ψ) {a b : Cl x} (ha : 0 < dm a ∧ IsGenericClass ψ a) (hb : 0 < dm b ∧ IsGenericClass ψ b)
    {M Nb : Multiset (Cl x × ℕ)} (sa : IsUnlinkedSegmentProduct a M) (sb : IsUnlinkedSegmentProduct b Nb) {r : ℕ} (p : Fin r → Cl x × ℕ)
    (cu : ∀ i, Cu (p i).1) (e : (Finset.univ.val.map p).bind str = M.bind str) :
    ∃ R, ∏ i, InverseLocalLPolynomial ψ b (qs (p i)) = InverseLocalLPolynomial ψ b a * R := by
  have one := lp_one G hb.1 ha.1 hb.2 ha.2
  have onei : ∀ i, (InverseLocalLPolynomial ψ b (qs (p i))).eval 0 = 1 := fun i => lp_one G hb.1 (dm_qs_pos (cu i)) hb.2 (gp_qs_of_goodPsi G (cu i))
  have n0 : InverseLocalLPolynomial ψ b a ≠ 0 := by intro h; simp [h] at one
  have ni : ∀ i, InverseLocalLPolynomial ψ b (qs (p i)) ≠ 0 := fun i h => by have := onei i; simp [h] at this
  have nq : ∏ i, InverseLocalLPolynomial ψ b (qs (p i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ni i
  have cN : CuspidalMultisegment (Finset.univ.val.map p) := fun q hq => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq; exact cu i
  have comb := (unlinked_bounds_and_poleOrder_le sa.cu sa.unl cN e).2 Nb
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots n0 (Multiset.le_iff_count.2 fun t => ?_)
  rw [Polynomial.count_roots, Polynomial.count_roots]
  by_cases ht : t = 0
  · subst ht
    rw [Polynomial.rootMultiplicity_eq_zero (p := InverseLocalLPolynomial ψ b a) (by simp [IsRoot, one])]
    exact Nat.zero_le _
  obtain ⟨s, rfl⟩ := q_surj (x := x) ht
  have c1 : (InverseLocalLPolynomial ψ b a).rootMultiplicity ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = SegmentPoleCount Nb M s := oL_eq_PO_of_segments G hb.1 ha.1 hb.2 ha.2 sb sa s
  have c2 : ∀ i, (InverseLocalLPolynomial ψ b (qs (p i))).rootMultiplicity ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = SegmentPoleCount Nb {p i} s := fun i =>
    oL_eq_PO_of_segments G hb.1 (dm_qs_pos (cu i)) hb.2 (gp_qs_of_goodPsi G (cu i)) sb (isUnlinkedSegmentProduct_qs_singleton (cu i)) s
  rw [c1, ← Polynomial.count_roots, Polynomial.roots_prod _ _ nq, Multiset.count_bind]
  simp only [Polynomial.count_roots, c2]
  have := comb s
  rw [segment_poleOrder_map] at this
  exact this
theorem whittakerModel_irreducible {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {𝔣 : SymplecticTransfer.Fam n v} {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle}
    {Λ : 𝔣.Lam} (hΛ : 𝔣.Jac ψ Λ) {z : 𝔣.Z} (irr : AutomorphicRepresentationsGL.IrrFn (𝔣.InducedFamilySpace z)) (Q : Submodule ℂ (Matrix.GeneralLinearGroup (Fin n) (AdelicSymplecticBasics.Fv F v) → ℂ))
    (hQ : Q ≤ 𝔣.FamilyWhittakerModel ψ z) (hR : SymplecticTransfer.IsRightInvariantSpace Q) : Q = ⊥ ∨ Q = 𝔣.FamilyWhittakerModel ψ z := by
  by_cases h0 : Q = ⊥
  · exact .inl h0
  refine .inr (hQ.antisymm ?_)
  let R : Submodule ℂ (𝔣.InducedFamilySpace z) := Q.comap (UnitaryLift.HermitianLaurentSections.ToWhittakerModel Λ z)
  let I : Submodule ℂ _ := R.map (𝔣.InducedFamilySpace z).subtype
  have hI : I ≤ 𝔣.InducedFamilySpace z := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hinv : SymplecticTransfer.IsRightInvariantSpace I := by
    rintro g _ ⟨y, hy, rfl⟩
    refine ⟨(𝔣.isRightInvariantSpace_inducedFamilySpace z).rep g y, ?_, rfl⟩
    show UnitaryLift.HermitianLaurentSections.ToWhittakerModel Λ z ((𝔣.isRightInvariantSpace_inducedFamilySpace z).rep g y) ∈ Q
    rw [UnitaryLift.HermitianLaurentSections.toWhittakerModel_rightTranslate]; exact hR g _ hy
  rcases irr.2 I hI hinv with e | e
  · exfalso; apply h0
    refine eq_bot_iff.2 fun W hW => ?_
    obtain ⟨y, rfl⟩ := UnitaryLift.HermitianLaurentSections.exists_toWhittakerModel_eq hΛ z (hQ hW)
    have : y.1 ∈ I := ⟨y, hW, rfl⟩
    rw [e] at this
    have y0 : y = 0 := Subtype.ext (by simpa using this)
    simp [y0]
  · intro W hW
    obtain ⟨y, rfl⟩ := UnitaryLift.HermitianLaurentSections.exists_toWhittakerModel_eq hΛ z hW
    obtain ⟨y', hy', e'⟩ := e.ge y.2
    rwa [show y' = y from Subtype.ext e'] at hy'
theorem irreducible_prod_of_unlinked_segments (G : GoodPsi x ψ) (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) (p : Fin f.β.r → Cl x × ℕ) (cu : ∀ i, Cu (p i).1)
    (e : ∀ i, qs (p i) = cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i))) (u : ∀ i j, ¬ LinkedSegments₂ (p i) (p j)) : AutomorphicRepresentationsGL.IrrFn (f.InducedFamilySpace z) := by
  have d : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) (List.ofFn fun i => qs (p i)) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicComparison.sq_good _) _, congrArg _ (funext fun i => (e i).symm)⟩
  have g : AutomorphicTensorProduct.AllClassesGenericPosDim ψ (List.ofFn fun i => qs (p i) : Multiset (Cl x)) := fun b hb => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hb); exact ⟨dm_qs_pos (cu i), gp_qs_of_goodPsi G (cu i)⟩
  obtain ⟨F, hF⟩ := AutomorphicTensorProduct.exists_fun_isUnlinkedSegmentProduct G g
  have hF' : ∀ i, F (qs (p i)) = {p i} := fun i =>
    ((isUnlinkedSegmentProduct_qs_singleton (cu i)).uniq (hF _ (Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨i, rfl⟩))))
  have u' : AutomorphicTensorProduct.IsUnlinked ((List.ofFn fun i => qs (p i) : Multiset (Cl x)).bind F) := fun a ha b hb => by
    obtain ⟨_, m, ha⟩ := Multiset.mem_bind.1 ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 m)
    obtain ⟨_, m', hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 m')
    rw [hF' i, Multiset.mem_singleton] at ha
    rw [hF' j, Multiset.mem_singleton] at hb
    subst ha hb
    exact u i j
  have := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.2 (AutomorphicTensorProduct.irreducible_list_of_irreducible_multiset G g ((AutomorphicTensorProduct.irrM_iff_unlinked_bind G g hF).2 u') n f.β _ d)
  rw [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq, ← AutomorphicComparison.pi_eq] at this
  exact this
end CyclicBaseChange.UnramifiedBlockEpsilon
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.UnramifiedBlockEpsilon
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct Dat)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.G (IsClassRankinSelbergData)
variable {x : Pt} {ψ : AddChar x.K Circle} {n N : ℕ}
def LRx (ψ : AddChar x.K Circle) (ρ : Rp (GLv (Fin N) x.v)) (f f' : SymplecticTransfer.Fam n x.v)
    (z : Fin f.β.r → ℂ) (z' : Fin f'.β.r → ℂ) (R Rd : ℂ[X]) : Prop :=
  ∀ (P Pd : Fin f.β.r → ℂ[X]) (ε : Fin f.β.r → ℂ → ℂ) (P' Pd' : Fin f'.β.r → ℂ[X]) (ε' : Fin f'.β.r → ℂ → ℂ),
    (∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) ψ (P i) (Pd i) (ε i)) →
    (∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f'.δ i))) ψ (P' i) (Pd' i) (ε' i)) → ∀ s : ℂ,
    (∏ i, evq x.v (P i) (s + z i)) = (∏ i, evq x.v (P' i) (s + z' i)) * evq x.v R s ∧
    (∏ i, evq x.v (Pd i) (s - z i)) = (∏ i, evq x.v (Pd' i) (s - z' i)) * evq x.v Rd s ∧
    (∏ i, ε i (s + z i)) * evq x.v R s = (∏ i, ε' i (s + z' i)) * evq x.v Rd (1 - s)
theorem evq_finset_prod {ι : Type} (t : Finset ι) (Q : ι → ℂ[X]) (s : ℂ) : evq x.v (∏ i ∈ t, Q i) s = ∏ i ∈ t, evq x.v (Q i) s := by
  simp [evq, eval_prod]
theorem eval_qpow_mul (P Q : ℂ[X]) (s : ℂ) : evq x.v (P * Q) s = evq x.v P s * evq x.v Q s := by simp [evq]
theorem ob (hN : 0 < N) {τ : Rp (GLv (Fin N) x.v)} (gτ : τ.Good) (wτ : Generic τ ψ) : 0 < dm (cl τ) ∧ IsGenericClass ψ (cl τ) :=
  ⟨by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gτ]; simpa using hN, (BaseChangeAndInduction.generic_class_iff_generic gτ).2 wτ⟩
theorem dm_pos_and_GP_squareIntegrableRep (G : GoodPsi x ψ) (f : SymplecticTransfer.Fam n x.v) (i) :
    (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))).Good ∧ 0 < dm (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) ∧ IsGenericClass ψ (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) := by
  have g : (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))).Good := AutomorphicRepresentationsGL.Lc.good_reidx _ (AutomorphicComparison.sq_good _)
  refine ⟨g, ?_, (BaseChangeAndInduction.generic_class_iff_generic g).2 (UnitaryLift.LPolynomialDegreeBound.gen_sq G _)⟩
  rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, Fintype.card_fin]; exact LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i
theorem gd0 (G : GoodPsi x ψ) (hN : 0 < N) {τ : Rp (GLv (Fin N) x.v)} (gτ : τ.Good) (wτ : Generic τ ψ) (f : SymplecticTransfer.Fam n x.v) (i)
    {P Pd ε} (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) ψ P Pd ε) : IsClassRankinSelbergData ψ (cl τ) (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) P Pd ε :=
  have o := ob hN gτ wτ
  have s := dm_pos_and_GP_squareIntegrableRep G f i
  ⟨N, _, τ, _, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class o.1 o.2, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class s.2.1 s.2.2, rfl, rfl, h⟩
theorem blk_eq (f : SymplecticTransfer.Fam n x.v) (i) (z : ℂ) : tw (nu x z) (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) = cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw z) := by
  rw [AutomorphicRepresentationsGL.reindexToFin, LocalHarmonicAnalysis.ClassTwistDual.cl_rx', BaseChangeAndInduction.tw_nu]
theorem gammaData_squareIntegrable_twist (G : GoodPsi x ψ) (hN : 0 < N) {τ : Rp (GLv (Fin N) x.v)} (gτ : τ.Good) (wτ : Generic τ ψ) (f : SymplecticTransfer.Fam n x.v) (i)
    (z : ℂ) {P Pd ε} (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) ψ P Pd ε) :
    IsClassRankinSelbergData ψ (cl τ) (cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw z)) (Ld.sh x.v z P) (Ld.sh x.v (-z) Pd) fun s => ε (s + z) := by
  have := (gd0 G hN gτ wτ f i h).tw (χ := 1) (χ' := nu x z) (z := z) (MonoidHom.ext fun u => by simp) continuous_const (nu_cont _)
  rwa [BaseChangeAndInduction.tw_one, blk_eq] at this
theorem lr_keep (G : GoodPsi x ψ) (hN : 0 < N) {τ : Rp (GLv (Fin N) x.v)} (gτ : τ.Good) (wτ : Generic τ ψ) (f : SymplecticTransfer.Fam n x.v)
    (z : Fin f.β.r → ℂ) : LRx ψ τ f f z z 1 1 := by
  intro P Pd ε P' Pd' ε' hL hL' s
  have u := fun i => BaseChangeAndInduction.G.uniq_aux G (gd0 G hN gτ wτ f i (hL i)) (.inl (gd0 G hN gτ wτ f i (hL' i)))
  obtain rfl : P = P' := funext fun i => (u i).1
  obtain rfl : Pd = Pd' := funext fun i => (u i).2.1
  obtain rfl : ε = ε' := funext fun i => (u i).2.2
  simp [evq]
theorem lr_loc (G : GoodPsi x ψ) (hN : 0 < N) {τ : Rp (GLv (Fin N) x.v)} (gτ : τ.Good) (wτ : Generic τ ψ) (f : SymplecticTransfer.Fam n x.v)
    (z : Fin f.β.r → ℂ) {a : Cl x} (ha : 0 < dm a ∧ IsGenericClass ψ a)
    (sq : ClassSubquotientOfProduct a (List.ofFn fun i => cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)))) (q : BaseChangeAndInduction.Cv.Pkg ψ {a} n) {R Rd : ℂ[X]}
    (hR : ∏ i, InverseLocalLPolynomial ψ (cl τ) (cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i))) = InverseLocalLPolynomial ψ (cl τ) a * R)
    (hRd : ∏ i, InverseLocalLPolynomial ψ (mirrorClass (cl τ)) (mirrorClass (cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)))) = InverseLocalLPolynomial ψ (mirrorClass (cl τ)) (mirrorClass a) * Rd) :
    LRx ψ τ f q.f z (fun i => ((BaseChangeAndInduction.Cv.cen (q.c i) : ℝ) : ℂ)) R Rd := by
  intro P Pd ε P' Pd' ε' hL hL' s
  have o := ob hN gτ wτ
  have gS := fun i => gammaData_squareIntegrable_twist G hN gτ wτ f i (z i) (hL i)
  obtain ⟨Pa, Pda, εa, da⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G o.1 ha.1 o.2 ha.2
  have la : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ a.out.2 ψ Pa Pda εa := by
    obtain ⟨ga, -⟩ := BaseChangeAndInduction.out_good ha.1
    have da' := da
    rw [← LocalHarmonicAnalysis.LinkedSegments.cl_out a] at da'
    exact da'.any gτ ga
  have hD : ∀ c ∈ ({a} : Multiset (Cl x)), 0 < dm c ∧ IsGenericClass ψ c := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact ha
  have m := fun s => q.mult G hN gτ wτ hD hL' (P' := fun _ => Pa) (Pd' := fun _ => Pda) (ε' := fun _ => εa)
    (fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact la) s
  simp only [Multiset.map_singleton, Multiset.prod_singleton] at m
  have eA : InverseLocalLPolynomial ψ (cl τ) a = Pa := AutomorphicTensorProduct.lp_eq G da
  have eD : InverseLocalLPolynomial ψ (mirrorClass (cl τ)) (mirrorClass a) = Pda := AutomorphicTensorProduct.lp_dual G da
  have hR' : ∏ i, Ld.sh x.v (z i) (P i) = Pa * R := by
    rw [← eA, ← hR]; exact Finset.prod_congr rfl fun i _ => (AutomorphicTensorProduct.lp_eq G (gS i)).symm
  have hRd' : ∏ i, Ld.sh x.v (-z i) (Pd i) = Pda * Rd := by
    rw [← eD, ← hRd]; exact Finset.prod_congr rfl fun i _ => (AutomorphicTensorProduct.lp_dual G (gS i)).symm
  have q1 : ∀ t, ∏ i, evq x.v (Ld.sh x.v (z i) (P i)) t = evq x.v Pa t * evq x.v R t := fun t => by
    rw [← evq_finset_prod, hR', eval_qpow_mul]
  have q2 : ∀ t, ∏ i, evq x.v (Ld.sh x.v (-z i) (Pd i)) t = evq x.v Pda t * evq x.v Rd t := fun t => by
    rw [← evq_finset_prod, hRd', eval_qpow_mul]
  have p1 : ∀ t, ∏ i, evq x.v (P i) (t + z i) = evq x.v Pa t * evq x.v R t := fun t => by
    rw [← q1]; exact Finset.prod_congr rfl fun i _ => (Ld.evalQPowNeg_shift _ _ _).symm
  have p2 : ∀ t, ∏ i, evq x.v (Pd i) (t - z i) = evq x.v Pda t * evq x.v Rd t := fun t => by
    rw [← q2]; exact Finset.prod_congr rfl fun i _ => by rw [Ld.evalQPowNeg_shift, sub_eq_add_neg]
  have r0 : Rd.eval 0 = 1 := by
    have := congrArg (eval 0) hRd'
    rw [eval_prod, eval_mul, da.one.2, one_mul, Finset.prod_congr rfl fun i _ => (gS i).one.2] at this
    simpa using this.symm
  have h3 : IsMeromorphicNowhereLocallyZero fun s => evq x.v Rd (1 - s) := (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow r0).refl 1
  have h1 : IsMeromorphicNowhereLocallyZero (evq x.v Pa) := BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow da.one.1
  have h2 : IsMeromorphicNowhereLocallyZero fun s => evq x.v Pda (1 - s) := (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow da.one.2).refl 1
  have eq : MeromorphicEq (gam (cl τ) a ψ) (fun s => ∏ i, gam (cl τ) (cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i))) ψ s) := by
    rw [BaseChangeAndInduction.gam_comm G o.1 ha.1 o.2 ha.2]
    refine (BaseChangeAndInduction.gam_sq G sq ha.1 o.1 ha.2 o.2).trans (MeromorphicEq.of_eq fun s => ?_)
    simp only [multisetGammaFactor, Multiset.map_singleton, Multiset.prod_singleton]
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [BaseChangeAndInduction.gam_comm G (gS i).pos.2.1 o.1 (gS i).pos.2.2 o.2]
  have rhs : ∀ s, ∏ i, gam (cl τ) (cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i))) ψ s =
      (∏ i, ε i (s + z i)) * (evq x.v Pa s * evq x.v R s) / (evq x.v Pda (1 - s) * evq x.v Rd (1 - s)) := fun s => by
    rw [Finset.prod_congr rfl fun i _ => congrFun ((gS i).gam G) s, Finset.prod_div_distrib, Finset.prod_mul_distrib, q1, q2]
  have e2 : MeromorphicEq (fun s => εa s * evq x.v Rd (1 - s)) (fun s => (∏ i, ε i (s + z i)) * evq x.v R s) := by
    refine (((h1.ne.and h2.ne).and h3.ne).and eq).mono fun s ⟨⟨⟨a1, a2⟩, a3⟩, e⟩ => ?_
    replace e : gam (cl τ) a ψ s = ∏ i, gam (cl τ) (cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i))) ψ s := e
    rw [rhs, congrFun (da.gam G) s, div_eq_div_iff a2 (mul_ne_zero a2 a3)] at e
    show εa s * evq x.v Rd (1 - s) = (∏ i, ε i (s + z i)) * evq x.v R s
    refine mul_left_cancel₀ (mul_ne_zero a1 a2) ?_
    linear_combination e
  have key := e2.eq_of_cont ((BaseChangeAndInduction.G.mono_diff (da.mono G)).continuous.mul
      ((BaseChangeAndInduction.G.differentiable_evalQPow Rd).continuous.comp (continuous_const.sub continuous_id)))
    ((continuous_finsetProd _ fun i _ => (BaseChangeAndInduction.G.mono_diff ((gS i).mono G)).continuous).mul (BaseChangeAndInduction.G.differentiable_evalQPow R).continuous)
  refine ⟨?_, ?_, ?_⟩
  · rw [p1, ← (m s).1]
  · rw [p2, ← (m s).2.1]
  · rw [← (m s).2.2]; exact (congrFun key s).symm
end CyclicBaseChange.UnramifiedBlockEpsilon
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.UnramifiedBlockEpsilon
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct Dat)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.Cv (cen cv2)
variable {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ}
theorem card_str (p : Cl x × ℕ) : Multiset.card (str p) = p.2 + 1 := by simp [str]
theorem bind_zero {M : Multiset (Cl x × ℕ)} (c : CuspidalMultisegment M) (h : ∀ t ∈ M, t.2 = 0) : M.bind str = M.map Prod.fst := by
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun t ht => ?_
  obtain ⟨d, k⟩ := t
  obtain rfl : k = 0 := h _ ht
  exact BaseChangeAndInduction.Cv.str_zero (c _ ht)
theorem re_zero {M : Multiset (Cl x × ℕ)} (h : ∀ t ∈ M, t.2 = 0) : (M.map Prod.fst).map (fun c => (c, 0)) = M := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id M]
  exact Multiset.map_congr rfl fun t ht => Prod.ext rfl (h t ht).symm
theorem eq_of_zero {M N : Multiset (Cl x × ℕ)} (cM : CuspidalMultisegment M) (uM : IsUnlinked M) (cN : CuspidalMultisegment N) (e : N.bind str = M.bind str)
    (hz : ∀ t ∈ M, t.2 = 0) : N = M := by
  have cd := congrArg Multiset.card e
  have c3 := (truncatedLengthSum_unlinked_minimal cM uM N cN e).1 1
  have d1 : ∀ S : Multiset (Cl x × ℕ), truncatedLengthSum S 1 = Multiset.card S := fun S => by
    have : (S.map fun p => min 1 (p.2 + 1)) = S.map fun _ => 1 := Multiset.map_congr rfl fun p _ => by omega
    rw [truncatedLengthSum, this]; simp
  have c1 : ∀ S : Multiset (Cl x × ℕ), Multiset.card (S.bind str) = (S.map fun p => p.2).sum + Multiset.card S := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih => simp only [Multiset.cons_bind, Multiset.card_add, ih, card_str, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
  rw [c1, c1] at cd
  rw [d1, d1] at c3
  have s0 : (M.map fun p => p.2).sum = 0 := Multiset.sum_eq_zero fun a ha => by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 ha; exact hz t ht
  have s1 : (N.map fun p => p.2).sum = 0 := by omega
  have hzN : ∀ t ∈ N, t.2 = 0 := fun t ht =>
    Multiset.sum_eq_zero_iff.1 s1 _ (Multiset.mem_map_of_mem _ ht)
  rw [← re_zero hzN, ← re_zero hz, ← bind_zero cN hzN, ← bind_zero cM hz, e]
theorem key_bind_map_comm (S : Multiset (Cl x × ℕ)) : (S.map fun t => (mirrorClass t.1, t.2)).bind str = (S.bind str).map mirrorClass := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp only [Multiset.map_cons, Multiset.cons_bind, Multiset.map_add, ih, str_thc_eq_map_thc]
theorem loc_new (G : GoodPsi x ψ) (hn : 0 < n) (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) :
    ∃ (f' : SymplecticTransfer.Fam n x.v) (z' : Fin f'.β.r → ℂ), (Antitone fun i => (z' i).re) ∧
      (∀ i, ∃ j j', (z j).re ≤ (z' i).re ∧ (z' i).re ≤ (z j').re) ∧ AutomorphicRepresentationsGL.IrrFn (f'.InducedFamilySpace z') ∧ (f'.Unr → AutomorphicRepresentationsGL.IrrFn (f.InducedFamilySpace z)) ∧
      ∀ (N : ℕ) (τ : Rp (GLv (Fin N) x.v)), 0 < N → τ.Good → Generic τ ψ → ∃ R Rd, LRx ψ τ f f' z z' R Rd := by
  choose p cu hq hx using fun i => blk f z i
  have hA : (fun i => cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i))) = fun i => qs (p i) := funext fun i => (hq i).symm
  have dat : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) (List.ofFn fun i => cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i))) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicComparison.sq_good _) _, rfl⟩
  have gpL : ∀ c ∈ List.ofFn fun i => cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)), IsGenericClass ψ c := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc; rw [← hq i]; exact gp_qs_of_goodPsi G (cu i)
  obtain ⟨a, ga, sq⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient G dat.pos gpL
  have da : dm a = n := sq.dim.1.trans dat.sum
  have pa : 0 < dm a := da ▸ hn
  have ha : 0 < dm a ∧ IsGenericClass ψ a := ⟨pa, ga⟩
  obtain ⟨M, sa⟩ := exists_isUnlinkedSegmentProduct G pa ga
  have sq' : ClassSubquotientOfProduct a ((List.ofFn p).map qs) := by
    rw [List.map_ofFn]; rw [hA] at sq; exact sq
  have cN : CuspidalMultisegment (Finset.univ.val.map p) := fun t ht => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht; exact cu i
  have e0 : (Finset.univ.val.map p).bind str = M.bind str := by
    rw [← sa.supp, Fin.univ_val_map]
    exact (sq_supp (by rw [← Fin.univ_val_map]; exact cN) sq').symm
  have comb := unlinked_bounds_and_poleOrder_le sa.cu sa.unl cN e0
  have hD : ∀ c ∈ ({a} : Multiset (Cl x)), 0 < dm c ∧ IsGenericClass ψ c := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact ha
  obtain ⟨q⟩ := BaseChangeAndInduction.Cv.pkg_ne G hD (n := n) (by simpa using da)
  have eM : q.Ms a = M := sa.uniq (q.isUnlinkedSegmentProduct₂ a (Multiset.mem_singleton_self a))
  have memi : ∀ i, ∃ t ∈ M, q.c i = cv2 t := fun i => by
    obtain ⟨b, hb, t, ht, e⟩ := q.mem i
    obtain rfl := Multiset.mem_singleton.1 hb
    exact ⟨t, eM ▸ ht, e⟩
  have cen_t : ∀ t ∈ M, cen (cv2 t) = nx t.1 := fun t ht => by
    rw [BaseChangeAndInduction.Cv.centre_convert (sa.cu t ht), BaseChangeAndInduction.Cv.exponent_eq_normalizedExponent (sa.cu t ht).pos]
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have hqc : ∀ i, ∀ t ∈ M, q.c i = cv2 t → qs t = cl ((AutomorphicComparison.squareIntegrableRep (q.f.δ i)).tw (cen (q.c i) : ℝ)) := fun i t ht et => by
    have := congrArg (fun l => l[i.val]?) q.dat.2
    have e : cl ((AutomorphicComparison.squareIntegrableRep (q.f.δ i)).tw (cen (q.c i) : ℝ)) = LocalHarmonicAnalysis.ClassTwistDual.Q ψ (q.c i) := by simpa [List.getElem?_ofFn] using this
    rw [e, et, BaseChangeAndInduction.Cv.segmentClass_convert H (sa.cu _ ht)]
  choose t tm te using memi
  have ne : (Finset.univ : Finset (Fin f.β.r)).Nonempty := ⟨f.β.blk ⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j0, -, m0⟩ := Finset.exists_min_image _ (fun j => (z j).re) ne
  obtain ⟨j1, -, m1⟩ := Finset.exists_max_image _ (fun j => (z j).re) ne
  have bd := comb.1 (z j0).re (z j1).re fun u hu => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hu
    rw [hx i]; exact ⟨m0 i (Finset.mem_univ _), m1 i (Finset.mem_univ _)⟩
  refine ⟨q.f, fun i => ((cen (q.c i) : ℝ) : ℂ), q.anti, fun i => ⟨j0, j1, ?_⟩, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_re, te i, cen_t _ (tm i)]; exact bd _ (tm i)
  · exact irreducible_prod_of_unlinked_segments G q.f _ t (fun i => sa.cu _ (tm i)) (fun i => hqc i _ (tm i) (te i)) fun i j => sa.unl _ (tm i) _ (tm j)
  · intro hU
    have hz : ∀ u ∈ M, u.2 = 0 := fun u hu => by
      have m : cv2 u ∈ (List.ofFn q.c : Multiset (LocalHarmonicAnalysis.ClassTwistDual.Sg x)) := by
        rw [q.hc]; refine Multiset.mem_map_of_mem _ ?_
        simpa [eM] using hu
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 m)
      have e := hqc i u hu hi
      have g : ((AutomorphicComparison.squareIntegrableRep (q.f.δ i)).tw (cen (q.c i) : ℝ)).Good := AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicComparison.sq_good _) _
      have cu' := sa.cu u hu
      have d1 : dm (qs u) = 1 := by
        rw [e, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]
        have : Subsingleton (q.f.β.B i) := ⟨fun a b => Subtype.ext (hU.1 (a.2.trans b.2.symm))⟩
        have p1 := LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B (β := q.f.β) i
        have p2 := Fintype.card_le_one_iff_subsingleton.2 this
        omega
      have r1 := BaseChangeAndInduction.rk_supp (dm_qs_pos cu')
      rw [d1, supp_qs_eq_str cu'] at r1
      have l := Multiset.card_nsmul_le_sum (s := (str u).map dm) (a := 1) fun y hy => by
        obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hy
        obtain ⟨j, -, rfl⟩ := mem_str.1 hc
        exact (LocalHarmonicAnalysis.GeometricLemma.cuspidal_unramifiedTwistClass cu').pos
      rw [Multiset.card_map, card_str, smul_eq_mul, mul_one] at l
      have r2 : ((str u).map dm).sum = 1 := r1
      omega
    have eN := eq_of_zero sa.cu sa.unl cN e0 hz
    refine irreducible_prod_of_unlinked_segments G f z p cu hq fun i j => sa.unl _ ?_ _ ?_
    · rw [← eN]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    · rw [← eN]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  · intro N τ hN gτ wτ
    have o := ob hN gτ wτ
    obtain ⟨Nb, sb⟩ := exists_isUnlinkedSegmentProduct G o.1 o.2
    obtain ⟨R, hR⟩ := lp_dvd G ha o sa sb p cu e0
    have e1 : (Finset.univ.val.map fun i => (mirrorClass (p i).1, (p i).2)).bind str = (M.map fun t => (mirrorClass t.1, t.2)).bind str := by
      have : (Finset.univ.val.map fun i => (mirrorClass (p i).1, (p i).2)) = (Finset.univ.val.map p).map fun t => (mirrorClass t.1, t.2) := by
        rw [Multiset.map_map]; rfl
      rw [this, key_bind_map_comm, key_bind_map_comm, e0]
    obtain ⟨Rd, hRd⟩ := lp_dvd G (BaseChangeAndInduction.Cv.posGeneric_contragredient G ha) (BaseChangeAndInduction.Cv.posGeneric_contragredient G o) (sa.isUnlinkedSegmentProduct_dual_class pa) (sb.isUnlinkedSegmentProduct_dual_class o.1)
      (fun i => (mirrorClass (p i).1, (p i).2)) (fun i => (cu i).dualClass_supercuspidal) e1
    refine ⟨R, Rd, lr_loc G hN gτ wτ f z ha sq q ?_ ?_⟩
    · rw [← hR]; exact Finset.prod_congr rfl fun i _ => by rw [hq i]
    · rw [← hRd]; exact Finset.prod_congr rfl fun i _ => by rw [qs_thc_eq_thc_qs (p := p i) (cu i), hq i]
end CyclicBaseChange.UnramifiedBlockEpsilon
end
end
