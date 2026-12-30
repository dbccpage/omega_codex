import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (unramifiedTwistClass unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add nx)
variable {x : Pt} {a b c : Cl x} {M M' N : Multiset (Cl x × ℕ)} {p q r : Cl x × ℕ}
theorem isUnlinkedSegmentProduct_sg (h : IsUnlinkedSegmentProduct a M) : IsUnlinkedSegmentProduct a (sg a) := Classical.epsilon_spec (p := IsUnlinkedSegmentProduct a) ⟨M, h⟩
theorem sg_eq_of_isUnlinkedSegmentProduct (h : IsUnlinkedSegmentProduct a M) : sg a = M := h.uniq (isUnlinkedSegmentProduct_sg h)
theorem isUnlinkedSegmentProduct_sg_of_GP {ψ} (G : GoodPsi x ψ) (h : 0 < dm a) (w : IsGenericClass ψ a) : IsUnlinkedSegmentProduct a (sg a) :=
  let ⟨_, s⟩ := exists_isUnlinkedSegmentProduct G h w; isUnlinkedSegmentProduct_sg s
theorem map_range_add_multiset {α : Type*} (f : ℕ → α) (m n : ℕ) : (Multiset.range (m + n)).map f =
    (Multiset.range m).map f + (Multiset.range n).map fun k => f (m + k) := by
  simp [Multiset.range, List.range_add, Function.comp_def]
theorem bind_range_succ {α : Type} (n : ℕ) (F : ℕ → Multiset α) :
    (Multiset.range (n + 1)).bind F = F 0 + (Multiset.range n).bind fun i => F (i + 1) := by
  have := map_range_add_multiset (fun i => F i) 1 n
  rw [add_comm 1 n] at this
  simp only [Multiset.bind, this, Multiset.join_add, add_comm 1]
  simp [Multiset.range_succ, Multiset.join]
theorem range_bind_add_eq_clebschGordan (a b : ℕ) : ((Multiset.range (a + 1)).bind fun i => (Multiset.range (b + 1)).map fun j => i + j) =
    (Multiset.range (min a b + 1)).bind fun s => (Multiset.range (a + b - 2 * s + 1)).map fun k => s + k := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero =>
      have : ∀ n, ((Multiset.range n).bind fun a => ({a} : Multiset ℕ)) = Multiset.range n := fun n => by
        rw [Multiset.bind_singleton, Multiset.map_id']
      simp [this]; exact Multiset.cons_swap _ _ _
    | succ b =>
      have e1 : ∀ i, (Multiset.range (b + 1 + 1)).map (fun j => i + 1 + j) =
          {i + 1 + (b + 1)} + (Multiset.range (b + 1)).map fun j => 1 + (i + j) := by
        intro i; rw [Multiset.range_succ (b + 1), Multiset.map_cons, Multiset.singleton_add]; congr 1
        exact Multiset.map_congr rfl fun j _ => by omega
      have e2 : ((Multiset.range (a + 1)).bind fun i => (Multiset.range (b + 1)).map fun j => 1 + (i + j)) =
          ((Multiset.range (a + 1)).bind fun i => (Multiset.range (b + 1)).map fun j => i + j).map (1 + ·) := by
        simp [Multiset.map_bind, Multiset.map_map]
      have e3 : min (a + 1) (b + 1) = min a b + 1 := by omega
      have e5 : ∀ s, (Multiset.range (a + 1 + (b + 1) - 2 * (s + 1) + 1)).map (fun k => s + 1 + k) =
          ((Multiset.range (a + b - 2 * s + 1)).map fun k => s + k).map (1 + ·) := fun s => by
        rw [show a + 1 + (b + 1) - 2 * (s + 1) = a + b - 2 * s by omega, Multiset.map_map]
        exact Multiset.map_congr rfl fun j _ => by simp only [Function.comp]; omega
      have e4 := map_range_add_multiset id (b + 1 + 1) (a + 1)
      rw [bind_range_succ (a + 1), e3, bind_range_succ (min a b + 1)]
      simp only [e1, e5, Multiset.bind_add, Multiset.bind_singleton, e2, ih b, zero_add, Nat.mul_zero, Nat.sub_zero]
      rw [← Multiset.map_bind, ← add_assoc]; congr 1
      simp only [Multiset.map_id', id] at e4 ⊢
      rw [show a + 1 + (b + 1) + 1 = b + 1 + 1 + (a + 1) by omega, e4]; congr 1
      exact Multiset.map_congr rfl fun j _ => by omega
theorem string_eq_map_range (p : Cl x × ℕ) : str p = (Multiset.range (p.2 + 1)).map fun i : ℕ => unramifiedTwistClass p.1 ((i : ℝ) - p.2 / 2) := by
  rw [str, Finset.range_val]
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [← tw_re]; push_cast; rfl
theorem clebschGordan_bind_string (h : dm p.1 = 1) : (cg1 p q).bind str = (str p).bind fun c => (str q).map (tw (cc c)) := by
  obtain ⟨χ, k, e⟩ := exists_charClass_of_dim_eq_one h
  obtain ⟨pc, a⟩ := p
  obtain ⟨d, b⟩ := q
  obtain rfl : ch χ = pc := e
  let g : ℕ → Cl x := fun n => tw (nu x ((n : ℂ) - ((a : ℂ) + b) / 2)) (tw χ d)
  have L : (cg1 (ch χ, a) (d, b)).bind str = ((Multiset.range (min a b + 1)).bind fun s =>
      (Multiset.range (a + b - 2 * s + 1)).map fun k => s + k).map g := by
    rw [Multiset.map_bind]
    simp only [cg1, centralChar_charClass k, Finset.range_val, Multiset.bind_map]
    refine Multiset.bind_congr fun s hs => ?_
    have hs' : s < min a b + 1 := Multiset.mem_range.1 hs
    rw [str, Multiset.map_map, Finset.range_val]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [g, Function.comp]
    congr 2
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have R : ((str (ch χ, a)).bind fun c => (str (d, b)).map (tw (cc c))) = ((Multiset.range (a + 1)).bind fun i =>
      (Multiset.range (b + 1)).map fun j => i + j).map g := by
    rw [Multiset.map_bind]
    simp only [str, Finset.range_val, Multiset.bind_map]
    refine Multiset.bind_congr fun i _ => ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [g, Function.comp]
    rw [twist_charClass, centralChar_charClass ((nu_cont _).mul k), tw_tw, tw_tw, show ((i + j : ℕ) : ℂ) - ((a : ℂ) + b) / 2 = (i - a / 2) + (j - b / 2) by
      push_cast; ring, nu_add]
    exact congrArg (tw · d) (MonoidHom.ext fun u => by simp only [MonoidHom.mul_apply]; exact mul_right_comm _ _ _)
  rw [L, R, range_bind_add_eq_clebschGordan]
theorem clebschGordanMultiset_bind_string (h : ∀ p ∈ M, dm p.1 = 1) : (cgM M N).bind str = (M.bind str).bind fun c => (N.bind str).map (tw (cc c)) := by
  simp only [cgM, Multiset.bind_assoc, Multiset.map_bind]
  refine Multiset.bind_congr fun p m => ?_
  rw [Multiset.bind_bind]
  exact Multiset.bind_congr fun q _ => clebschGordan_bind_string (h p m)
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (unramifiedTwistClass unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add nx)
variable {x : Pt} {a b c : Cl x} {M M' N : Multiset (Cl x × ℕ)} {p q r : Cl x × ℕ}
def segmentLinePoint (r : Cl x × ℕ) (k : ℕ) : Cl x := unramifiedTwistClass r.1 ((k : ℝ) - r.2 / 2)
def cbS (r : Cl x × ℕ) (i l : ℕ) : Cl x × ℕ := (unramifiedTwistClass r.1 ((i : ℝ) - r.2 / 2 + l / 2), l)
theorem str_S (r : Cl x × ℕ) (i l : ℕ) : str (cbS r i l) = (Multiset.range (l + 1)).map fun k => segmentLinePoint r (i + k) := by
  rw [string_eq_map_range]
  refine Multiset.map_congr rfl fun k _ => ?_
  simp only [cbS, segmentLinePoint, unramifiedTwistClass_add]; congr 1; push_cast; ring
theorem segmentLinePoint_injective (h : Cu r.1) {i j : ℕ} (e : segmentLinePoint r i = segmentLinePoint r j) : i = j := by
  have := congrArg nx e
  rw [segmentLinePoint, segmentLinePoint, nx_twc_eq_add h.pos, nx_twc_eq_add h.pos] at this
  have : (i : ℝ) = j := by linarith
  exact_mod_cast this
theorem mem_string_subsegment_iff : c ∈ str (cbS r i l) ↔ ∃ k, i ≤ k ∧ k ≤ i + l ∧ segmentLinePoint r k = c := by
  rw [str_S, Multiset.mem_map]
  constructor
  · rintro ⟨k, m, rfl⟩; have := Multiset.mem_range.1 m; exact ⟨i + k, by omega, by omega, rfl⟩
  · rintro ⟨k, h, h', rfl⟩; exact ⟨k - i, Multiset.mem_range.2 (by omega), by congr 1; omega⟩
theorem eq_subsegment_of_string_subset (hr : Cu r.1) (h : ∀ c ∈ str p, c ∈ str r) : ∃ i : ℕ, i + p.2 ≤ r.2 ∧ p = cbS r i p.2 := by
  obtain ⟨i, hi, e⟩ := mem_str.1 (h _ (mem_str.2 ⟨0, by simp, rfl⟩))
  have ep : p.1 = unramifiedTwistClass r.1 ((i : ℝ) - r.2 / 2 + p.2 / 2) := by rw [← unramifiedTwistClass_add, e, unramifiedTwistClass_add]; simp [unramifiedTwistClass_zero]
  refine ⟨i, ?_, Prod.ext ep rfl⟩
  obtain ⟨j, hj, e'⟩ := mem_str.1 (h _ (mem_str.2 ⟨p.2, le_rfl, rfl⟩))
  rw [ep, unramifiedTwistClass_add] at e'
  have := segmentLinePoint_injective (i := j) (j := i + p.2) hr (by rw [segmentLinePoint, segmentLinePoint, e']; congr 1; push_cast; ring)
  omega
def segmentUnionInter (p q : Cl x × ℕ) : Prop := ∃ (u : Cl x × ℕ) (I : Multiset (Cl x × ℕ)), Cu u.1 ∧ CuspidalMultisegment I ∧
  str p + str q = str u + I.bind str ∧
  (∀ t, min t (u.2 + 1) + (I.map fun s => min t (s.2 + 1)).sum ≤ min t (p.2 + 1) + min t (q.2 + 1)) ∧
  ∃ t, t ≤ max (p.2 + 1) (q.2 + 1) ∧ min t (u.2 + 1) + (I.map fun s => min t (s.2 + 1)).sum < min t (p.2 + 1) + min t (q.2 + 1)
theorem segmentUnionInter.symm : segmentUnionInter p q → segmentUnionInter q p := fun ⟨u, I, h1, h2, h3, h4, t, h5, h6⟩ =>
  ⟨u, I, h1, h2, by rw [add_comm, h3], fun t => by have := h4 t; omega, t, by omega, by omega⟩
theorem cuspidal_subsegment (hr : Cu r.1) (i l : ℕ) : Cu (cbS r i l).1 := LocalHarmonicAnalysis.GeometricLemma.cuspidal_unramifiedTwistClass hr
theorem segmentUnionInter_subsegment (hr : Cu r.1) {i j a b : ℕ} (hp : p = cbS r i a) (hq : q = cbS r j b) (h1 : i < j) (h2 : i + a < j + b)
    (h3 : j ≤ i + a + 1) : segmentUnionInter p q := by
  subst hp hq
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1.le
  by_cases h4 : i + c ≤ i + a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ a by omega)
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ b by omega)
    refine ⟨cbS r i (c + d + 1 + f), {cbS r (i + c) d}, cuspidal_subsegment hr _ _, by simpa [CuspidalMultisegment] using cuspidal_subsegment hr _ _, ?_, fun t => ?_,
      max (c + d + 1) (d + 1 + f + 1), ?_, ?_⟩
    · simp only [str_S, Multiset.singleton_bind]
      rw [show c + d + 1 + f + 1 = c + (d + 1) + (f + 1) by omega, show d + 1 + f + 1 = (d + 1) + (f + 1) by omega,
        show c + d + 1 = c + (d + 1) by omega, map_range_add_multiset, map_range_add_multiset, map_range_add_multiset]
      simp only [map_range_add_multiset, add_assoc]
      abel
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
  · obtain rfl : c = a + 1 := by omega
    refine ⟨cbS r i (a + 1 + b), 0, cuspidal_subsegment hr _ _, by simp [CuspidalMultisegment], ?_, fun t => ?_, max (a + 1) (b + 1), ?_, ?_⟩
    · simp only [str_S, Multiset.zero_bind, add_zero]
      rw [show a + 1 + b + 1 = (a + 1) + (b + 1) by omega, map_range_add_multiset _ (a + 1) (b + 1)]
      simp only [add_assoc]
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
    · simp [cbS] <;> omega
theorem segmentUnionInter_of_linked (h : LinkedSegments₂ p q) : segmentUnionInter p q := by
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
  · refine segmentUnionInter_subsegment c ei ej l (by omega) ?_
    by_contra z
    have := cov (i + p.2 + 1) (by omega)
    omega
  · refine (segmentUnionInter_subsegment c ej ei (by omega) (by omega) ?_).symm
    by_contra z
    have := cov (j + q.2 + 1) (by omega)
    omega
theorem unlinked_eq_of_bind_string_eq (cM : CuspidalMultisegment M) (uM : IsUnlinked M) (cN : CuspidalMultisegment N) (uN : IsUnlinked N) (e : N.bind str = M.bind str) : N = M := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  obtain ⟨l, rfl, -⟩ := sorted M
  obtain ⟨φ, w, s⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient G (List.forall_mem_map.2 fun p m => dm_qs_pos (cM p m)) (gp_of_mem_map_qs G cM)
  have sp := sq_supp cM s
  exact ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, cM, uM, sp⟩).uniq ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, cN, uN, sp.trans e.symm⟩) ▸ rfl
theorem truncatedLengthSum_unlinked_minimal (cM : CuspidalMultisegment M) (uM : IsUnlinked M) (N : Multiset (Cl x × ℕ)) (cN : CuspidalMultisegment N) (e : N.bind str = M.bind str) :
    (∀ t, truncatedLengthSum M t ≤ truncatedLengthSum N t) ∧ (N ≠ M → ∃ t, truncatedLengthSum M t < truncatedLengthSum N t) := by
  obtain ⟨D, hD⟩ : ∃ D, D = Multiset.card (M.bind str) := ⟨_, rfl⟩
  induction hm : ∑ t ∈ Finset.range (D + 1), truncatedLengthSum N t using Nat.strong_induction_on generalizing N with
  | _ m ih =>
  by_cases u : IsUnlinked N
  · rw [unlinked_eq_of_bind_string_eq cM uM cN u e]; simp
  simp only [IsUnlinked, LinkedSegments₂, not_forall, not_not] at u
  obtain ⟨p, mp, q, mq, l⟩ := u
  have pq : p ≠ q := by rintro rfl; exact l.1 (Multiset.Subset.refl _)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem mp
  obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 mq).resolve_left pq.symm)
  obtain ⟨u, I, cu, cI, es, le, t0, ht, lt⟩ := segmentUnionInter_of_linked l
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
  obtain ⟨A, -⟩ := ih _ sl _ cN' e' rfl
  refine ⟨fun t => (A t).trans ?_, fun _ => ⟨t0, (A t0).trans_lt ?_⟩⟩
  · rw [dN, dN']; have := le t; omega
  · rw [dN, dN']; omega
theorem eq_of_small_of_truncatedLengthSum_le (cN : CuspidalMultisegment N) (hM : Sm M) (e : M.bind str = N.bind str) (h : ∀ t, truncatedLengthSum N t ≤ truncatedLengthSum M t) : N = M := by
  by_contra z
  obtain ⟨t, l⟩ := (truncatedLengthSum_unlinked_minimal hM.cu hM.unl N cN e.symm).2 z
  exact absurd (h t) (not_le.2 l)
theorem comb : Comb := fun x M N cM cN => ⟨clebschGordanMultiset_bind_string, fun s e h => eq_of_small_of_truncatedLengthSum_le cN s e h⟩
end CMBaseChange
end
end
section
open NumberField Filter Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {x : Pt} {M M' N : Multiset (Cl x × ℕ)} {n m R R' : ℕ}
theorem lt_card_filter_iff_of_antitone {L : Fin R → ℕ} (h : Antitone L) (r : Fin R) (i : ℕ) :
    (r : ℕ) < (univ.filter fun j => i < L j).card ↔ i < L r := by
  constructor
  · intro k
    by_contra z
    have : (univ.filter fun j => i < L j) ⊆ univ.filter fun j : Fin R => (j : ℕ) < r := fun j m => by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_contra y
      exact z ((mem_filter.1 m).2.trans_le (h (Fin.le_def.2 (by omega))))
    have c := card_le_card this
    rw [Fin.card_filter_val_lt] at c
    omega
  · intro k
    have : (univ.filter fun j : Fin R => (j : ℕ) < r + 1) ⊆ univ.filter fun j => i < L j := fun j m => by
      have m' := (mem_filter.1 m).2
      exact mem_filter.2 ⟨mem_univ _, k.trans_le (h (Fin.le_def.2 (by omega)))⟩
    have c := card_le_card this
    rw [Fin.card_filter_val_lt] at c
    have := r.2
    omega
theorem sum_transposedPartition {L : Fin R → ℕ} (h : Antitone L) (hs : ∑ j, L j = n) (hp : ∀ j, 0 < L j) {b : ℕ → ℕ}
    (hb : ∀ i, b i = (univ.filter fun j => i < L j).card) (f : ℕ → ℕ) (f0 : f 0 = 0) :
    ∑ r ∈ range n, f (transposedPartition n b r) = ∑ j, f (L j) := by
  have Rn : R ≤ n := by
    rw [← hs]; simpa using Finset.card_nsmul_le_sum univ L 1 fun j _ => hp j
  have le : ∀ j, L j ≤ n := fun j => hs ▸ Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (mem_univ j)
  let L' : ℕ → ℕ := fun r => if h : r < R then L ⟨r, h⟩ else 0
  have e : ∀ r, transposedPartition n b r = L' r := fun r => by
    by_cases k : r < R
    · have : (range n).filter (fun i => r < b i) = range (L ⟨r, k⟩) := by
        ext i; simp only [mem_filter, mem_range, hb]
        have := lt_card_filter_iff_of_antitone h ⟨r, k⟩ i
        simp only at this
        rw [this]; have := le ⟨r, k⟩; omega
      simp [transposedPartition, this, L', k]
    · simp only [transposedPartition, L', k, dite_false]
      refine card_eq_zero.2 (filter_false_of_mem fun i _ => ?_)
      rw [hb]
      have := (card_le_univ (univ.filter fun j => i < L j)).trans_eq (Fintype.card_fin R)
      omega
  simp only [e]
  rw [← Finset.sum_subset (range_subset_range.2 Rn) (f := fun r => f (L' r)) fun r _ k => by
    simp only [mem_range, not_lt] at k; simp [L', not_lt.2 k, f0]]
  rw [← Fin.sum_univ_eq_sum_range (fun r => f (L' r))]
  exact sum_congr rfl fun j _ => by simp [L', j.2]
theorem sum_comp_trp_eq_sum {l : Fin R → ℕ} (hs : ∑ j, l j = n) (hp : ∀ j, 0 < l j) {b : ℕ → ℕ}
    (hb : ∀ i, b i = (univ.filter fun j => i < l j).card) (f : ℕ → ℕ) (f0 : f 0 = 0) :
    ∑ r ∈ range n, f (transposedPartition n b r) = ∑ j, f (l j) := by
  let e : Fin R ≃ Fin R := Fin.revPerm.trans (Tuple.sort l)
  have a : Antitone (l ∘ e) := fun i j k => Tuple.monotone_sort l (Fin.rev_le_rev.2 k)
  have c : ∀ i, (univ.filter fun j => i < l j).card = (univ.filter fun j => i < (l ∘ e) j).card := fun i =>
    (Finset.card_bij (fun j _ => e.symm j) (by simp) (by simp) fun j m => ⟨e j, by simpa using m, by simp⟩)
  rw [sum_transposedPartition a ((e.sum_comp l).trans hs) (fun j => hp _) (fun i => (hb i).trans (c i)) f f0]
  exact e.sum_comp (fun j => f (l j))
theorem clebschGordanCount_eq_sum_sum {l : Fin R → ℕ} {l' : Fin R' → ℕ} (hs : ∑ j, l j = n) (hs' : ∑ j, l' j = m) (hp : ∀ j, 0 < l j)
    (hp' : ∀ j, 0 < l' j) {b b' : ℕ → ℕ} (hb : ∀ i, b i = (univ.filter fun j => i < l j).card)
    (hb' : ∀ i, b' i = (univ.filter fun j => i < l' j).card) (t : ℕ) :
    cgF n m t b b' = ∑ j, ∑ j', cgf t (l j) (l' j') := by
  rw [cgF, sum_comp_trp_eq_sum hs hp hb (fun u => ∑ r' ∈ range m, cgf t u (transposedPartition m b' r')) (by simp [cgf])]
  exact sum_congr rfl fun j _ => sum_comp_trp_eq_sum hs' hp' hb' (cgf t (l j)) (by simp [cgf])
theorem sum_map_length_eq_sum {l : Fin R → ℕ} (h : M.map (fun p => p.2 + 1) = univ.val.map l) (G : ℕ → ℕ) :
    (M.map fun p => G (p.2 + 1)).sum = ∑ j, G (l j) := by
  have : M.map (fun p => G (p.2 + 1)) = (M.map fun p => p.2 + 1).map G := by rw [Multiset.map_map]; rfl
  rw [this, h, Multiset.map_map]; rfl
theorem truncatedLengthSum_clebschGordan (p q : Cl x × ℕ) (t : ℕ) : truncatedLengthSum (cg1 p q) t = cgf t (p.2 + 1) (q.2 + 1) := by
  simp only [truncatedLengthSum, cg1, Multiset.map_map, cgf]
  rw [show min (p.2 + 1) (q.2 + 1) = min p.2 q.2 + 1 by omega]
  exact sum_congr rfl fun i k => by
    have := mem_range.1 k
    simp only [Function.comp]; congr 1; omega
theorem truncatedLengthSum_cgM (M N : Multiset (Cl x × ℕ)) (t : ℕ) :
    truncatedLengthSum (cgM M N) t = (M.map fun p => (N.map fun q => cgf t (p.2 + 1) (q.2 + 1)).sum).sum := by
  simp only [truncatedLengthSum, cgM, Multiset.map_bind, Multiset.sum_bind]
  exact congrArg _ (Multiset.map_congr rfl fun p _ => congrArg _ (Multiset.map_congr rfl fun q _ => truncatedLengthSum_clebschGordan p q t))
theorem truncatedLengthSum_cgM_eq_sum_cgf {l : Fin R → ℕ} {l' : Fin R' → ℕ} (h : M.map (fun p => p.2 + 1) = univ.val.map l)
    (h' : N.map (fun p => p.2 + 1) = univ.val.map l') (t : ℕ) : truncatedLengthSum (cgM M N) t = ∑ j, ∑ j', cgf t (l j) (l' j') := by
  rw [truncatedLengthSum_cgM, sum_map_length_eq_sum h fun u => (N.map fun q => cgf t u (q.2 + 1)).sum]
  exact sum_congr rfl fun j _ => sum_map_length_eq_sum h' (cgf t (l j))
theorem truncatedLengthSum_eq_sum_min {l : Fin R → ℕ} (h : N.map (fun p => p.2 + 1) = univ.val.map l) (t : ℕ) : truncatedLengthSum N t = ∑ j, min t (l j) :=
  sum_map_length_eq_sum h (min t)
theorem sum_size_le_sum_min_of_zeroOne_matrix {l : Fin R → ℕ} (β : SymplecticTransfer.Blocks n) (Mx : Fin R → Finset (Fin β.r)) (hc : ∀ j, (Mx j).card = l j)
    (hs : ∀ i : Fin β.r, (univ.filter fun j => i ∈ Mx j).card = sz β i) (t : ℕ) :
    ∑ i ∈ range t, sz β i ≤ ∑ j, min t (l j) := by
  let g : ℕ → ℕ := fun i => if i < t then sz β i else 0
  have z : ∀ i, β.r ≤ i → sz β i = 0 := fun i k => card_eq_zero.2 (filter_false_of_mem fun a _ => by
    have := (β.blk a).2; omega)
  have e : ∑ i ∈ range t, sz β i = ∑ i ∈ range β.r, g i := by
    rw [sum_congr rfl (g := g) fun i k => by simp [g, mem_range.1 k],
      Finset.sum_subset (range_subset_range.2 (Nat.le_add_right t β.r)) fun i _ k => by simp only [mem_range, not_lt] at k; simp [g, not_lt.2 k],
      ← Finset.sum_subset (range_subset_range.2 (Nat.le_add_left β.r t)) fun i _ k => by
        simp only [mem_range, not_lt] at k; simp [g, z i k]]
  rw [e, ← Fin.sum_univ_eq_sum_range g]
  have : ∀ i : Fin β.r, g i = ∑ j, if (i : ℕ) < t ∧ i ∈ Mx j then 1 else 0 := fun i => by
    by_cases k : (i : ℕ) < t
    · simp only [g, if_pos k, k, true_and]; rw [← hs i, card_filter]
    · simp [g, k]
  simp only [this]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← card_filter]
  refine le_min ?_ ?_
  · refine (card_le_card (t := univ.filter fun i : Fin β.r => (i : ℕ) < t) fun i m => by
      simp only [mem_filter, mem_univ, true_and] at *; exact m.1).trans ?_
    rw [Fin.card_filter_val_lt]; omega
  · exact (card_le_card fun i m => by simp only [mem_filter, mem_univ, true_and] at m; exact m.2).trans (hc j).le
end CMBaseChange
end
end
