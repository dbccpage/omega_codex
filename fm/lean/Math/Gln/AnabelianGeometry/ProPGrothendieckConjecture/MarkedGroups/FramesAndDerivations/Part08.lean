import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

theorem exists_generic_scaled_differences {C n I : Type} [Field C] [CharZero C] [Fintype n] [DecidableEq n] [Finite I] (la : I → C)
    (hi : Function.Injective la) (h0 : ∀ c, la c ≠ 0) :
    ∃ a : n → C, ∀ c i j, i ≠ j → ∀ d k l, la d * (a k - a l) = la c * (a i - a j) →
      (d = c ∧ i = k ∧ j = l) ∨ (la d = -la c ∧ j = k ∧ i = l) := by
  let π : n → Module.Dual C (n → C) := fun i => LinearMap.proj i
  let f : (I × n × n) × I × n × n → Module.Dual C (n → C) := fun t =>
    la t.2.1 • (π t.2.2.1 - π t.2.2.2) - la t.1.1 • (π t.1.2.1 - π t.1.2.2)
  obtain ⟨a, ha⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun t : {t // ∃ x, f t x ≠ 0} => f t) (fun t => t.2)
  refine ⟨a, fun c i j hij d k l h => ?_⟩
  have H : ∀ x, f ((c, i, j), d, k, l) x = 0 := by
    by_contra hn
    push Not at hn
    exact ha ⟨_, hn⟩ (by simp [f, π, h])
  have h1 := H (Pi.single i 1)
  have h2 := H (Pi.single j 1)
  have hc := h0 c
  simp only [f, π, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_apply, smul_eq_mul, hij, hij.symm, if_true, if_false] at h1 h2
  by_cases e1 : k = i
  · subst e1
    by_cases e2 : l = j
    · subst e2
      left
      refine ⟨hi ?_, rfl, rfl⟩
      simp [hij.symm] at h1
      linear_combination h1
    · simp [hij, e2, hc] at h2
  · by_cases e2 : l = i
    · subst e2
      by_cases e3 : k = j
      · right
        refine ⟨?_, e3.symm, rfl⟩
        simp [e1] at h1
        linear_combination -h1
      · simp [hij, e3, hc] at h2
    · simp [e1, e2, hc] at h1

theorem indicator_scaled_difference_eq_mem {C n I : Type} [Field C] [Fintype n] [DecidableEq n] [Finite I] [DecidableEq C] (la : I → C) (a : n → C)
    (L : LieSubalgebra C (I → Matrix n n C)) (hA : (la · • diagonal a) ∈ L) (hB : (la · • of fun i j => a i - a j) ∈ L)
    (μ : C) (hμ : μ ≠ 0) : (fun d => of fun k l => if la d * (a k - a l) = μ then (1 : C) else 0) ∈ L := by
  have := Fintype.ofFinite I
  have key : ∀ S : Finset C, (fun d => of fun k l => (∏ ν ∈ S, (la d * (a k - a l) - ν)) * (la d * (a k - a l))) ∈ L := by
    intro S
    induction S using Finset.induction_on with
    | empty => convert hB using 1; ext d k l; simp
    | insert ν S hν ih =>
      convert L.sub_mem (L.lie_mem hA ih) (L.smul_mem ν ih) using 1
      ext d k l
      simp [Finset.prod_insert hν, LieRing.of_associative_ring_bracket]
      ring
  let S := (Finset.univ.image fun t : I × n × n => la t.1 * (a t.2.1 - a t.2.2)).erase μ
  have hp : (∏ ν ∈ S, (μ - ν)) * μ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun ν h => sub_ne_zero.2 (Finset.ne_of_mem_erase h).symm) hμ
  convert L.smul_mem ((∏ ν ∈ S, (μ - ν)) * μ)⁻¹ (key S) using 1
  ext d k l
  simp only [of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, inv_mul_cancel₀ hp]
  · rw [Finset.prod_eq_zero (s := S) (i := la d * (a k - a l)) (f := fun ν => la d * (a k - a l) - ν)
      (Finset.mem_erase.2 ⟨h, Finset.mem_image.2 ⟨(d, k, l), Finset.mem_univ _, rfl⟩⟩) (sub_self _)]
    simp

theorem auxGroupClaim_holds : TwoGeneratorsForProduct := by
  intro C n I _ _ _ _ _ la h3 hi h0
  classical
  have := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := exists_generic_scaled_differences (n := n) la hi h0
  refine ⟨diagonal a, of fun i j => a i - a j, fun Z hZ => ?_⟩
  set L := LieSubalgebra.lieSpan C (I → Matrix n n C) {(la · • diagonal a), (la · • of fun i j => a i - a j)}
  have hA : (la · • diagonal a) ∈ L := LieSubalgebra.subset_lieSpan (by simp)
  have hB : (la · • of fun i j => a i - a j) ∈ L := LieSubalgebra.subset_lieSpan (by simp)
  have hn : ∀ c, la c ≠ -la c := fun c h => h0 c (by linear_combination h / 2)
  have hF : ∀ c i j, i ≠ j → (fun d => if d = c then single i j (1 : C) else if la d = -la c then single j i 1 else 0) ∈ L := by
    intro c i j hij
    have hμ : la c * (a i - a j) ≠ 0 := fun h => by
      rcases ha c i j hij c i i (by rw [h]; simp) with h | h
      · exact hij h.2.2.symm
      · exact hij h.2.1.symm
    convert indicator_scaled_difference_eq_mem la a L hA hB _ hμ using 1
    ext d k l
    have := ha c i j hij d k l
    have := hn c
    by_cases h1 : d = c
    · subst h1
      simp only [if_true, single, of_apply]
      congr 1
      exact propext ⟨fun h => by rw [h.1, h.2], by tauto⟩
    · by_cases h2 : la d = -la c
      · simp only [if_neg h1, if_pos h2, single, of_apply]
        congr 1
        exact propext ⟨fun h => by rw [h.1, h.2, h2]; ring, by tauto⟩
      · simp only [if_neg h1, if_neg h2, of_apply, Matrix.zero_apply]
        rw [if_neg (by tauto)]
  have hE : ∀ c i k, i ≠ k → (Pi.single c (single i k (1 : C)) : I → Matrix n n C) ∈ L := by
    intro c i k hik
    obtain ⟨j, hji, hjk⟩ := ENat.exists_ne_ne_of_three_le (α := n) (by simpa using h3) i k
    convert L.smul_mem (2⁻¹ : C) (L.add_mem (hF c i k hik) (L.lie_mem (hF c i j hji.symm) (hF c j k hjk))) using 1
    funext d
    simp only [LieRing.of_associative_ring_bracket, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.single_apply]
    split_ifs
    · rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hik.symm, sub_zero, mul_one, ← two_smul C, smul_smul]
      simp
    · rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hik]
      simp
    · simp
  obtain ⟨o⟩ : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hD : ∀ c i j, (Pi.single c (single i j (1 : C) - if i = j then single o o 1 else 0) : I → Matrix n n C) ∈ L := by
    intro c i j
    by_cases h : i = j
    · subst h
      by_cases h : i = o
      · simp [h]
      · convert L.lie_mem (hE c i o h) (hE c o i (Ne.symm h)) using 1
        funext d
        simp only [LieRing.of_associative_ring_bracket, Pi.sub_apply, Pi.mul_apply, Pi.single_apply]
        split_ifs <;> simp
    · simpa [h] using hE c i j h
  have : Z = ∑ c, ∑ i, ∑ j, Z c i j • (Pi.single c (single i j (1 : C) - if i = j then single o o 1 else 0) : I → Matrix n n C) := by
    funext d
    have h := hZ d
    simp only [trace, diag] at h
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single d (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [Pi.single_eq_same, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_smul, h, zero_smul, sub_zero]
    simpa using matrix_eq_sum_single (Z d)
  rw [this]
  exact sum_mem fun c _ => sum_mem fun i _ => sum_mem fun j _ => L.smul_mem _ (hD c i j)
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
