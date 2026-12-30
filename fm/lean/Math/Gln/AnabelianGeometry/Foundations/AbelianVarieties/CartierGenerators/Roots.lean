import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Part02
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (L : IntermediateField K Ω)

theorem mul_mem_span_functionsOver {a b : C.F}
    (ha : a ∈ Submodule.span Ω (C.FunctionSubfieldOver L : Set C.F)) (hb : b ∈ Submodule.span Ω (C.FunctionSubfieldOver L : Set C.F)) :
    a * b ∈ Submodule.span Ω (C.FunctionSubfieldOver L : Set C.F) := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    induction hb using Submodule.span_induction with
    | mem e' he' => exact Submodule.subset_span (mul_mem he he')
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul m u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul m u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu

theorem mem_span_functionsOver_of_mem_closure {y : C.F}
    (hy : y ∈ Subring.closure ((C.FunctionSubfieldOver L : Set C.F) ∪ Set.range (algebraMap Ω C.F))) :
    y ∈ Submodule.span Ω (C.FunctionSubfieldOver L : Set C.F) := by
  induction hy using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | ⟨c, rfl⟩
    · exact Submodule.subset_span hz
    · rw [← mul_one (algebraMap Ω C.F c), ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem _))
  | zero => exact zero_mem _
  | one => exact Submodule.subset_span (one_mem _)
  | add u v _ _ hu hv => exact add_mem hu hv
  | neg u _ hu => exact neg_mem hu
  | mul u v _ _ hu hv => exact mul_mem_span_functionsOver C L hu hv

theorem exists_div_span_functionsOver (hT : C.FunctionSubfieldOver ⊤ = ⊤) (y : C.F) :
    ∃ u v : C.F, u ∈ Submodule.span Ω (C.FunctionSubfieldOver L : Set C.F) ∧ v ∈ Submodule.span Ω (C.FunctionSubfieldOver L : Set C.F) ∧
      v ≠ 0 ∧ y = u / v := by
  have hy : y ∈ Subfield.closure ((C.FunctionSubfieldOver L : Set C.F) ∪ Set.range (algebraMap Ω C.F)) := by
    have h1 : y ∈ C.FunctionSubfieldOver ⊤ := by rw [hT]; exact Subfield.mem_top y
    refine Subfield.closure_mono ?_ h1
    rintro z (hz | ⟨c, -, rfl⟩)
    · exact Or.inl (Subfield.subset_closure (Or.inl hz))
    · exact Or.inr ⟨c, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.1 hy
  by_cases hv0 : v = 0
  · refine ⟨0, 1, zero_mem _, Submodule.subset_span (one_mem _), one_ne_zero, ?_⟩
    rw [hv0, div_zero, zero_div]
  · exact ⟨u, v, mem_span_functionsOver_of_mem_closure C L hu, mem_span_functionsOver_of_mem_closure C L hv, hv0, rfl⟩

end

theorem root_mem_functionsOver {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (y : C.F) (hy : y ^ p ∈ C.FunctionSubfieldOver L) : y ∈ C.FunctionSubfieldOver L := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := functionField_charP C p
  have : IsAlgClosed L := hL.1
  have hLF : ∀ c : L, algebraMap Ω C.F (c : Ω) ∈ C.FunctionSubfieldOver L := fun c =>
    Subfield.subset_closure (Or.inr ⟨c, c.2, rfl⟩)
  obtain ⟨u, v, hu, hv, hv0, rfl⟩ := exists_div_span_functionsOver C L hC.2.2.2.2.1 y
  obtain ⟨m, a, e, hue⟩ := Submodule.mem_span_set'.1 hu
  obtain ⟨m', b, e', hve⟩ := Submodule.mem_span_set'.1 hv
  set w := (u / v) ^ p with hw
  have hup : u ^ p = ∑ i, (a i) ^ p • ((e i : C.F)) ^ p := by
    rw [← hue, sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow]
  have hvp : v ^ p = ∑ i, (b i) ^ p • ((e' i : C.F)) ^ p := by
    rw [← hve, sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow]
  have hrel0 : u ^ p = w * v ^ p := by
    rw [hw, div_pow]; field_simp
  set W : Submodule L Ω := Submodule.span L (Set.range fun i => b i ^ p)
  have : FiniteDimensional L W := FiniteDimensional.span_of_finite L (Set.finite_range _)
  have : Module.Free L W := Module.Free.of_divisionRing L W
  set ω := Module.finBasis L W
  have hωli : LinearIndependent L (fun k => (ω k : Ω)) :=
    ω.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hbW : ∀ i, b i ^ p ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hbexp0 : ∀ i, ∃ c : Fin (Module.finrank L W) → L, b i ^ p = ∑ kk, ((c kk : L) : Ω) * (ω kk : Ω) := by
    intro i
    refine ⟨fun kk => ω.repr ⟨_, hbW i⟩ kk, ?_⟩
    have h1 := congrArg Subtype.val (ω.sum_repr ⟨_, hbW i⟩)
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul, intermediateField_smul_eq_mul] at h1
    exact h1.symm
  choose cf hbexp using hbexp0
  have hex : ∃ kk, ∑ i, (((cf i kk : L) : Ω)) • ((e' i : C.F)) ^ p ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    apply pow_eq_zero_iff hp.ne_zero |>.1
    rw [hvp]
    have : ∑ i, (b i) ^ p • ((e' i : C.F)) ^ p =
        ∑ kk, (ω kk : Ω) • ∑ i, (((cf i kk : L) : Ω)) • ((e' i : C.F)) ^ p := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbexp i, Finset.sum_smul]
      refine Finset.sum_congr rfl fun kk _ => ?_
      rw [mul_comm]
    rw [this]
    simp [hall]
  obtain ⟨kk, hkk⟩ := hex
  obtain ⟨π, hπ⟩ := exists_dual_of_linearIndependent hωli kk
  have hπb : ∀ i, ((π (b i ^ p) : L) : Ω) = ((cf i kk : L) : Ω) := by
    intro i
    rw [hbexp i, map_sum]
    have : ∀ j, π (((cf i j : L) : Ω) * (ω j : Ω)) =
        (cf i j : L) * (if j = kk then 1 else 0) := by
      intro j
      rw [← intermediateField_smul_eq_mul, map_smul, hπ j, smul_eq_mul]
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hs2 : ∀ c : Fin m' → Ω, ∑ i, (c i) ^ p • (w * ((e' i : C.F)) ^ p) = w * ∑ i, (c i) ^ p • ((e' i : C.F)) ^ p := by
    intro c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
  have hs3 : ∀ c : Fin m' → Ω, ∑ i, c i • (w * ((e' i : C.F)) ^ p) = w * ∑ i, c i • ((e' i : C.F)) ^ p := by
    intro c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
  have hX : ∀ i, (Fin.append (fun i => ((e i : C.F)) ^ p) (fun i => w * ((e' i : C.F)) ^ p) : Fin (m + m') → C.F) i ∈ C.FunctionSubfieldOver L := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact pow_mem (e i).2 p
    · simp only [Fin.append_right]; exact mul_mem (by rw [hw]; exact hy) (pow_mem (e' i).2 p)
  have hLD := placeDivisorFirstStatement_holds p K k Ω hp hU C hC L π (m + m')
    (Fin.append (fun i => a i ^ p) (fun i => -(b i ^ p)))
    (Fin.append (fun i => ((e i : C.F)) ^ p) (fun i => w * ((e' i : C.F)) ^ p)) hX
    (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
      rw [← hup, hs2 b, ← hvp, hrel0, add_neg_cancel])
  rw [Fin.sum_univ_add] at hLD
  simp only [Fin.append_left, Fin.append_right, map_neg, IntermediateField.coe_neg, neg_smul,
    Finset.sum_neg_distrib] at hLD
  choose α hα using fun i => IsAlgClosed.exists_pow_nat_eq (π (a i ^ p)) hp.pos
  choose β hβ using fun i => IsAlgClosed.exists_pow_nat_eq (π (b i ^ p)) hp.pos
  set u' := ∑ i, ((α i : L) : Ω) • ((e i : C.F))
  set v' := ∑ i, ((β i : L) : Ω) • ((e' i : C.F))
  have hu'p : u' ^ p = ∑ i, ((π (a i ^ p) : L) : Ω) • ((e i : C.F)) ^ p := by
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ← hα i]; push_cast; rfl
  have hv'p : v' ^ p = ∑ i, ((π (b i ^ p) : L) : Ω) • ((e' i : C.F)) ^ p := by
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ← hβ i]; push_cast; rfl
  have hkk' : ∑ i, ((π (b i ^ p) : L) : Ω) • ((e' i : C.F)) ^ p ≠ 0 := by simpa only [hπb] using hkk
  have hv'0 : v' ≠ 0 := by
    intro h0
    apply hkk'
    rw [← hv'p, h0, zero_pow hp.ne_zero]
  have hu'v' : u' ^ p = w * v' ^ p := by
    rw [hu'p, hv'p]
    rw [hs3] at hLD
    linear_combination hLD
  have heq : u / v = u' / v' := by
    apply frobenius_inj C.F p
    simp only [frobenius_def]
    have h5 : (u' / v') ^ p = w := by
      rw [div_pow, hu'v', mul_div_assoc, div_self (pow_ne_zero _ hv'0), mul_one]
    rw [h5]
  rw [heq]
  refine div_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
  · rw [Algebra.smul_def]; exact mul_mem (hLF _) (e i).2
  · rw [Algebra.smul_def]; exact mul_mem (hLF _) (e' i).2

theorem cartierPreservesFunctions_holds : CartierPreservesFunctions := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L hL f hf
  have hCa := cartierOperatorStatement_of_derivation derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hGl := (derivationStatementTwo_holds p K k Ω hp hU C hC Δ).2.2.2 L
  refine root_mem_functionsOver hp hU C hC L hL _ ?_
  rw [hCa.1]
  refine neg_mem ?_
  induction p - 1 with
  | zero => simpa using hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact hGl.2 _ ih

end PadicSections.G.Mv
