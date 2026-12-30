import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.GeneratorFibres

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem isDivOf_finset_prod {k F : Type} [Field k] [Field F] [Algebra k F] {s : Finset ℕ} {f : ℕ → F}
    {D : ℕ → HDiv k F} (hf : ∀ j ∈ s, IsDivOf k F (f j) (D j)) :
    IsDivOf k F (∏ j ∈ s, f j) (∑ j ∈ s, D j) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro V t _; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isDivOf_mul₄ (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem exists_isPrimitiveRoot_of_isAlgClosed₃ {K : Type} [Field K] [IsAlgClosed K] {l : ℕ} (hl : 0 < l) (hlK : (l : K) ≠ 0) :
    ∃ ζ : K, IsPrimitiveRoot ζ l := by
  haveI : NeZero (l : K) := ⟨hlK⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic l K) (degree_cyclotomic_pos l K hl).ne'
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩


variable {k L k' L' L₁ L₁' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
  [Algebra k' L'] [Field L₁] [Field L₁'] [Algebra L L₁] [Algebra L' L₁'] [Algebra k L₁]
  [Algebra k' L₁'] [IsScalarTower k L L₁] [IsScalarTower k' L' L₁']
  {l : ℕ} {be : HPlace k L ≃ HPlace k' L'} {be₁ : HPlace k L₁ ≃ HPlace k' L₁'} {h : L}
  {E : HDiv k L} {h' : L'} {y : L₁} {y' : L₁'}

theorem fibrePropertyOf_of_isPrimitiveRoot (H : KummerCoverMatchHypotheses l be be₁ h E h' y y')
    (hprin : ∀ D : HDiv k L, D ∈ Prin k L ↔ DivisorPushforward be D ∈ Prin k' L')
    {ζ : k} (hζ : IsPrimitiveRoot ζ l) {ζ' : k'} (hζ' : IsPrimitiveRoot ζ' l)
    (hroot : ∀ c : k, ∃ w : k, w ^ l = c) : FibrePropertyOf be h h' := by
  classical
  intro c
  obtain ⟨w, hw⟩ := hroot c
  have hne : ∀ j : ℕ, y - algebraMap k L₁ (ζ ^ j * w) ≠ 0 :=
    fun j => sub_ne_zero.2 (kummerGenerator_ne_algebraMap H _)
  let Dj : ℕ → HDiv k L₁ := fun j => Classical.choose (H.dv₁ _ (hne j))
  have hDj : ∀ j, IsDivOf k L₁ (y - algebraMap k L₁ (ζ ^ j * w)) (Dj j) :=
    fun j => Classical.choose_spec (H.dv₁ _ (hne j))
  let cj : ℕ → k' := fun j => Classical.choose (exists_isDivOf_generator_sub_const_pushforward H hζ' _ (hDj j))
  have hcj : ∀ j, IsDivOf k' L₁' (y' - algebraMap k' L₁' (cj j)) (DivisorPushforward be₁ (Dj j)) :=
    fun j => Classical.choose_spec (exists_isDivOf_generator_sub_const_pushforward H hζ' _ (hDj j))
  set Q : k'[X] := ∏ j ∈ Finset.range l, (X - C (cj j)) with hQ
  refine ⟨-(Q.coeff 0), fun F hF => ?_⟩
  haveI := H.ne
  haveI := H.ne'
  have hF0 : h - algebraMap k L c ≠ 0 := ne_zero_of_isDivOf₃ H.u hF
  obtain ⟨g', hg'0, hg'⟩ := (hprin F).1 ⟨_, hF0, hF⟩
  have hprod : algebraMap L L₁ (h - algebraMap k L c) =
      ∏ j ∈ Finset.range l, (y - algebraMap k L₁ (ζ ^ j * w)) := by
    have h1 := congrArg (aeval y) (X_pow_sub_C_eq_prod hζ H.prime.pos hw)
    simp only [map_sub, map_pow, aeval_X, aeval_C, map_prod] at h1
    rw [map_sub, ← H.hy, ← IsScalarTower.algebraMap_apply k L L₁, h1]
  have hD₁ : IsDivOf k L₁ (algebraMap L L₁ (h - algebraMap k L c)) (∑ j ∈ Finset.range l, Dj j) := by
    rw [hprod]; exact isDivOf_finset_prod fun j _ => hDj j
  have hg'1 : algebraMap L' L₁' g' ≠ 0 := (_root_.map_ne_zero _).2 hg'0
  obtain ⟨D₁', hD₁'⟩ := H.dv₁' _ hg'1
  have hmatch := divisor_algebraMap_eq_divisorPushforward H hF hg' hD₁ hD₁'
  rw [map_sum] at hmatch
  set P := ∏ j ∈ Finset.range l, (y' - algebraMap k' L₁' (cj j)) with hP
  have hPd : IsDivOf k' L₁' P D₁' := by rw [hmatch]; exact isDivOf_finset_prod fun j _ => hcj j
  have hz : IsDivOf k' L₁' (P * (algebraMap L' L₁' g')⁻¹) 0 := by
    have hinv : IsDivOf k' L₁' (algebraMap L' L₁' g')⁻¹ (-D₁') := fun V t ht => by
      rw [map_inv₀, hD₁' V t ht, Finsupp.neg_apply, zpow_neg]
    simpa using isDivOf_mul₄ hPd hinv
  obtain ⟨lam, hlam⟩ := exists_eq_const_of_valuation_le_one H.L0₁' (z := P * (algebraMap L' L₁' g')⁻¹) (fun W => by
    obtain ⟨t, ht⟩ := H.u₁' W
    rw [hz W t ht]; simp)
  have hPg : P = algebraMap k' L₁' lam * algebraMap L' L₁' g' := by
    rw [← hlam, mul_assoc, inv_mul_cancel₀ hg'1, mul_one]
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (cj j)
  have hQd : Q.natDegree = l := by
    rw [hQ, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (cj j)]
    simp
  have hPQ : P = aeval y' Q := by
    rw [hP, hQ, map_prod]; simp
  have hexp : aeval y' Q =
      y' ^ l + ∑ i ∈ Finset.range l, algebraMap k' L₁' (Q.coeff i) * y' ^ i := by
    rw [aeval_eq_sum_range, hQd, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [← hQd, hQm.coeff_natDegree, one_smul]
    · exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
  set m : L' := algebraMap k' L' lam * g' - h' with hm
  let r : ℕ → L' := fun i => algebraMap k' L' (Q.coeff i) - (if i = 0 then m else 0)
  have h1 : ∑ i ∈ Finset.range l, algebraMap k' L₁' (Q.coeff i) * y' ^ i = algebraMap L' L₁' m := by
    rw [hm, map_sub, map_mul, ← IsScalarTower.algebraMap_apply k' L' L₁', ← hPg, ← H.hy', hPQ,
      hexp]
    ring
  have hsum0 : ∑ i ∈ Finset.range l, algebraMap L' L₁' (r i) * y' ^ i = 0 := by
    have h2 : ∀ i ∈ Finset.range l, algebraMap L' L₁' (r i) * y' ^ i =
        algebraMap k' L₁' (Q.coeff i) * y' ^ i -
          algebraMap L' L₁' (if i = 0 then m else 0) * y' ^ i := by
      intro i _
      simp only [r, map_sub, sub_mul, ← IsScalarTower.algebraMap_apply k' L' L₁']
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, h1,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 H.prime.pos) (fun i _ hi => by simp [hi])]
    simp
  have hr0 := kummer_coeff_eq_zero_of_sum_mul_pow_eq_zero H.prime H.hy' H.hf' H.dim' r hsum0 0 H.prime.pos
  replace hr0 : algebraMap k' L' (Q.coeff 0) = m := by simpa [r, sub_eq_zero] using hr0
  have hfin : h' - algebraMap k' L' (-(Q.coeff 0)) = algebraMap k' L' lam * g' := by
    rw [map_neg, sub_neg_eq_add, hr0, hm]; ring
  rw [hfin]
  by_cases hl0 : lam = 0
  · exfalso
    erw [hl0, map_zero (F := _ →+* _), zero_mul, sub_eq_zero] at hfin
    by_cases hq : -(Q.coeff 0) = 0
    · rw [hq, map_zero] at hfin
      exact ne_zero_of_isDivOf₃ H.u' H.hE' hfin
    · exact divisorPushforward_ne_zero H.E0 (isDivOf_unique₄ H.u' H.hE' (by rw [hfin]; exact isDivOf_algebraMap_zero₃ hq))
  · exact isDivOf_algebraMap_mul hl0 hg'

end G
end PadicSections
