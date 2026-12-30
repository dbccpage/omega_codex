import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.ExponentLoweringOperator

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRelationFirstStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : InducedSpaceStability → PartitionOfUnityLeibnizRule → St_left → ExponentListShiftRules → JacquetIntegralRecursion := by
  intro hk1d hvE hleft hlst 𝕜 _ n γ L J hb g hg a k hak
  set M := sh1 L n (-tau 𝕜) with hM
  set κ := kap 𝕜 n M with hκ
  obtain ⟨-, -, v3, v4⟩ := hvE 𝕜 n g hg.1
  have hII1 : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) (sh1 M n (tau 𝕜)) = NormalisedPrincipalSeries L := by
    rw [hM, (hlst n L 0 0 (-tau 𝕜) (tau 𝕜)).2.2.2.2.2.1]
    obtain ⟨-, -, -, hD0, hE0, -, -⟩ := hlst n L 0 0 (-tau 𝕜 + tau 𝕜) 0
    refine (hlst (n + 1) L 0 0 0 0).2.2.2.2.2.2 𝕜 _ fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact hE0 i h
    · subst h; rw [hD0]; simp
  have hF : ∀ l, (fun x => vv l x * g x) ∈ NormalisedPrincipalSeries (n := n + 1) L := fun l => by rw [← hII1]; exact (v4 M hg l).1
  set A : Fin (n + 1) → ℂ := fun l => J (fun x => vv l x * dH a l g x) with hA
  set P : ℂ := J (fun x => vv a x * g x) with hP
  have h1 : ∀ l, k ≤ l → (if a.val + 1 = l.val then γ else 0) * J (fun x => vv l x * g x) = P + A l := by
    intro l hl
    have hal : a < l := by
      have : k.val ≤ l.val := hl
      exact Fin.lt_def.mpr (by omega)
    rw [← hb _ (hF l) a l hal, v3 a l l]
    have e : (fun x => (if l = l then vv a x * g x else 0) + vv l x * dH a l g x) = (fun x => vv a x * g x) + fun x => vv l x * dH a l g x := by
      funext x; simp
    rw [e, map_add]
  have h2 : ∑ l, A l = κ * P := by
    simp only [hA, hP]
    rw [← map_sum, ← smul_eq_mul, ← map_smul]
    congr 1
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hleft 𝕜 n M g hg a x]; ring
  have h3 : ∀ l, J (fun x => vv l x * (-dH a l g x + if l = a then ((n : ℂ) + 1 - k.val + κ) * g x else 0)) = -A l + if l = a then ((n : ℂ) + 1 - k.val + κ) * P else 0 := by
    intro l
    by_cases hl : l = a
    · subst hl
      have e : (fun x => vv l x * (-dH l l g x + if l = l then ((n : ℂ) + 1 - k.val + κ) * g x else 0)) =
          (-1 : ℂ) • (fun x => vv l x * dH l l g x) + ((n : ℂ) + 1 - k.val + κ) • fun x => vv l x * g x := by
        funext x; simp; ring
      rw [e, map_add, map_smul, map_smul]; simp [hA, hP]
    · have e : (fun x => vv l x * (-dH a l g x + if l = a then ((n : ℂ) + 1 - k.val + κ) * g x else 0)) = (-1 : ℂ) • fun x => vv l x * dH a l g x := by
        funext x; simp [hl]
      rw [e, map_smul]; simp [hA, hl]
  simp only [h3]
  have hak' : a < k := Fin.lt_def.mpr (by omega)
  have s1 : ∑ l, (if k ≤ l then (if a.val + 1 = l.val then γ else 0) * J (fun x => vv l x * g x) else 0) = γ * J (fun x => vv k x * g x) := by
    rw [Finset.sum_eq_single k]
    · simp [hak]
    · intro l _ hl
      by_cases hkl : k ≤ l
      · have : ¬ a.val + 1 = l.val := fun e => hl (Fin.ext (by omega))
        simp [this]
      · simp [hkl]
    · simp
  have s2 : ∑ l, (if k ≤ l then (if a.val + 1 = l.val then γ else 0) * J (fun x => vv l x * g x) else 0) = ∑ l, (if k ≤ l then P + A l else 0) :=
    Finset.sum_congr rfl fun l _ => by
      by_cases hkl : k ≤ l
      · rw [if_pos hkl, if_pos hkl, h1 l hkl]
      · rw [if_neg hkl, if_neg hkl]
  have s3 : ∑ l : Fin (n + 1), (if k ≤ l then P else 0) = ((n : ℂ) + 1 - k.val) * P := by
    rw [← Finset.sum_filter, Finset.sum_const]
    have : (Finset.univ.filter fun l : Fin (n + 1) => k ≤ l) = Finset.Ici k := by ext l; simp
    rw [this, Fin.card_Ici, nsmul_eq_mul, Nat.cast_sub k.2.le]
    push_cast; ring
  have s4 : ∑ l, (if k ≤ l then P + A l else 0) = ∑ l : Fin (n + 1), (if k ≤ l then P else 0) + ∑ l, (if k ≤ l then A l else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by by_cases hkl : k ≤ l <;> simp [hkl]
  have s5 : ∑ l, A l = ∑ l, (if l < k then A l else 0) + ∑ l, (if k ≤ l then A l else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      by_cases hkl : k ≤ l
      · simp [hkl, not_lt.mpr hkl]
      · simp [hkl, not_le.mp hkl]
  have s6 : ∑ l, (if l < k then (-A l + if l = a then ((n : ℂ) + 1 - k.val + κ) * P else 0) else 0) = -∑ l, (if l < k then A l else 0) + ((n : ℂ) + 1 - k.val + κ) * P := by
    have e : ∀ l, (if l < k then (-A l + if l = a then ((n : ℂ) + 1 - k.val + κ) * P else 0) else 0) = -(if l < k then A l else 0) + if l = a then ((n : ℂ) + 1 - k.val + κ) * P else 0 := by
      intro l
      by_cases hl : l < k
      · simp [hl]
      · have : l ≠ a := fun e => hl (e ▸ hak')
        simp [hl, this]
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq' Finset.univ a]
    simp
  rw [s6, ← s1, s2, s4, s3]
  linear_combination h2 - s5

end GeneralLinearForms.Proofs₂.JacquetRelationFirstStep
