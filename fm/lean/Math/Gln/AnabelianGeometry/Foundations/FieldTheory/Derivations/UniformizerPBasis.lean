import Gln.AnabelianGeometry.Foundations.FieldTheory.ImperfectionDegree.Generator
import Gln.AnabelianGeometry.Foundations.FieldTheory.ImperfectionDegree.FiniteExtensionBound
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.Chart
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open MvA3.ImperfectionDegreePart01
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (p : ℕ) [hp : Fact p.Prime] [CharP ka p] [CharP K p]

omit [CharP K p] in
theorem exists_pow_char_eq (c : ka) : ∃ d : ka, d ^ p = c :=
  Finite.surjective_of_injective (frobenius ka p).injective c

theorem finiteDimensional_over_pthPowers (hK : B.IsFunField ka K) :
    FiniteDimensional (Pw (E := K) p) K ∧ Module.finrank (Pw (E := K) p) K ≤ p := by
  obtain ⟨hfg, ⟨x, -, hx⟩, -⟩ := hK
  have : Algebra.EssFiniteType ka K := IntermediateField.fg_top_iff.1 hfg
  have : Algebra.EssFiniteType (IntermediateField.adjoin ka {x}) K := Algebra.EssFiniteType.of_comp ka _ K
  have hf : Module.Finite (IntermediateField.adjoin ka {x}) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  set F := (IntermediateField.adjoin ka {x}).toSubfield with hF
  have : FiniteDimensional F K := hf
  have hxF : x ∈ F := IntermediateField.mem_adjoin_simple_self ka x
  have hb : ∀ a ∈ F, a ∈ IntermediateField.adjoin (Kp p F) ({x} : Set K) := by
    have : F ≤ (IntermediateField.adjoin (Kp p F) ({x} : Set K)).toSubfield := by
      conv_lhs => rw [hF, IntermediateField.adjoin_toSubfield]
      rw [Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | hy)
      · obtain ⟨d, rfl⟩ := exists_pow_char_eq p c
        have hm : algebraMap ka K (d ^ p) ∈ Kp p F :=
          ⟨⟨algebraMap ka K d, (IntermediateField.adjoin ka {x}).algebraMap_mem d⟩, by simp [frobenius_def]⟩
        exact (IntermediateField.adjoin (Kp p F) ({x} : Set K)).algebraMap_mem ⟨_, hm⟩
      · exact IntermediateField.subset_adjoin _ _ hy
    exact fun a ha => this ha
  exact ⟨MvA3.PthPowerFieldGenerator.fd p F x hxF hb, MvA3.RankUpperBound.rk_le p F x hxF hb⟩

omit [CharP ka p] [CharP K p] in
theorem valuation_term_le_valuation_sum_pBasis (hK : B.IsFunField ka K) {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (b : Fin p → K) (j : Fin p) :
    V.1.valuation (b j ^ p * t ^ (j : ℕ)) ≤ V.1.valuation (∑ i, b i ^ p * t ^ (i : ℕ)) := by
  have g0 := IsCompactTestForm.unif_pos ht
  have hinj := (zpow_right_strictAnti₀ g0 ht.1).injective
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin p => V.1.valuation (b i ^ p * t ^ (i : ℕ))) ⟨j, Finset.mem_univ j⟩
  refine (hm j (Finset.mem_univ j)).trans ?_
  by_cases h0 : V.1.valuation (b m ^ p * t ^ (m : ℕ)) = 0
  · rw [h0]; exact zero_le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), Valuation.map_add_eq_of_lt_left]
  refine Valuation.map_sum_lt _ h0 fun i hi => lt_of_le_of_ne (hm i (Finset.mem_univ i)) fun heq => ?_
  have hij : i ≠ m := (Finset.mem_erase.1 hi).1
  have hbi : b i ≠ 0 := fun h => h0 (by rw [← heq, h, zero_pow hp.out.ne_zero, zero_mul, map_zero])
  have hbj : b m ≠ 0 := fun h => h0 (by rw [h, zero_pow hp.out.ne_zero, zero_mul, map_zero])
  obtain ⟨mi, hmi⟩ := IsCompactTestForm.ord hK ht hbi
  obtain ⟨mj, hmj⟩ := IsCompactTestForm.ord hK ht hbj
  simp only [map_mul, map_pow, hmi, hmj] at heq
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ g0.ne'] at heq
  have h2 := hinj heq
  have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
  have hj' : ((m : ℕ) : ℤ) < p := by exact_mod_cast m.2
  have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
  have hj0 : (0 : ℤ) ≤ ((m : ℕ) : ℤ) := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  rcases lt_trichotomy mi mj with h | h | h
  · nlinarith [mul_le_mul_of_nonneg_right (show mi + 1 ≤ mj by omega) hp0]
  · subst h
    exact hij (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℤ) = ((m : ℕ) : ℤ))))
  · nlinarith [mul_le_mul_of_nonneg_right (show mj + 1 ≤ mi by omega) hp0]

omit [CharP ka p] [CharP K p] in
theorem coeff_mem_of_sum_pBasis_mem (hK : B.IsFunField ka K) {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (b : Fin p → K)
    (h : ∑ i, b i ^ p * t ^ (i : ℕ) ∈ V.1) (j : Fin p) : b j ∈ V.1 := by
  have g0 := IsCompactTestForm.unif_pos ht
  have h1 := (valuation_term_le_valuation_sum_pBasis p hK ht b j).trans ((V.1.valuation_le_one_iff _).2 h)
  by_cases hb : b j = 0
  · rw [hb]; exact zero_mem _
  obtain ⟨m, hm⟩ := IsCompactTestForm.ord hK ht hb
  simp only [map_mul, map_pow, hm] at h1
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ g0.ne'] at h1
  rw [← V.1.valuation_le_one_iff, hm]
  rw [zpow_le_one_iff_right_of_lt_one₀ g0 ht.1] at h1 ⊢
  have hj' : ((j : ℕ) : ℤ) < p := by exact_mod_cast j.2
  have hp0 : (0 : ℤ) ≤ p := by positivity
  by_contra hn
  nlinarith [mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) hp0]

omit [CharP ka p] [CharP K p] in
theorem coeff_eq_zero_of_sum_pBasis_eq_zero (hK : B.IsFunField ka K) {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (b : Fin p → K)
    (h : ∑ i, b i ^ p * t ^ (i : ℕ) = 0) (j : Fin p) : b j = 0 := by
  have g0 := IsCompactTestForm.unif_pos ht
  have h1 := valuation_term_le_valuation_sum_pBasis p hK ht b j
  rw [h, map_zero, le_zero_iff, map_mul, map_pow, map_pow] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · simpa using pow_eq_zero_iff hp.out.ne_zero |>.1 h2
  · exact absurd h2 (pow_pos g0 _).ne'

theorem existsUnique_pBasis_of_isUnif (hK : B.IsFunField ka K) {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (x : K) :
    ∃! b : Fin p → K, x = ∑ i, b i ^ p * t ^ (i : ℕ) := by
  obtain ⟨hf, hr⟩ := finiteDimensional_over_pthPowers p hK
  have hli : LinearIndependent (Pw (E := K) p) (fun i : Fin p => t ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose b hb using fun i => (g i).2
    have := coeff_eq_zero_of_sum_pBasis_eq_zero p hK ht b (by
      rw [← hg]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← frobenius_def, hb]; rfl) i
    apply Subtype.ext
    rw [← hb, this]; simp
  have hc := hli.fintype_card_le_finrank
  have hs := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin] at hc ⊢; omega)
  have hx : x ∈ Submodule.span (Pw (E := K) p) (Set.range fun i : Fin p => t ^ (i : ℕ)) := by rw [hs]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  choose b hb using fun i => (g i).2
  have e : x = ∑ i, b i ^ p * t ^ (i : ℕ) := by
    rw [← hg]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← frobenius_def (p := p), hb]; rfl
  refine ⟨b, e, fun c hc => funext fun i => sub_eq_zero.1 ?_⟩
  refine coeff_eq_zero_of_sum_pBasis_eq_zero p hK ht (fun i => c i - b i) ?_ i
  simp only [sub_pow_char, sub_mul, Finset.sum_sub_distrib]
  rw [← hc, ← e, sub_self]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
