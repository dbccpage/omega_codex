import Gln.ArtinConjecture.AllFieldsProofs.Operators.CompactSubgroupConjugation.StableLattice
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
open Matrix WithZero IsDedekindDomain HeightOneSpectrum

namespace ArtinAllFieldsProofs.CompactConjugateIntegral
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.Cx.HeckeOperators

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

theorem bound_at (v : Pl K) {J : Subgroup (GA K M)} (cpt : IsCompact (J : Set (GA K M))) :
    ∃ a : v.adicCompletionIntegers K, a ≠ 0 ∧ ∀ g ∈ J, ∀ i j, (a : v.adicCompletion K) * (evG v g).val i j ∈ v.adicCompletionIntegers K := by
  set t : v.adicCompletion K := (((completionValuationRing v).π : (v.adicCompletion K)ˣ) : v.adicCompletion K)⁻¹ with ht
  have vt : Valued.v t = exp (-1 : ℤ) := by
    rw [ht, map_inv₀, ← valuationRing_valuation, (completionValuationRing v).unif, WithZero.exp_neg]
  have t0 : t ≠ 0 := by simp [ht]
  have vtn : ∀ n : ℕ, Valued.v (t ^ n) = exp (-(n : ℤ)) := fun n => by
    rw [map_pow, vt, ← WithZero.exp_nsmul]; congr 1; simp
  have key : ∀ (n : ℕ) (x : v.adicCompletion K), Valued.v (t ^ n * x) ≤ 1 ↔ Valued.v x ≤ exp (n : ℤ) := by
    intro n x
    rw [map_mul, vtn]
    constructor
    · intro h
      have := mul_le_mul' (le_refl (exp (n : ℤ))) h
      rwa [← mul_assoc, ← exp_add, show (n : ℤ) + -(n : ℤ) = 0 by ring, exp_zero, one_mul, mul_one] at this
    · intro h
      have := mul_le_mul' (le_refl (exp (-(n : ℤ)))) h
      rwa [← exp_add, show -(n : ℤ) + (n : ℤ) = 0 by ring, exp_zero] at this
  have op : ∀ n : ℕ, IsOpen {g : GA K M | ∀ i j, Valued.v (t ^ n * (evG v g).val i j) ≤ 1} := by
    intro n
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact (Valued.isOpen_integer (v.adicCompletion K)).preimage
      (continuous_const.mul ((Units.continuous_val.comp (continuous_evalGL v)).matrix_elem i j))
  have cov : (J : Set (GA K M)) ⊆ ⋃ n : ℕ, {g : GA K M | ∀ i j, Valued.v (t ^ n * (evG v g).val i j) ≤ 1} := by
    intro g _
    have : ∀ x : v.adicCompletion K, ∃ n : ℕ, Valued.v x ≤ exp (n : ℤ) := by
      intro x
      rcases eq_or_ne (Valued.v x) 0 with h | h
      · exact ⟨0, by rw [h]; exact zero_le⟩
      · refine ⟨(log (Valued.v x)).toNat, ?_⟩
        nth_rewrite 1 [← exp_log h]
        rw [exp_le_exp]
        omega
    choose f hf using fun ij : Fin M × Fin M => this ((evG v g).val ij.1 ij.2)
    refine Set.mem_iUnion.2 ⟨Finset.univ.sup f, fun i j => (key _ _).2 ((hf (i, j)).trans ?_)⟩
    rw [exp_le_exp]
    exact_mod_cast Finset.le_sup (f := f) (Finset.mem_univ (i, j))
  obtain ⟨n, hn⟩ := cpt.elim_directed_cover _ op cov (Monotone.directed_le fun a b h g hg i j =>
    (key _ _).2 (((key _ _).1 (hg i j)).trans (exp_le_exp.2 (by exact_mod_cast h))))
  refine ⟨⟨t ^ n, (mem_adicCompletionIntegers _ _ _).2 (by rw [vtn, ← exp_zero, exp_le_exp]; omega)⟩, ?_, fun g m i j => ?_⟩
  · intro h0
    exact pow_ne_zero n t0 (congrArg Subtype.val h0)
  · exact (mem_adicCompletionIntegers _ _ _).2 (hn m i j)

theorem exists_conj_int {T : Set (Pl K)} (fin : T.Finite) {J : Subgroup (GA K M)} (cpt : IsCompact (J : Set (GA K M)))
    (at_ : ∀ j ∈ J, part T j = j) : ∃ c : GA K M, part T c = c ∧ ∀ j ∈ J, c⁻¹ * j * c ∈ cong 1 K M := by
  have loc : ∀ v : Pl K, ∃ cv : GL (Fin M) (v.adicCompletion K), ∀ j ∈ J, cv⁻¹ * evG v j * cv ∈ (completionValuationRing v).K M := by
    intro v
    obtain ⟨a, a0, bd⟩ := bound_at v cpt
    obtain ⟨cv, hcv⟩ := exists_conj (v.adicCompletionIntegers K) (J.map (evG v)) a a0 (by
      rintro _ ⟨g, m, rfl⟩ i j; exact bd g m i j)
    refine ⟨cv, fun j m => Dvr.mem_K'.2 ⟨fun i k => ?_, fun i k => ?_⟩⟩
    · rw [valuationRing_valuation]; exact (mem_adicCompletionIntegers _ _ _).1 (hcv _ ⟨j, m, rfl⟩ i k)
    · rw [valuationRing_valuation]
      have : (cv⁻¹ * evG v j * cv)⁻¹ = cv⁻¹ * evG v j⁻¹ * cv := by rw [map_inv]; group
      rw [this]
      exact (mem_adicCompletionIntegers _ _ _).1 (hcv _ ⟨j⁻¹, J.inv_mem m, rfl⟩ i k)
  choose cv hcv using loc
  have glue : ∀ s : Finset (Pl K), ∃ c : GA K M, (∀ v ∈ s, evG v c = cv v) ∧ ∀ w ∉ s, evG w c = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, fun w _ => map_one _⟩
    | insert v s hv ih =>
      obtain ⟨c, h1, h2⟩ := ih
      refine ⟨c * put v (cv v), fun w hw => ?_, fun w hw => ?_⟩
      · rcases Finset.mem_insert.1 hw with rfl | hw'
        · rw [map_mul, h2 _ hv, evG_put_self, one_mul]
        · rw [map_mul, h1 w hw', evG_put_of_ne (by rintro rfl; exact hv hw'), mul_one]
      · rw [Finset.mem_insert, not_or] at hw
        rw [map_mul, h2 w hw.2, evG_put_of_ne hw.1, mul_one]
  obtain ⟨c, h1, h2⟩ := glue fin.toFinset
  refine ⟨c, ga_ext fun w => ?_, fun j m => mem_one.2 fun w => ?_⟩
  · rw [evalGL_part]; split_ifs with h
    · rfl
    · exact (h2 w (by simpa using h)).symm
  · rw [map_mul, map_mul, map_inv]
    by_cases h : w ∈ T
    · rw [h1 w (by simpa using h)]; exact hcv w j m
    · rw [h2 w (by simpa using h), ← at_ j m, evalGL_part, if_neg h]; simp

end ArtinAllFieldsProofs.CompactConjugateIntegral
