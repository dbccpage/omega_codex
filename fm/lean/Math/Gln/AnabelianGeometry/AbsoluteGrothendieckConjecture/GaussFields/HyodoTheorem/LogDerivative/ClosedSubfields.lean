import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem gaussRationalFunctionField_subset_FF0 (S : gaussFieldSetting p CC) : (gaussRationalFunctionField S : Set CC) ⊆ S.FF0 := by
  rw [S.FF0_eq]; exact subset_closure

theorem C'_le_FF0 (S : gaussFieldSetting p CC) : (S.C' : Set CC) ⊆ S.FF0 :=
  fun _ ha => gaussRationalFunctionField_subset_FF0 S (Subfield.subset_closure (Or.inl ha))

theorem coe_FF0_subset_FF (S : gaussFieldSetting p CC) : (S.FF0 : Set CC) ⊆ S.FF := by
  rw [S.FF_eq]; exact fun a ha => Subfield.subset_closure (Or.inl ha)

theorem generator_x_mem_FF (S : gaussFieldSetting p CC) : S.x ∈ S.FF := by
  rw [S.FF_eq]; exact Subfield.subset_closure (Or.inr rfl)

theorem norm_x_le_one [IsUltrametricDist CC] (S : gaussFieldSetting p CC) : ‖S.x‖ ≤ 1 := by
  by_contra hx
  rw [not_le] at hx
  have hF := S.F_root
  rw [eval_eq_sum_range, Finset.sum_range_succ, S.F_monic.coeff_natDegree, one_mul] at hF
  set n := S.F.natDegree
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn] at hF; simp at hF
  have hlt : ‖∑ i ∈ Finset.range n, S.F.coeff i * S.x ^ i‖ < ‖S.x ^ n‖ := by
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖S.x‖ ^ (n - 1)) (by positivity) fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      have hi' : i ≤ n - 1 := by rw [Finset.mem_range] at hi; omega
      calc ‖S.F.coeff i‖ * ‖S.x‖ ^ i ≤ 1 * ‖S.x‖ ^ i :=
            mul_le_mul_of_nonneg_right (S.F_coeff i).2 (by positivity)
        _ = ‖S.x‖ ^ i := one_mul _
        _ ≤ ‖S.x‖ ^ (n - 1) := pow_le_pow_right₀ hx.le hi'
    · rw [norm_pow]
      exact pow_lt_pow_right₀ hx (by omega)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [hF, norm_zero, max_eq_right hlt.le, norm_pow] at this
  have hpos : 0 < ‖S.x‖ ^ n := by positivity
  linarith

theorem isAlgebraicOverSubfield_iff_isIntegral {K : Subfield CC} {s : CC} : isAlgebraicOverSubfield K s ↔ IsIntegral K s := by
  rw [← isAlgebraic_iff_isIntegral]
  constructor
  · rintro ⟨q, hq0, hqK, hqs⟩
    have hl : q ∈ Polynomial.lifts (algebraMap K CC) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨q.coeff n, hqK n⟩, rfl⟩
    obtain ⟨q', hq'⟩ := hl
    replace hq' : q'.map (algebraMap K CC) = q := hq'
    refine ⟨q', ?_, ?_⟩
    · rintro rfl; apply hq0; rw [← hq', Polynomial.map_zero]
    · rw [aeval_def, eval₂_eq_eval_map, hq', hqs]
  · rintro ⟨q', hq0, hqs⟩
    refine ⟨q'.map (algebraMap K CC), ?_, fun n => ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 hq0
    · rw [coeff_map]; exact (q'.coeff n).2
    · rw [eval_map, ← aeval_def, hqs]

theorem isAlgebraicOverSubfield_add {K : Subfield CC} {a b : CC} (ha : isAlgebraicOverSubfield K a) (hb : isAlgebraicOverSubfield K b) :
    isAlgebraicOverSubfield K (a + b) := by
  rw [isAlgebraicOverSubfield_iff_isIntegral] at *; exact ha.add hb

theorem isAlgebraicOverSubfield_mul {K : Subfield CC} {a b : CC} (ha : isAlgebraicOverSubfield K a) (hb : isAlgebraicOverSubfield K b) :
    isAlgebraicOverSubfield K (a * b) := by
  rw [isAlgebraicOverSubfield_iff_isIntegral] at *; exact ha.mul hb

theorem isAlgebraicOverSubfield_of_mem {K : Subfield CC} {c : CC} (hc : c ∈ K) : isAlgebraicOverSubfield K c := by
  rw [isAlgebraicOverSubfield_iff_isIntegral]
  exact isIntegral_algebraMap (R := K) (x := (⟨c, hc⟩ : K))

theorem gaussFieldSetting_isIntegral_generator (S : gaussFieldSetting p CC) : IsIntegral S.FF0 S.x := by
  have hl : S.F ∈ Polynomial.lifts (algebraMap S.FF0 CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨S.F.coeff n, (S.F_coeff n).1⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl S.F_monic
  exact ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, S.F_root]⟩

theorem coe_FF_eq_adjoin_x (S : gaussFieldSetting p CC) :
    (S.FF : Set CC) = (IntermediateField.adjoin S.FF0 {S.x} : Set CC) := by
  rw [S.FF_eq]
  change (Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) : Set CC) =
    ((IntermediateField.adjoin S.FF0 {S.x}).toSubfield : Set CC)
  rw [IntermediateField.adjoin_toSubfield]
  congr 3
  ext a
  constructor
  · intro ha; exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨b, rfl⟩; exact b.2

theorem exists_polynomial_eval_x_of_mem_FF (S : gaussFieldSetting p CC) :
    ∀ f ∈ S.FF, ∃ P : Polynomial CC, (∀ n, P.coeff n ∈ S.FF0) ∧ f = P.eval S.x := by
  intro f hf
  have hf' : f ∈ (IntermediateField.adjoin S.FF0 {S.x} : Set CC) := by
    rw [← coe_FF_eq_adjoin_x]; exact hf
  have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (gaussFieldSetting_isIntegral_generator S).isAlgebraic
  have hf2 : f ∈ Algebra.adjoin S.FF0 {S.x} := by
    rw [← hsub]; exact hf'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf2
  obtain ⟨P, hP⟩ := hf2
  refine ⟨P.map (algebraMap S.FF0 CC), fun n => ?_, ?_⟩
  · rw [coeff_map]; exact (P.coeff n).2
  · rw [eval_map, ← aeval_def]; exact hP.symm

theorem gaussFieldSetting_isClosed_baseField (S : gaussFieldSetting p CC) : IsClosed (S.FF0 : Set CC) := by
  rw [S.FF0_eq]; exact isClosed_closure

theorem isClosed_FF [CompleteSpace CC] (S : gaussFieldSetting p CC) : IsClosed (S.FF : Set CC) := by
  let _ : NontriviallyNormedField S.FF0 :=
    { (inferInstance : NormedField S.FF0) with
      non_trivial := ⟨(p : S.FF0)⁻¹, by
        change 1 < ‖(((p : S.FF0)⁻¹ : S.FF0) : CC)‖
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hc : ((p : S.FF0) : CC) = p := by simp
        rw [Subfield.coe_inv, hc, norm_inv, S.norm_p, inv_inv]
        exact hp1⟩ }
  have : CompleteSpace S.FF0 := (gaussFieldSetting_isClosed_baseField S).completeSpace_coe
  have : FiniteDimensional S.FF0 (IntermediateField.adjoin S.FF0 {S.x}) :=
    IntermediateField.adjoin.finiteDimensional (gaussFieldSetting_isIntegral_generator S)
  have := Submodule.closed_of_finiteDimensional (𝕜 := S.FF0) (E := CC)
    (IntermediateField.adjoin S.FF0 {S.x}).toSubalgebra.toSubmodule
  rw [coe_FF_eq_adjoin_x]
  exact this

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
