import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.EmbeddingData

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d) [CharZero K]

instance instCharZeroGaussCompletion : CharZero (GaussCompletion K d) :=
  (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance

variable (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]

def ho_j : HH →+* CC := by
  letI := B.ι.toAlgebra
  haveI : Algebra.IsAlgebraic (GaussCompletion K d) HH := Algebra.IsAlgebraic.of_finite _ HH
  haveI : Module.IsTorsionFree (GaussCompletion K d) CC := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree (GaussCompletion K d) HH := DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift : HH →ₐ[GaussCompletion K d] CC).toRingHom

theorem ho_j_alg (f : GaussCompletion K d) : ho_j B HH (algebraMap (GaussCompletion K d) HH f) = B.ι f := by
  letI := B.ι.toAlgebra
  haveI : Algebra.IsAlgebraic (GaussCompletion K d) HH := Algebra.IsAlgebraic.of_finite _ HH
  haveI : Module.IsTorsionFree (GaussCompletion K d) CC := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree (GaussCompletion K d) HH := DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift : HH →ₐ[GaussCompletion K d] CC).commutes f

theorem extension_embedding_comp_algebraMap : (ho_j B HH).comp (algebraMap (GaussCompletion K d) HH) = B.ι :=
  RingHom.ext fun f => ho_j_alg B HH f

theorem ho_prim : ∃ α : HH, IntermediateField.adjoin (GaussCompletion K d) {α} = ⊤ := by
  haveI : Algebra.IsAlgebraic (GaussCompletion K d) HH := Algebra.IsAlgebraic.of_finite _ HH
  haveI : Algebra.IsSeparable (GaussCompletion K d) HH := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Field.exists_primitive_element (GaussCompletion K d) HH

def ho_α : HH := Classical.choose (ho_prim (K := K) (d := d) HH)

theorem ho_α_spec : IntermediateField.adjoin (GaussCompletion K d) {ho_α (K := K) (d := d) HH} = ⊤ :=
  Classical.choose_spec (ho_prim (K := K) (d := d) HH)

theorem ho_Nex : ∃ N : ℕ, ((p : ℝ)⁻¹) ^ N < 1 / (‖ho_j B HH (ho_α (K := K) (d := d) HH)‖ + 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact exists_pow_lt_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)

def ho_N : ℕ := Classical.choose (ho_Nex B HH)

def ho_x : CC := ((p : ℕ) : CC) ^ ho_N B HH * ho_j B HH (ho_α (K := K) (d := d) HH)

theorem ho_x_eq : ho_x B HH = ho_j B HH (((p : ℕ) : HH) ^ ho_N B HH * ho_α (K := K) (d := d) HH) := by
  rw [ho_x, map_mul, map_pow, map_natCast]

theorem ho_x_norm : ‖ho_x B HH‖ ≤ 1 := by
  have h := Classical.choose_spec (ho_Nex B HH)
  set a := ‖ho_j B HH (ho_α (K := K) (d := d) HH)‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  rw [ho_x, norm_mul, norm_pow, B.S0.norm_p, ← ha]
  have h1 : ((p : ℝ)⁻¹) ^ ho_N B HH * (a + 1) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at h
    exact h
  nlinarith [pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p : (0 : ℝ) ≤ p)) (ho_N B HH)]

theorem generator_isAlgebraicOverSubfield_base : isAlgebraicOverSubfield (ho_H0 B) (ho_x B HH) := by
  set a := ((p : ℕ) : HH) ^ ho_N B HH * ho_α (K := K) (d := d) HH
  have hint : IsIntegral (GaussCompletion K d) a := Algebra.IsIntegral.isIntegral a
  refine ⟨(minpoly (GaussCompletion K d) a).map B.ι, ?_, fun n => ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff B.ι.injective).2 (minpoly.ne_zero hint)
  · rw [Polynomial.coeff_map]
    exact ⟨_, rfl⟩
  · rw [ho_x_eq, Polynomial.eval_map, ← extension_embedding_comp_algebraMap B HH, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero]

theorem ho_x_alg : isAlgebraicOverSubfield B.S0.FF0 (ho_x B HH) := by
  obtain ⟨q, hq0, hq, hqx⟩ := generator_isAlgebraicOverSubfield_base B HH
  exact ⟨q, hq0, fun n => ho_H0_le B (hq n), hqx⟩

def ho_S : gaussFieldSetting p CC := settingWithGenerator B.S0 B.hx0 (ho_x B HH) (ho_x_alg B HH) (ho_x_norm B HH)

def baseAdjoinGenerator : Subfield CC := Subfield.closure ((ho_H0 B : Set CC) ∪ {ho_x B HH})

def ho_A (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (hK : ∀ z : ℂ_[p], z ∈ fixSet U ↔ ∃ c : K, iK c = z) : GaussFieldArithmeticForm (ho_S B HH) where
  io := B.io
  io_norm := B.io_norm
  memIffMemRangeEmbedding := B.gaussEmbeddingRange
  U := U
  U_open := hU
  H0 := ho_H0 B
  H0_eq := ho_H0_eq B U hK
  x_alg := generator_isAlgebraicOverSubfield_base B HH
  H := baseAdjoinGenerator B HH
  H_eq := rfl
  H_le := Subfield.closure_mono (Set.union_subset_union_left _ (ho_H0_le B))

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
