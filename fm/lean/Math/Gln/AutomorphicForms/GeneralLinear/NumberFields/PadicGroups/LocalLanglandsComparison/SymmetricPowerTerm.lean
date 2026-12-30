import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopeDecomposition

open Polynomial Matrix

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (SU2)
open WeilDeligneTheory (Mat)
open TotallyRealAndCMFunctoriality (symPowerMatrix)
open GeneralLinearForms.Local (CompletionLanglandsSubgroup)
open GeneralLinearForms.LocalBijection
open GeneralLinearForms.Cuspidal (Eff)
open GeneralLinearForms.Deligne (Weil)
open GaussianFoundations.Lie (S3)

namespace Term
theorem expand (a b c d : ℂ) {j k : ℕ} (h : j ≤ k) (u v : ℂ[X]) : (C a * u + C c * v) ^ (k - j) * (C b * u + C d * v) ^ j =
    ∑ i : Fin (k + 1), u ^ (k - i) * v ^ (i : ℕ) * C (((C a + C c * X) ^ (k - j) * (C b + C d * X) ^ j).coeff i) := by
  have l (a c : ℂ) : (MvPolynomial.C a * .X 1 + .C c * .X 0 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_C_mul_X ..).add (MvPolynomial.isHomogeneous_C_mul_X ..)
  have e := ((l a c).pow (k - j)).mul ((l b d).pow j)
  rw [one_mul, one_mul, Nat.sub_add_cancel h] at e
  have := congrArg (MvPolynomial.aeval ![v, u]) (homogenize_eq_of_isHomogeneous (p := (C a + C c * X) ^ (k - j) * (C b + C d * X) ^ j) e (by simp))
  rw [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, map_sum] at this
  refine .trans (by simp) (this.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rw [Fin.prod_univ_two, mul_comm, mul_comm (u ^ _)]
  simp

noncomputable def sym (k : ℕ) : Mat 2 ℂ →* Mat (k + 1) ℂ where
  toFun := symPowerMatrix k
  map_one' := by ext i j; simp [symPowerMatrix, coeff_X_pow, one_apply, Fin.ext_iff]
  map_mul' g h := by
    ext i j
    have := congrArg (coeff · i) (expand (h 0 0) (h 0 1) (h 1 0) (h 1 1) j.is_le (C (g 0 0) + C (g 1 0) * X) (C (g 0 1) + C (g 1 1) * X))
    simp only [finsetSum_coeff, coeff_mul_C] at this
    refine .trans ?_ this
    simp only [symPowerMatrix, of_apply, mul_apply, Fin.sum_univ_two, C_add, C_mul]
    congr 3 <;> ring

theorem continuous_sym (k : ℕ) : Continuous (sym k) := by
  have m {f g : Mat 2 ℂ → ℂ[X]} (a : ∀ i, Continuous fun x => (f x).coeff i) (b : ∀ i, Continuous fun x => (g x).coeff i) i : Continuous fun x => (f x * g x).coeff i := by
    simp only [coeff_mul]; fun_prop
  have l (j : Fin 2) (n : ℕ) : ∀ i, Continuous fun x : Mat 2 ℂ => ((C (x 0 j) + C (x 1 j) * X) ^ n).coeff i := by
    induction n with
    | zero => exact fun i => by simpa only [pow_zero] using continuous_const
    | succ n h =>
      simp only [pow_succ]
      refine m h fun i => ?_
      simp only [coeff_add, coeff_C_mul, coeff_C]
      split_ifs <;> fun_prop
  exact continuous_matrix fun i j => m (l 0 _) (l 1 _) i

theorem eff_of_bdd {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {n : ℕ} (ρ : Γ →* Mat n ℂ) (c : Continuous ρ) (b : ∀ i j, ∃ C, ∀ g, ‖ρ g i j‖ ≤ C) :
    Eff fun g => (ρ g).trace := by
  choose C hC using b
  have := ParameterSlopeDecomposition.isChar_of_bounded (V := Fin n → ℂ) ((toLinAlgEquiv' (R := ℂ) (n := Fin n) : Mat n ℂ →* _).comp ρ) (fun x l => l.continuous_of_finiteDimensional.comp (c.matrix_mulVec continuous_const)) fun x l =>
    ⟨∑ i, (∑ j, C i j * ‖x j‖) * ‖l fun j => if i = j then 1 else 0‖, fun g => by
      show ‖l fun i => ∑ j, ρ g i j * x j‖ ≤ _
      rw [LinearMap.pi_apply_eq_sum_univ]
      refine norm_sum_le_of_le _ fun i _ => (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right (norm_sum_le_of_le _ fun j _ => ?_) (norm_nonneg _))
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hC ..) (norm_nonneg _))⟩
  exact this.imp fun _ h => h.of_eq rfl fun g => trace_toLin'_eq _

theorem eff_sym (k : ℕ) : Eff fun c : S3 => (symPowerMatrix k (S3.equivSU2 c).val).trace := by
  have c : Continuous fun c : S3 => sym k (S3.equivSU2 c).val := (continuous_sym k).comp (continuous_subtype_val.comp S3.equivSU2.continuous)
  refine eff_of_bdd ⟨⟨fun c : S3 => sym k (S3.equivSU2 c).val, by simp⟩, by simp⟩ c fun i j => ?_
  obtain ⟨C, h⟩ := (isCompact_range (c.matrix_elem i j)).isBounded.exists_norm_le
  exact ⟨C, fun g => h _ ⟨g, rfl⟩⟩

theorem trace_one (k : ℕ) : (symPowerMatrix k 1).trace = k + 1 := by
  rw [show symPowerMatrix k 1 = 1 from (sym k).map_one]; simp
end Term
open Term

theorem s_term : St_term := fun W x => by
  refine ⟨fun φ => ?_, fun p i hi a => ?_⟩
  · rw [character, SymmetricPowerDeduction.Loc.parameterDim, Nat.cast_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    obtain ⟨n, ρ, -, -, -, h⟩ := a.1.1.2
    have d := LocalCoefficients.wlf.weil.mul x 1 (one_mem _) 1 (one_mem _)
    rw [one_mul, left_eq_add] at d
    have e : a.1.1.1 1 = n := by rw [h, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dite_eq_left (one_mem _)]; exact (congrArg _ ρ.map_one).trans (by simp)
    show _ * _ * (symPowerMatrix _ 1).trace = ((⌊(a.1.1.1 1).re⌋₊ * (a.1.2 + 1) : ℕ) : ℂ)
    simp [e, WeilDeligneTheory.nrm, d, trace_one]
  obtain ⟨-, e, ov, -, ct⟩ := W x p i hi
  obtain ⟨n, ρ, s, ⟨n0, -⟩, ⟨C, b⟩, h⟩ := a.1.2
  let w : CompletionLanglandsSubgroup (emb x i) →* Weil (emb x i) := ⟨⟨toWeil, rfl⟩, fun _ _ => rfl⟩
  have A := eff_of_bdd (ρ.comp ((e : _ →* x.W).comp w)) ((ct n ρ s).comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)) fun i j => ⟨C, fun g => b ..⟩
  obtain ⟨_, B⟩ := eff_sym a.2
  obtain ⟨d, D⟩ := A.mul ⟨_, B.comp ((MonoidHom.snd ..).comp (CompletionLanglandsSubgroup (emb x i)).subtype) (continuous_snd.comp continuous_subtype_val)⟩
  refine ⟨_, ⟨d, D.star⟩, fun z => ?_, fun g σ o => ?_⟩
  · have := congrFun z 1
    simp [trace_one, n0.ne'] at this
    exact Nat.cast_add_one_ne_zero _ this
  · obtain rfl := (ov (toWeil g) σ).1 o
    have : a.1.1 (e (toWeil g)) = (ρ (e (toWeil g))).trace := by rw [h]; exact dite_eq_left (e (toWeil g)).2
    rw [Pi.star_apply, D.map_inv]
    refine (star_star _).trans (.trans ?_ (Multiset.sum_singleton _).symm)
    simp [WeilDeligneTheory.nrm, this]
    exact .inl rfl

end GeneralLinearForms.LocalLanglandsComparisonSteps
