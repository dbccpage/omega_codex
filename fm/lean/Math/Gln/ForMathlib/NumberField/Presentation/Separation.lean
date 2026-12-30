import Gln.ForMathlib.NumberField.Discriminant.Different
import Gln.ForMathlib.NumberField.Presentation.ShortPolynomial
import Gln.ForMathlib.Polynomial.Multivariate.Taylor
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Finset MvPolynomial

noncomputable section

variable {F : Type} [Field F] [NumberField F]

namespace WittVanishing.IntegerVarPolynomial

variable {A : Type} [CommRing A] [Algebra A F] {S : Finset (𝓞 F)} {Y : ℝ} {j k n : ℕ}
  {P E : IntegerVarPolynomial F} (L : F →ₗ[ℚ] F)

def mapCoeff : IntegerVarPolynomial F →ₗ[ℚ] IntegerVarPolynomial F := AddMonoidHom.toRatLinearMap <|
  .mk' (AddMonoidAlgebra.map L.toAddMonoidHom) (AddMonoidAlgebra.map_add _)

@[simp] theorem coeff_mapCoeff (P : IntegerVarPolynomial F) (m) :
    (mapCoeff L P).coeff m = L (P.coeff m) := rfl

theorem support_mapCoeff_subset (P : IntegerVarPolynomial F) :
    (mapCoeff L P).support ⊆ P.support := by
  intro m
  contrapose
  simp +contextual

theorem mapCoeff_mem {B : Type} [CommRing B] [Algebra B F] (hP : P ∈ ofDegreeLE A S k)
    (mem : ∀ z : A, ∃ c, algebraMap B F c = L (algebraMap A F z)) : mapCoeff L
      P ∈ ofDegreeLE B S k :=
  have ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  mem_ofDegreeLE.2 ⟨(support_mapCoeff_subset L P).trans subset,
    fun m => (coeffs m).elim fun z hz => by simpa [← hz] using mem z⟩

theorem norm_mapCoeff_le {c : ℝ} (le : ∀ z, house (L z) ≤ c * house z)
    (P : IntegerVarPolynomial F) :
    houseNorm (mapCoeff L P) ≤ c * houseNorm P :=
  calc houseNorm (mapCoeff L P) = ∑ m ∈ P.support, house (L (P.coeff m)) * houseWeight m :=
        sum_subset (support_mapCoeff_subset L P) (by simp +contextual)
    _ ≤ ∑ m ∈ P.support, c * house (P.coeff m) * houseWeight m := by
        gcongr with m
        exacts [zero_le_one.trans (one_le_houseWeight m), le _]
    _ = c * houseNorm P := by simp only [norm_apply, mul_sum, mul_assoc]

abbrev trace : IntegerVarPolynomial F →ₗ[ℚ] IntegerVarPolynomial F :=
  mapCoeff (Algebra.linearMap ℚ F ∘ₗ Algebra.trace ℚ F)

theorem trace_mem (hP : P ∈ ofDegreeLE A S k) : trace P ∈ ofDegreeLE ℚ S k :=
  mapCoeff_mem _ hP fun _ => ⟨_, rfl⟩

theorem trace_mem_ofDegreeLE_int (hP : P ∈ ofDegreeLE (𝓞 F) S k) : trace P ∈ ofDegreeLE ℤ S k :=
  mapCoeff_mem _ hP fun z => ⟨Algebra.trace ℤ _ z, by simp [← Algebra.coe_trace_int]⟩

theorem houseNorm_trace_le (P : IntegerVarPolynomial F) :
    houseNorm (trace P) ≤ finrank ℚ F * houseNorm P :=
  norm_mapCoeff_le _ (fun z => house_le_iff_forall_embedding.2 fun _ => by
    simpa using abs_trace_le_finrank_mul_house z) P

theorem IsShort.trace (h : IsShort (𝓞 F) S Y k P) (large : BoundsDegreeDiscr F Y) :
    IsShort ℤ S Y (k + 1) (trace P) :=
  have := large.one_le
  ⟨ofDegreeLE_mono k.le_succ subset_rfl (trace_mem_ofDegreeLE_int h.mem),
    by grw [houseNorm_trace_le, large.finrank_le, h.norm_le, pow_succ']⟩

theorem trace_mul (hP : P ∈ ofDegreeLE ℚ S k) (Q : IntegerVarPolynomial F) :
    trace (P * Q) = P * trace Q := by
  classical
  choose q hq using (mem_ofDegreeLE.1 hP).2
  ext m
  simp [coeff_mul, ← hq, ← Rat.smul_def]

abbrev vanishingIdealAt : Ideal (IntegerVarPolynomial F) := RingHom.ker value

omit [NumberField F] in
theorem mem_vanishingIdealAt_pow :
    P ∈ vanishingIdealAt ^ n ↔ taylor (↑) P ∈ idealOfVars _ F ^ n :=
  mem_ker_eval_pow_iff

def SeparatesConjugates (E : IntegerVarPolynomial F) : Prop :=
  Pairwise fun σ τ => conjValue σ τ E = 0

theorem SeparatesConjugates.trace_mul_pow_sub_mem_vanishingIdeal_pow (h : SeparatesConjugates E)
    (n : ℕ) (P : IntegerVarPolynomial F) :
    trace (P * E ^ n) - P * E ^ n ∈ vanishingIdealAt ^ n := by
  classical
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have others (Q : IntegerVarPolynomial F) : map σ (trace Q - Q) = ∑ τ ∈ univ.erase σ, map τ Q := by
    ext
    simp [coeff_map, ratCast_trace_eq_sum]
  have mem : map σ (trace (P * E ^ n) - P * E ^ n) ∈ RingHom.ker (eval (σ ∘ (↑))) ^ n := by
    simp only [others, map_mul, map_pow]
    refine sum_mem fun τ hτ => Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ?_ n)
    exact (eval_map ..).trans (h (ne_of_mem_erase hτ).symm)
  simpa only [mem_vanishingIdealAt_pow, mem_pow_idealOfVars_iff', map_mem_ker_eval_pow_iff,
    map_eq_zero] using mem

theorem SeparatesConjugates.value_trace_smul_pow (h : SeparatesConjugates E) (hn : 0 < n)
    (q : 𝓞 F) : value (trace (q • E ^ n)) = value E ^ n * q := by
  simpa [smul_def, sub_eq_zero, mul_comm] using
    Ideal.pow_le_self hn.ne' (h.trace_mul_pow_sub_mem_vanishingIdeal_pow n (C (q : F)))

theorem SeparatesConjugates.trace_hermite_interpolation (h : SeparatesConjugates E)
    (value_eq : value E = 1) {i : ℕ} (hP : P ∈ vanishingIdealAt ^ i) (hn : n = i + j) :
    trace (P * (1 - (1 - E ^ n) ^ j)) - P ∈ vanishingIdealAt ^ n := by
  set R := P * (1 - (1 - E ^ n) ^ j)
  obtain ⟨Q, factor⟩ : E ^ n ∣ R := by
    simpa using (one_sub_dvd_one_sub_pow (1 - E ^ n) j).mul_left P
  have trace_error : trace R - R ∈ vanishingIdealAt ^ n := by
    simpa only [factor, mul_comm] using h.trace_mul_pow_sub_mem_vanishingIdeal_pow n Q
  have zero : 1 - E ^ n ∈ vanishingIdealAt := by simp [value_eq]
  have product_error : P - R ∈ vanishingIdealAt ^ n := by
    simpa [R, mul_sub, hn, pow_add] using Ideal.mul_mem_mul hP (Ideal.pow_mem_pow zero j)
  simpa using sub_mem trace_error product_error

theorem separatesConjugates_of_sum_eq (eq : ∀ (σ : F →+* ℂ) x, ∑ τ, conjValue τ σ E * τ x = σ x) :
    SeparatesConjugates E ∧ value E = 1 := by
  classical
  have independent : LinearIndependent ℂ fun τ : F →+* ℂ => ⇑τ :=
    (linearIndependent_monoidHom F ℂ).comp _ RingHom.toMonoidHom_injective
  have unit (σ) : ∀ τ, conjValue τ σ E = if σ = τ then 1 else 0 :=
    Fintype.linearIndependent_iffₛ.1 independent _ _ (by simp [funext_iff, eq])
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  exact ⟨fun σ τ ne => by simp [unit, ne.symm], σ.injective (by simp [← conjValue_self, unit])⟩

variable (F) in
theorem exists_separatesConjugates_mem_coeffsIn_inverseDifferent :
    ∃ E ∈ coeffsIn (𝓞 F) (inverseDifferent F), SeparatesConjugates E ∧ value E = 1 := by
  classical
  let E : IntegerVarPolynomial F :=
    ∑ i, C ((integralBasis F).traceDual i) * X (RingOfIntegers.basis F i)
  have diagonal (σ τ : F →+* ℂ) : conjValue τ σ E = if τ = σ then 1 else 0 := by
    simpa [E, conjValue, mul_comm, DFunLike.ext_iff] using
      (integralBasis F).sum_apply_mul_apply_traceDual τ.toRatAlgHom σ.toRatAlgHom
  refine ⟨E, sum_mem fun i _ => ?_, separatesConjugates_of_sum_eq (by simp [diagonal])⟩
  simp [integralBasis, traceDual_mem_inverseDifferent]

end WittVanishing.IntegerVarPolynomial
