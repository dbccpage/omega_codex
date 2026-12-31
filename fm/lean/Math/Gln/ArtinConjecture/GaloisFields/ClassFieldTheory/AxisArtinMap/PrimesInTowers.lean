import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.LocalStatements
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)

theorem norm_le_one_of_integral {L : Type} [NormedField L] [IsUltrametricDist L] (x : L)
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hx
  by_contra h
  push Not at h
  have h1 : (1:ℝ) ≤ ‖x‖ := h.le
  set n := f.natDegree with harderNarasimhan_def
  have hn : n ≠ 0 := by
    intro h0
    rw [harderNarasimhan_def, hm.natDegree_eq_zero] at h0
    simp [h0] at hf
  have key : x ^ n = -∑ i ∈ Finset.range n, (f.coeff i : L) * x ^ i := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← harderNarasimhan_def, hm.coeff_natDegree] at hf
    simp only [eq_intCast, Int.cast_one, one_mul] at hf
    linear_combination hf
  have hb : ‖∑ i ∈ Finset.range n, (f.coeff i : L) * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by simp at hi; omega
    calc ‖(f.coeff i : L)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
          mul_le_mul (IsUltrametricDist.norm_intCast_le_one L _) (pow_le_pow_right₀ h1 hi')
            (by positivity) zero_le_one
      _ = _ := one_mul _
  have e1 : ‖x‖ ^ n ≤ ‖x‖ ^ (n - 1) := by rw [← norm_pow, key, norm_neg]; exact hb
  have e2 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ h (by omega)
  linarith

theorem ind_le_one {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (x : Zb) : ‖j x‖ ≤ 1 :=
  norm_le_one_of_integral _ ((NumberField.RingOfIntegers.isIntegral_coe x).map j.toIntAlgHom)

theorem ind_prime {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {P : Ideal Zb} (h : Ind j P) : P.IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
  · have := (h 1).1 (ht ▸ Submodule.mem_top)
    simp at this
  · have := (h (x * y)).1 hxy
    have e : ((x * y : Zb) : Qb) = (x : Qb) * y := rfl
    rw [e, map_mul, norm_mul] at this
    by_contra hc
    push Not at hc
    have a := (not_congr (h x)).1 hc.1
    have b := (not_congr (h y)).1 hc.2
    push Not at a b
    nlinarith [ind_le_one j x, ind_le_one j y, norm_nonneg (j x), norm_nonneg (j y)]

theorem max_of_prime_under (k : Fld) {P : Ideal Zb} [P.IsPrime] (h : (P.under (𝓞 k)).IsMaximal) :
    P.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P h

theorem under_tower {k k' : Fld} (hk : k ≤ k') {P Q : Ideal Zb} (e : P.under (𝓞 k') = Q.under (𝓞 k')) :
    P.under (𝓞 k) = Q.under (𝓞 k) := by
  ext z
  have hz : algebraMap (𝓞 k) Zb z = algebraMap (𝓞 k') Zb ⟨⟨(z : k).1, hk (z : k).2⟩,
      z.2.map (IntermediateField.inclusion hk).toRingHom.toIntAlgHom⟩ := rfl
  show algebraMap _ _ z ∈ P ↔ algebraMap _ _ z ∈ Q
  rw [hz]
  exact Ideal.ext_iff.1 e _

end ArtinGaloisProofs.LocalArtinImage
