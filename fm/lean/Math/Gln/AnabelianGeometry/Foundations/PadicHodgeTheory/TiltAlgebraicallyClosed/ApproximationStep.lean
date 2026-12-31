import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltAlgebraicallyClosed.Completeness
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltAlgebraicallyClosed.NewtonPolygonRoot
noncomputable section
open Classical Polynomial
namespace PadicSections.G.TiltAlgebraicClosedness
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
variable {B : Type} [Field B] [CharP B l] {O : ValuationSubring B} {sh : B →*₀ K} {θ : WittVector l O →+* K}

theorem sh_onto (hT : IsTiltOf O sh θ) [IsAlgClosed K] (z : K) : ∃ a, sh a = z := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  let ρ : ℕ → K := fun n => Nat.rec z (fun _ w => Classical.choose (IsAlgClosed.exists_pow_nat_eq w hl0)) n
  have hρ : ∀ n, ρ (n+1) ^ l = ρ n := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ρ n) hl0)
  obtain ⟨a, ha, -⟩ := hT.sys ρ hρ
  exact ⟨a, ha 0 a (by simp)⟩

def shp (sh : B →*₀ K) (Q : B[X]) : K[X] :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (sh (Q.coeff i)) * X ^ i

theorem coeff_shp_eq_sh_coeff (Q : B[X]) (i : ℕ) : (shp sh Q).coeff i = sh (Q.coeff i) := by
  simp only [shp, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem eval_shp_eq_sum (Q : B[X]) (z : K) :
    (shp sh Q).eval z = ∑ i ∈ Finset.range (Q.natDegree + 1), sh (Q.coeff i) * z ^ i := by
  simp [shp, eval_finsetSum]

theorem natDegree_shp_le (Q : B[X]) : (shp sh Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_shp_eq_sh_coeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), map_zero]

theorem monic_shp_of_monic {Q : B[X]} (hQ : Q.Monic) : (shp sh Q).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one Q.natDegree (natDegree_shp_le Q) (by
    rw [coeff_shp_eq_sh_coeff, hQ.coeff_natDegree, map_one])

theorem natDegree_shp_of_monic {Q : B[X]} (hQ : Q.Monic) : (shp sh Q).natDegree = Q.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_shp_le Q) (by
    rw [coeff_shp_eq_sh_coeff, hQ.coeff_natDegree, map_one]; exact one_ne_zero)

theorem step (hT : IsTiltOf O sh θ) (hl : ‖(l : K)‖ = (l : ℝ)⁻¹) [IsAlgClosed K] (P : B[X]) (hP : P.Monic)
    (hd : 0 < P.natDegree) (x : B) :
    ∃ y, ‖sh y‖ ^ P.natDegree ≤ ‖sh (P.eval x)‖ ∧
      ‖sh (P.eval (x + y))‖ ≤ (l : ℝ)⁻¹ * ‖sh (P.eval x)‖ := by
  set Q := P.comp (X + Polynomial.C x) with hQdef
  have hQ : Q.Monic := hP.comp_X_add_C x
  have hQd : Q.natDegree = P.natDegree := by
    rw [hQdef, natDegree_comp, natDegree_X_add_C, mul_one]
  have hQe : ∀ y, Q.eval y = P.eval (y + x) := fun y => by simp [hQdef, eval_comp]
  have hQ0 : Q.coeff 0 = P.eval x := by rw [coeff_zero_eq_eval_zero, hQe, zero_add]
  obtain ⟨y0, hy0, hb⟩ := exists_root_norm_coeff_mul_pow_le (shp sh Q) (monic_shp_of_monic hQ) (by rw [natDegree_shp_of_monic hQ, hQd]; exact hd)
  obtain ⟨y, rfl⟩ := sh_onto hT y0
  simp only [coeff_shp_eq_sh_coeff, hQ0] at hb
  refine ⟨y, ?_, ?_⟩
  · have := hb Q.natDegree
    rwa [hQ.coeff_natDegree, map_one, norm_one, one_mul, hQd] at this
  · rw [add_comm, ← hQe, eval_eq_sum_range]
    have hsum := sum_near hT hl (Finset.range (Q.natDegree + 1)) (fun i => Q.coeff i * y ^ i)
      (‖sh (P.eval x)‖) (norm_nonneg _) (fun i _ => by
        rw [map_mul, map_pow, norm_mul, norm_pow]; exact hb i)
    have h0 : ∑ i ∈ Finset.range (Q.natDegree + 1), sh (Q.coeff i * y ^ i) = 0 := by
      rw [← hy0, eval_shp_eq_sum]
      simp only [map_mul, map_pow]
    rw [h0, sub_zero] at hsum
    exact hsum.2

end PadicSections.G.TiltAlgebraicClosedness
