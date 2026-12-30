import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.UniformSmallness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.FunctionValuesLemmas
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.LegendreChord
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV2
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K) (j : Fin (r + 1))
def noPolarPartSubring : Subring K where
  carrier := {x | ∀ n < (0 : ℤ), L.co x j n = 0}
  one_mem' := fun n hn => by
    rw [← map_one L.c, L.cs]; simp [hn.ne]
  mul_mem' := fun {x y} hx hy n hn => by
    have h := L.mu x y j n
    have e : (fun i : ℤ => L.co x j i * L.co y j (n - i)) = fun _ => 0 := funext fun i => by
      by_cases hi : i < 0
      · rw [hx i hi, zero_mul]
      · rw [hy (n - i) (by omega), mul_zero]
    rw [e] at h
    exact h.unique hasSum_zero
  add_mem' := fun {x y} hx hy n hn => by simp [map_add, hx n hn, hy n hn]
  zero_mem' := fun n _ => by simp
  neg_mem' := fun {x} hx n hn => by simp [map_neg, hx n hn]
theorem noPolarPartSubring_c (s : ℂ_[l]) : L.c s ∈ noPolarPartSubring L j := fun n hn => by rw [L.cs]; simp [hn.ne]
def discEvalRingHom (hL1 : L1) {z : ℂ_[l]} (hz : ‖z‖ < 1) : noPolarPartSubring L j →+* ℂ_[l] where
  toFun x := L.ev x.1 j z
  map_one' := by
    show L.ev 1 j z = 1
    rw [← map_one L.c, laurentEval_const]
  map_mul' x y := Q.ev_mul_of_coeff_neg_eq_zero hL1 L j x.2 y.2 hz
  map_zero' := by
    show L.ev 0 j z = 0
    have h := laurentEval_add L 0 0 j hz
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' x y := laurentEval_add L x.1 y.1 j hz
theorem discEvalRingHom_apply (hL1 : L1) {z : ℂ_[l]} (hz : ‖z‖ < 1) (x : noPolarPartSubring L j) : discEvalRingHom L j hL1 hz x = L.ev x.1 j z := rfl
theorem norm_discEval_le_of_coeff_le (x : K) {z : ℂ_[l]} (hz : ‖z‖ < 1) {γ : ℝ} (hγ : 0 ≤ γ) (h : ∀ n : ℤ, ‖L.co x j n‖ ≤ γ) :
    ‖L.ev x j z‖ ≤ γ := by
  unfold Lr.ev
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hγ fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖L.co x j n‖ * ‖z‖ ^ n ≤ γ * 1 :=
        mul_le_mul (h n) (pow_le_one₀ (norm_nonneg z) hz.le) (pow_nonneg (norm_nonneg z) n) hγ
    _ = γ := mul_one _
end PXsV2
end PadicSections.G.LocalCurveModels
