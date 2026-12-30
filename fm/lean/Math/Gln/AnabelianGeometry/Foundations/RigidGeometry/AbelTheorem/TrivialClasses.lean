import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.FactorisationStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Points
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section Y1eGl
variable {K : Type} [NormedCommRing K]

theorem norm_le_one_of_principalUnit (Cc : Ce K) {v : K} (hv : U1 v) : ‖v‖ ≤ 1 := by
  haveI := Cc.um.1
  calc ‖v‖ = ‖(v - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖v - 1‖ ‖(1 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le (le_of_lt hv) Cc.um.2.2.1

theorem principalUnit_mul₆ (Cc : Ce K) {u v : K} (hu : U1 u) (hv : U1 v) : U1 (u * v) := by
  haveI := Cc.um.1
  have hv1 := norm_le_one_of_principalUnit Cc hv
  have e : u * v - 1 = (u - 1) * v + (v - 1) := by ring
  unfold U1 at *
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hv)
  calc ‖(u - 1) * v‖ ≤ ‖u - 1‖ * ‖v‖ := norm_mul_le _ _
    _ ≤ ‖u - 1‖ * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact hu

theorem principalUnit_one₂ : U1 (1 : K) := by
  unfold U1; rw [sub_self, norm_zero]; exact one_pos

theorem principalUnit_pow₃ (Cc : Ce K) {u : K} (hu : U1 u) (n : ℕ) : U1 (u ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact principalUnit_one₂
  | succ n ih => rw [pow_succ]; exact principalUnit_mul₆ Cc ih hu

theorem principalUnit_prod₄ (Cc : Ce K) {ι : Type} (s : Finset ι) (g : ι → K) (hg : ∀ i, U1 (g i)) : U1 (∏ i ∈ s, g i) :=
  Finset.prod_induction _ U1 (fun _ _ h1 h2 => principalUnit_mul₆ Cc h1 h2) principalUnit_one₂ (fun i _ => hg i)

theorem isUnit_of_principalUnit₄ (hN : N1) (Cc : Ce K) {u : K} (hu : U1 u) : IsUnit u := by
  obtain ⟨v, -, huv, -⟩ := (hN K Cc).1 u hu
  exact (Units.mkOfMulEqOne _ _ huv).isUnit

theorem cl_pow_eq_nsmul (hN : N1) (Cc : Ce K) {u : K} (hu : IsUnit u) (n : ℕ) : Cc.cl (u ^ n) = n • Cc.cl u := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact cl_one_eq_zero hN Cc
  | succ n ih => rw [pow_succ, ((hN K Cc).2.1 _ _ (hu.pow n) hu).1, ih, succ_nsmul]

theorem cl_eq_zero_of_mem_A (hN : N1) (Cc : Ce K) {x : K} (hx : x ∈ Cc.A) (hx1 : U1 x) : Cc.cl x = 0 := by
  rw [← cl_one_eq_zero hN Cc]
  exact ((hN K Cc).2.1 x 1 (isUnit_of_principalUnit₄ hN Cc hx1) isUnit_one).2.2
    ⟨x, hx, 1, Cc.B.one_mem, hx1, principalUnit_one₂, by rw [one_mul, mul_one]⟩

theorem cl_eq_zero_of_mem_B (hN : N1) (Cc : Ce K) {y : K} (hy : y ∈ Cc.B) (hy1 : U1 y) : Cc.cl y = 0 := by
  rw [← cl_one_eq_zero hN Cc]
  exact ((hN K Cc).2.1 y 1 (isUnit_of_principalUnit₄ hN Cc hy1) isUnit_one).2.2
    ⟨1, Cc.A.one_mem, y, hy, principalUnit_one₂, hy1, by rw [one_mul, one_mul]⟩
end Y1eGl
end PadicSections.G.LocalCurveModels
