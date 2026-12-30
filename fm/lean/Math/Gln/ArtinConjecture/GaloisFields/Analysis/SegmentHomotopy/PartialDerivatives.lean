import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.LocalDomination
import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.SizeAlongSegment
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
section gen
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

lemma ig_partial_iteratedFDeriv_bound {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone) {x' : X.H}
    (hx' : x' ∈ X.cone) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ContDiffOn ℝ ∞ (fun y => ig X A t (y, x')) X.cone ∧ ∀ y ∈ X.cone, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (fun y => ig X A t (y, x')) y‖ ≤
        ‖iteratedFDeriv ℝ k A ((1 - t) • x' + t • y)‖ * t ^ k * ‖y - x'‖ +
          k * (‖iteratedFDeriv ℝ (k - 1) A ((1 - t) • x' + t • y)‖ * t ^ (k - 1)) := by
  obtain ⟨c, hcd⟩ : ∃ c : X.H, c = (1 - t) • x' := ⟨_, rfl⟩
  have hU : IsOpen ((fun w => w + c) ⁻¹' X.cone) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).preimage (continuous_add_const c)
  have hA' : ContDiffOn ℝ ∞ (fun w => A (w + c)) ((fun w => w + c) ⁻¹' X.cone) :=
    hA.comp (contDiff_id.add contDiff_const).contDiffOn (fun w hw => hw)
  have e : (fun y => ig X A t (y, x')) = fun y => ContinuousAlternatingMap.compContinuousLinearMapCLM (SegmentInterpolationMap X t)
      (((fun w => A (w + c)) ((t • ContinuousLinearMap.id ℝ X.H) y)).curryLeft
        ((ContinuousLinearMap.id ℝ X.H) y + -x')) := by
    funext y
    simp only [ig]
    rw [show SegmentInterpolationMap X t (y, x') = (t • ContinuousLinearMap.id ℝ X.H) y + c by simp [Lt_apply, hcd, add_comm],
      show FstSubSnd X (y, x') = ContinuousLinearMap.id ℝ X.H y + -x' by simp [fstSubSnd_apply, sub_eq_add_neg]]
  have hmem : ∀ y ∈ X.cone, (t • ContinuousLinearMap.id ℝ X.H) y ∈ (fun w => w + c) ⁻¹' X.cone := fun y hy => by
    show t • y + c ∈ X.cone
    have := cone_convex X hx' hy (show (0:ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    rw [hcd, add_comm]; exact this
  obtain ⟨hsm, hb⟩ := norm_iteratedFDeriv_contraction_le hU hA' (t • ContinuousLinearMap.id ℝ X.H) (ContinuousLinearMap.id ℝ X.H) (-x') _
    zero_le_one (norm_compContinuousLinearMap_segment_le X ht) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hmem
  rw [e]
  refine ⟨hsm, fun y hy k => ?_⟩
  have eD : ∀ j, iteratedFDeriv ℝ j (fun w => A (w + c)) ((t • ContinuousLinearMap.id ℝ X.H) y) =
      iteratedFDeriv ℝ j A ((1 - t) • x' + t • y) := fun j => by
    rw [iteratedFDeriv_comp_add_right]; congr 1; simp [hcd, add_comm]
  have hL : ‖t • ContinuousLinearMap.id ℝ X.H‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_right ht.1 ContinuousLinearMap.norm_id_le
  have hQ : ‖ContinuousLinearMap.id ℝ X.H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h := hb y hy k
  rw [eD k, eD (k - 1), one_mul, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have p1 : ‖t • ContinuousLinearMap.id ℝ X.H‖ ^ k ≤ t ^ k := pow_le_pow_left₀ (norm_nonneg _) hL k
  have p2 : ‖t • ContinuousLinearMap.id ℝ X.H‖ ^ (k - 1) ≤ t ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg _) hL _
  have q1 : ‖iteratedFDeriv ℝ k A ((1 - t) • x' + t • y)‖ * ‖t • ContinuousLinearMap.id ℝ X.H‖ ^ k * ‖y - x'‖ ≤
      ‖iteratedFDeriv ℝ k A ((1 - t) • x' + t • y)‖ * t ^ k * ‖y - x'‖ := by gcongr
  have q2 : ‖iteratedFDeriv ℝ (k - 1) A ((1 - t) • x' + t • y)‖ * ‖t • ContinuousLinearMap.id ℝ X.H‖ ^ (k - 1) *
      ‖ContinuousLinearMap.id ℝ X.H‖ ≤ ‖iteratedFDeriv ℝ (k - 1) A ((1 - t) • x' + t • y)‖ * t ^ (k - 1) := by
    calc _ ≤ ‖iteratedFDeriv ℝ (k - 1) A ((1 - t) • x' + t • y)‖ * t ^ (k - 1) * 1 :=
          mul_le_mul (by gcongr) hQ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg ht.1 _))
      _ = _ := mul_one _
  nlinarith [mul_le_mul_of_nonneg_left q2 (Nat.cast_nonneg (α := ℝ) k)]

end gen

lemma alg (Cj t s T S C1 C2 : ℝ) (M0 j : ℕ) (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t * s ≤ C1 * T)
    (hsS : s ≤ C2 * S) (hCj : 0 ≤ Cj) :
    Cj * s ^ (M0 + j) * t ^ j ≤ Cj * C1 ^ j * C2 ^ M0 * (S ^ M0 * T ^ j) := by
  have h1 : 0 ≤ C1 * T := (mul_nonneg ht hs).trans hts
  have h2 : 0 ≤ (C1 * T) ^ j := pow_nonneg h1 j
  calc Cj * s ^ (M0 + j) * t ^ j = Cj * ((t * s) ^ j * s ^ M0) := by ring
    _ ≤ Cj * ((C1 * T) ^ j * (C2 * S) ^ M0) := by gcongr
    _ = _ := by ring

end ArtinGaloisProofs.z6seg
