import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedZetaIntegral.HermiteFormCosets
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6sph
open RankinSelbergTheory.SphericalWhittaker SymplecticTransfer

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : RamanujanSelberg.Pl F)

theorem summable_phi {r : ℝ} (hr : 2 * n + 4 ≤ r) : Summable (phi v (n := n) r) := by
  rw [← (cls_inj v).summable_iff (fun q hq => phi_eq_zero v r q hq)]
  obtain ⟨P, hP, -⟩ := HI_sum v hr
  have q0 := residueCard_pos₃ v
  have y0 : 0 ≤ qv v ^ (-(r / 2)) := by positivity
  have y1 : qv v ^ (-(r / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_lt_residueCard₇ v).le (by linarith)
  refine Summable.of_nonneg_of_le (fun i => phi_nonneg v r _) (fun i => ?_) hP.summable
  rw [Function.comp_apply, phi_cls, rp]
  exact pow_le_pow_of_le_one y0 y1 (by omega)

def tail (r : ℝ) : ℝ := ∑' q : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n,
  if q.out ∈ RamanujanSelberg.KO v n then 0 else phi v r q

theorem tail_nonneg (r : ℝ) : 0 ≤ tail v (n := n) r :=
  tsum_nonneg fun q => by split_ifs; exacts [le_rfl, phi_nonneg v r q]

theorem tail_le {r : ℝ} (hr4 : 2 * n + 4 ≤ r) : tail v (n := n) r ≤ 2 ^ n * qv v ^ (-(r / 2)) := by
  have q0 := residueCard_pos₃ v
  set y := qv v ^ (-(r / 2)) with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_lt_residueCard₇ v).le (by linarith)
  obtain ⟨P, hP, hP2⟩ := HI_sum v hr4
  set χ : (GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) → ℝ := fun q =>
    if q.out ∈ RamanujanSelberg.KO v n then 0 else phi v r q with hχ
  have χ0 : ∀ q, 0 ≤ χ q := fun q => by simp only [hχ]; split_ifs; exacts [le_rfl, phi_nonneg v r q]
  have hsupp : Function.support χ ⊆ Set.range (cls v (n := n)) := fun q hq => by
    by_contra h
    refine hq ?_
    simp only [hχ]
    split_ifs
    · rfl
    · exact phi_eq_zero v r q h
  have hle : ∀ i, χ (cls v i) ≤ y * y ^ dgr i := fun i => by
    simp only [hχ]
    split_ifs with h
    · positivity
    · rw [phi_cls, rp, ← pow_succ']
      have hd : dgr i ≠ 0 := fun hd => h (by
        obtain ⟨k, hk, e⟩ := out_eq v (hr i)
        rw [cls, e]
        have hm : hr i ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨(her_hr i).int, by rw [norm_det_hermiteForm, hd, pow_zero]⟩
        exact (SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).2 (mul_mem hm hk))
      exact pow_le_pow_of_le_one y0 y1 (by omega)
  have hs : Summable (χ ∘ cls v) :=
    Summable.of_nonneg_of_le (fun i => χ0 _) hle (hP.mul_left y).summable
  have e : tail v r = ∑' i, χ (cls v i) := ((cls_inj v).tsum_eq hsupp).symm
  rw [e]
  calc ∑' i, χ (cls v i) ≤ y * P := hasSum_le hle hs.hasSum (hP.mul_left y)
    _ ≤ y * 2 ^ n := mul_le_mul_of_nonneg_left hP2 y0
    _ = 2 ^ n * y := mul_comm _ _

theorem sphSer_aux (K : Type) [Field K] [NumberField K] (N : ℕ) : ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r →
    (∀ w : RamanujanSelberg.Pl K, Summable fun g : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N =>
      (ArtinGalois.HeckeEigenStandardLevel.intg w g.out.val).re * ‖g.out.val.det‖ ^ r) ∧
    Summable fun w : RamanujanSelberg.Pl K => ∑' g : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N,
      if g.out ∈ RamanujanSelberg.KO w N then 0 else (ArtinGalois.HeckeEigenStandardLevel.intg w g.out.val).re * ‖g.out.val.det‖ ^ r := by
  refine ⟨2 * N + 4, fun r hr => ⟨fun w => summable_phi w hr, ?_⟩⟩
  have hs : Summable fun w : RamanujanSelberg.Pl K => 2 ^ N * qv w ^ (-(r / 2)) :=
    (summable_residueCard_rpow_neg₂ (F := K) (σ := r / 2) (by linarith)).mul_left _
  exact Summable.of_nonneg_of_le (fun w => tail_nonneg w r) (fun w => tail_le w hr) hs

end ArtinGaloisProofs.z6sph
