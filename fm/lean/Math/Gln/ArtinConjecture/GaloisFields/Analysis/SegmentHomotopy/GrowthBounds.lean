import Gln.ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.PartialDerivatives
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6seg
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
section gen
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

lemma Qb {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone) {M0 : ℕ}
    (hgr : ∀ j : ℕ, ∃ C, ∀ x ∈ X.cone, ‖iteratedFDeriv ℝ j A x‖ ≤ C * X.sz x ^ (M0 + j))
    {Kc : Set X.H} (hK : IsCompact Kc) (hKc : Kc ⊆ X.cone) (k : ℕ) :
    ∃ C, ∀ y ∈ Kc, ∀ x' ∈ X.cone, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun y => ig X A t (y, x')) y‖ ≤ C * X.sz x' ^ M0 * (1 + ‖x'‖) ^ (k + 1) := by
  obtain ⟨C1, C2, hC1, hC2, hsz⟩ := sz_segment_le X hK hKc
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  obtain ⟨Ck', hCk'⟩ := hgr k
  obtain ⟨Cl', hCl'⟩ := hgr (k - 1)
  obtain ⟨Ck, hCkd⟩ : ∃ c : ℝ, c = max Ck' 0 := ⟨_, rfl⟩
  obtain ⟨Cl, hCld⟩ : ∃ c : ℝ, c = max Cl' 0 := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ c : ℝ, c = max R0 0 := ⟨_, rfl⟩
  have hCk : 0 ≤ Ck := hCkd ▸ le_max_right _ _
  have hCl : 0 ≤ Cl := hCld ▸ le_max_right _ _
  have hR : 0 ≤ R := hRd ▸ le_max_right _ _
  refine ⟨Ck * C1 ^ k * C2 ^ M0 * (R + 1) + k * (Cl * C1 ^ (k - 1) * C2 ^ M0), fun y hy x' hx' t ht => ?_⟩
  have hyc := hKc hy
  have hyt : (1 - t) • x' + t • y ∈ X.cone :=
    cone_convex X hx' hyc (show (0:ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
  obtain ⟨hts, hsS⟩ := hsz y hy x' hx' t ht
  have hs : 0 ≤ X.sz ((1 - t) • x' + t • y) := by
    have := sz_ge X ((1 - t) • x' + t • y); linarith [norm_nonneg ((1 - t) • x' + t • y)]
  have hS : 0 ≤ X.sz x' := by have := sz_ge X x'; linarith [norm_nonneg x']
  have hT : 1 ≤ 1 + ‖x'‖ := by linarith [norm_nonneg x']
  have b1 : ‖iteratedFDeriv ℝ k A ((1 - t) • x' + t • y)‖ * t ^ k ≤
      Ck * C1 ^ k * C2 ^ M0 * (X.sz x' ^ M0 * (1 + ‖x'‖) ^ k) := by
    refine (mul_le_mul_of_nonneg_right ((hCk' _ hyt).trans (mul_le_mul_of_nonneg_right (hCkd ▸ le_max_left _ _)
      (pow_nonneg hs _))) (pow_nonneg ht.1 k)).trans ?_
    exact alg Ck t _ _ _ C1 C2 M0 k ht.1 hs hts hsS hCk
  have b2 : ‖iteratedFDeriv ℝ (k - 1) A ((1 - t) • x' + t • y)‖ * t ^ (k - 1) ≤
      Cl * C1 ^ (k - 1) * C2 ^ M0 * (X.sz x' ^ M0 * (1 + ‖x'‖) ^ (k - 1)) := by
    refine (mul_le_mul_of_nonneg_right ((hCl' _ hyt).trans (mul_le_mul_of_nonneg_right (hCld ▸ le_max_left _ _)
      (pow_nonneg hs _))) (pow_nonneg ht.1 _)).trans ?_
    exact alg Cl t _ _ _ C1 C2 M0 (k - 1) ht.1 hs hts hsS hCl
  have hyx : ‖y - x'‖ ≤ (R + 1) * (1 + ‖x'‖) := by
    have h1 := norm_sub_le y x'
    have h2 : ‖y‖ ≤ R := (hR0 y hy).trans (hRd ▸ le_max_left _ _)
    nlinarith [norm_nonneg x']
  have K1 : 0 ≤ Ck * C1 ^ k * C2 ^ M0 * (X.sz x' ^ M0 * (1 + ‖x'‖) ^ k) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCk (pow_nonneg hC1 _)) (pow_nonneg hC2 _))
      (mul_nonneg (pow_nonneg hS _) (pow_nonneg (by linarith) _))
  have K2 : 0 ≤ Cl * C1 ^ (k - 1) * C2 ^ M0 := mul_nonneg (mul_nonneg hCl (pow_nonneg hC1 _)) (pow_nonneg hC2 _)
  have hTp : (1 + ‖x'‖) ^ (k - 1) ≤ (1 + ‖x'‖) ^ (k + 1) := pow_le_pow_right₀ hT (by omega)
  have b2' : ‖iteratedFDeriv ℝ (k - 1) A ((1 - t) • x' + t • y)‖ * t ^ (k - 1) ≤
      Cl * C1 ^ (k - 1) * C2 ^ M0 * (X.sz x' ^ M0 * (1 + ‖x'‖) ^ (k + 1)) :=
    b2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTp (pow_nonneg hS _)) K2)
  calc _ ≤ ‖iteratedFDeriv ℝ k A ((1 - t) • x' + t • y)‖ * t ^ k * ‖y - x'‖ +
        k * (‖iteratedFDeriv ℝ (k - 1) A ((1 - t) • x' + t • y)‖ * t ^ (k - 1)) :=
        (ig_partial_iteratedFDeriv_bound X hA hx' ht).2 y hyc k
    _ ≤ (Ck * C1 ^ k * C2 ^ M0 * (X.sz x' ^ M0 * (1 + ‖x'‖) ^ k)) * ((R + 1) * (1 + ‖x'‖)) +
        k * (Cl * C1 ^ (k - 1) * C2 ^ M0 * (X.sz x' ^ M0 * (1 + ‖x'‖) ^ (k + 1))) :=
        add_le_add (mul_le_mul b1 hyx (norm_nonneg _) K1) (mul_le_mul_of_nonneg_left b2' (Nat.cast_nonneg _))
    _ = _ := by ring

lemma norm_iteratedFDeriv_one_homotopy_integrand_le {A : X.H → X.H [⋀^Fin (m + 1)]→L[ℝ] F} (hA : ContDiffOn ℝ ∞ A X.cone) {M0 : ℕ}
    (hgr : ∀ j : ℕ, ∃ C, ∀ x ∈ X.cone, ‖iteratedFDeriv ℝ j A x‖ ≤ C * X.sz x ^ (M0 + j))
    {Kc : Set X.H} (hK : IsCompact Kc) (hKc : Kc ⊆ X.cone) :
    ∃ C, ∀ y ∈ Kc, ∀ x' ∈ X.cone, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ 1 (fun z => ig X A t z) (y, x')‖ ≤ C * X.sz x' ^ (M0 + 1) * (1 + ‖x'‖) := by
  obtain ⟨C1, C2, hC1, hC2, hsz⟩ := sz_segment_le X hK hKc
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  obtain ⟨Ca', hCa'⟩ := hgr 1
  obtain ⟨Cb', hCb'⟩ := hgr 0
  obtain ⟨Ca, hCad⟩ : ∃ c : ℝ, c = max Ca' 0 := ⟨_, rfl⟩
  obtain ⟨Cb, hCbd⟩ : ∃ c : ℝ, c = max Cb' 0 := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ c : ℝ, c = max R0 0 := ⟨_, rfl⟩
  have hCa : 0 ≤ Ca := hCad ▸ le_max_right _ _
  have hCb : 0 ≤ Cb := hCbd ▸ le_max_right _ _
  have hR : 0 ≤ R := hRd ▸ le_max_right _ _
  refine ⟨Ca * C2 ^ (M0 + 1) * (R + 1) + Cb * C2 ^ M0 * ‖FstSubSnd X‖, fun y hy x' hx' t ht => ?_⟩
  have hyc := hKc hy
  have hz : (y, x') ∈ X.cone ×ˢ X.cone := ⟨hyc, hx'⟩
  have hyt : (1 - t) • x' + t • y ∈ X.cone :=
    cone_convex X hx' hyc (show (0:ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
  obtain ⟨-, hsS⟩ := hsz y hy x' hx' t ht
  have hs : 0 ≤ X.sz ((1 - t) • x' + t • y) := by
    have := sz_ge X ((1 - t) • x' + t • y); linarith [norm_nonneg ((1 - t) • x' + t • y)]
  have hS1 : 1 ≤ X.sz x' := by have := sz_ge X x'; linarith [norm_nonneg x']
  have hS : 0 ≤ X.sz x' := by linarith
  have hT : 1 ≤ 1 + ‖x'‖ := by linarith [norm_nonneg x']
  have h := (ig_iteratedFDeriv_bound X hA ht).2 (y, x') hz 1
  rw [Lt_apply] at h
  simp only [Nat.sub_self, pow_zero, pow_one, mul_one, Nat.cast_one, one_mul, add_zero, fstSubSnd_apply] at h
  have hL := norm_Lt_le X ht
  have a1 : ‖iteratedFDeriv ℝ 1 A ((1 - t) • x' + t • y)‖ ≤ Ca * (C2 ^ (M0 + 1) * X.sz x' ^ (M0 + 1)) := by
    refine (hCa' _ hyt).trans ((mul_le_mul_of_nonneg_right (hCad ▸ le_max_left _ _) (pow_nonneg hs _)).trans ?_)
    rw [← mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsS _) hCa
  have a0 : ‖iteratedFDeriv ℝ 0 A ((1 - t) • x' + t • y)‖ ≤ Cb * (C2 ^ M0 * X.sz x' ^ (M0 + 1)) := by
    refine (hCb' _ hyt).trans ((mul_le_mul_of_nonneg_right (hCbd ▸ le_max_left _ _) (pow_nonneg hs _)).trans ?_)
    rw [add_zero]
    calc Cb * X.sz ((1 - t) • x' + t • y) ^ M0 ≤ Cb * (C2 * X.sz x') ^ M0 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsS _) hCb
      _ = Cb * (C2 ^ M0 * X.sz x' ^ M0) := by rw [mul_pow]
      _ ≤ Cb * (C2 ^ M0 * X.sz x' ^ (M0 + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (Nat.le_succ M0))
            (pow_nonneg hC2 _)) hCb
  have hyx : ‖y - x'‖ ≤ (R + 1) * (1 + ‖x'‖) := by
    have h1 := norm_sub_le y x'
    have h2 : ‖y‖ ≤ R := (hR0 y hy).trans (hRd ▸ le_max_left _ _)
    nlinarith [norm_nonneg x']
  refine h.trans ?_
  have P1 : 0 ≤ Ca * (C2 ^ (M0 + 1) * X.sz x' ^ (M0 + 1)) :=
    mul_nonneg hCa (mul_nonneg (pow_nonneg hC2 _) (pow_nonneg hS _))
  have P0 : 0 ≤ Cb * (C2 ^ M0 * X.sz x' ^ (M0 + 1)) :=
    mul_nonneg hCb (mul_nonneg (pow_nonneg hC2 _) (pow_nonneg hS _))
  have e1 : ‖iteratedFDeriv ℝ 1 A ((1 - t) • x' + t • y)‖ * ‖SegmentInterpolationMap X t‖ * ‖y - x'‖ ≤
      Ca * (C2 ^ (M0 + 1) * X.sz x' ^ (M0 + 1)) * 1 * ((R + 1) * (1 + ‖x'‖)) := by
    gcongr
  have e0 : ‖iteratedFDeriv ℝ 0 A ((1 - t) • x' + t • y)‖ * ‖FstSubSnd X‖ ≤
      Cb * (C2 ^ M0 * X.sz x' ^ (M0 + 1)) * ‖FstSubSnd X‖ * (1 + ‖x'‖) := by
    calc _ ≤ Cb * (C2 ^ M0 * X.sz x' ^ (M0 + 1)) * ‖FstSubSnd X‖ * 1 := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  nlinarith [e1, e0]

end gen
end ArtinGaloisProofs.z6seg
