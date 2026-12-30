import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.PointwiseSum
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

lemma rpow_mul_inv_pow_mul_pow_inv (a : ℝ) (q M : ℕ) (t : ℝ) (ht : 0 < t) :
    t ^ a * (t⁻¹) ^ q * (t ^ M)⁻¹ = t ^ (a - q - M) := by
  have h1 : (t⁻¹) ^ q = t ^ (-(q : ℝ)) := by rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
  have h2 : (t ^ M)⁻¹ = t ^ (-(M : ℝ)) := by rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [h1, h2, ← Real.rpow_add ht, ← Real.rpow_add ht]
  ring_nf

lemma fin1 (a : ℝ) (q M p D : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (ha : (q : ℝ) + M ≤ a) :
    t ^ a * (t⁻¹) ^ q * (1 + t) ^ p * (t ^ M)⁻¹ ≤ 2 ^ p * 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹ := by
  have e : t ^ a * (t⁻¹) ^ q * (1 + t) ^ p * (t ^ M)⁻¹ = t ^ (a - q - M) * (1 + t) ^ p := by
    rw [← rpow_mul_inv_pow_mul_pow_inv a q M t ht]; ring
  rw [e]
  have h1 : t ^ (a - q - M) ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith)
  have h2 : (1 + t) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
  have h3 : (1 + t) ^ (D + 1) ≤ 2 ^ (D + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h4 : 1 ≤ 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]; exact h3
  have h5 : 0 ≤ t ^ (a - q - M) := Real.rpow_nonneg ht.le _
  calc t ^ (a - q - M) * (1 + t) ^ p ≤ 1 * 2 ^ p := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ ≤ 2 ^ p * (2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹) := by
        rw [one_mul]; exact le_mul_of_one_le_right (by positivity) h4
    _ = 2 ^ p * 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹ := by ring

lemma fin2 (a : ℝ) (q M p D : ℕ) (t : ℝ) (ht1 : 1 ≤ t) (ha : a + p + D + 1 ≤ (q : ℝ) + M) :
    t ^ a * (t⁻¹) ^ q * (1 + t) ^ p * (t ^ M)⁻¹ ≤ 2 ^ p * 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹ := by
  have ht : 0 < t := by linarith
  have e : t ^ a * (t⁻¹) ^ q * (1 + t) ^ p * (t ^ M)⁻¹ = t ^ (a - q - M) * (1 + t) ^ p := by
    rw [← rpow_mul_inv_pow_mul_pow_inv a q M t ht]; ring
  rw [e]
  have h2 : (1 + t) ^ p ≤ 2 ^ p * t ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) p
  have h3 : (1 + t) ^ (D + 1) ≤ 2 ^ (D + 1) * t ^ (D + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h6 : t ^ (a - q - M) * t ^ p ≤ (t ^ (D + 1))⁻¹ := by
    rw [← Real.rpow_natCast t p, ← Real.rpow_add ht, ← Real.rpow_natCast t (D + 1), ← Real.rpow_neg ht.le]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith)
  have h7 : (t ^ (D + 1))⁻¹ ≤ 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (t ^ (D + 1))⁻¹ * (1 + t) ^ (D + 1) ≤ (t ^ (D + 1))⁻¹ * (2 ^ (D + 1) * t ^ (D + 1)) := by gcongr
      _ = 2 ^ (D + 1) := by field_simp
  have h5 : 0 ≤ t ^ (a - q - M) := Real.rpow_nonneg ht.le _
  calc t ^ (a - q - M) * (1 + t) ^ p ≤ t ^ (a - q - M) * (2 ^ p * t ^ p) := by gcongr
    _ = 2 ^ p * (t ^ (a - q - M) * t ^ p) := by ring
    _ ≤ 2 ^ p * (2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left (h6.trans h7) (by positivity)
    _ = 2 ^ p * 2 ^ (D + 1) * ((1 + t) ^ (D + 1))⁻¹ := by ring

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma smul_dir (X : Setup K N) (x : X.H) (hx : x ≠ 0) : ‖x‖ • dir X x = x := by
  unfold dir
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

lemma L_pos (X : Setup K N) : 0 < N * X.Φ.card :=
  Nat.mul_pos X.pos (Finset.card_pos.2 (ArtinGaloisProofs.z6pull.phi_ne X))

lemma rep_mem (X : Setup K N) (C0 : Set X.H) (B0 : Finset (FiniteAdelicGeneralLinear₂ K N)) (z : X.Z) (hz : z ∈ Ray X C0 B0) :
    z.2.out ∈ B0.image (fun g => (QuotientGroup.mk g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out) := by
  obtain ⟨g, hg, hgz⟩ := hz.2.2
  exact Finset.mem_image.2 ⟨g, hg, by rw [hgz]⟩

lemma x_range (X : Setup K N) (C' : Set X.H) (hC' : IsCompact C') (hC'c : C' ⊆ X.cone) (A' : Finset (FiniteAdelicGeneralLinear₂ K N)) :
    ∃ smin isMaximal_smul_of_isMaximal : ℝ, 0 < smin ∧ ∀ z ∈ Ray X C' A' ∩ DeterminantSlab₃ X, smin ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ isMaximal_smul_of_isMaximal := by
  set SA' := A'.image (fun g => (QuotientGroup.mk g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out)
  obtain ⟨Dm0, hDm0⟩ := hC'.exists_bound_of_continuousOn (continuous_setup_dete X).continuousOn
  have hinv : ContinuousOn (fun x => (X.detProduct₂ x)⁻¹) C' :=
    (continuous_setup_dete X).continuousOn.inv₀ fun x hx => (zero_lt_coneDeterminant X x (hC'c hx)).ne'
  obtain ⟨Di0, hDi0⟩ := hC'.exists_bound_of_continuousOn hinv
  set Dm := max Dm0 1
  set Di := max Di0 1
  set Am := ∑ a ∈ SA', Setup.adet a + 1
  set Ai := ∑ a ∈ SA', (Setup.adet a)⁻¹ + 1
  have hAm : ∀ a ∈ SA', Setup.adet a ≤ Am := fun a ha =>
    (Finset.single_le_sum (fun b _ => (adelicDet_positive b).le) ha).trans (by linarith)
  have hAi : ∀ a ∈ SA', (Setup.adet a)⁻¹ ≤ Ai := fun a ha =>
    (Finset.single_le_sum (fun b _ => (inv_pos.2 (adelicDet_positive b)).le) ha).trans (by linarith)
  set L := N * X.Φ.card
  have hL : L ≠ 0 := (L_pos X).ne'
  have hDm : 0 < Dm := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDi : 0 < Di := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAm0 : 0 < Am := by have := Finset.sum_nonneg fun b (_ : b ∈ SA') => (adelicDet_positive b).le; linarith
  have hAi0 : 0 < Ai := by have := Finset.sum_nonneg fun b (_ : b ∈ SA') => (inv_pos.2 (adelicDet_positive b)).le; linarith
  refine ⟨min 1 (Dm * Am)⁻¹, max 1 (Real.exp 1 * Di * Ai), lt_min one_pos (inv_pos.2 (mul_pos hDm hAm0)),
    fun z hz => ?_⟩
  have hza := rep_mem X C' A' z hz.1
  obtain ⟨⟨hzc, hzd, -⟩, hm1, hm2⟩ := hz
  have hne : z.1 ≠ 0 := fun h => zero_not_cone X (h ▸ hzc)
  set s := ‖z.1‖
  have hs : 0 < s := norm_pos_iff.2 hne
  have hm : X.m z = s ^ L * (X.detProduct₂ (dir X z.1) * Setup.adet z.2.out) := by
    unfold Setup.m
    conv_lhs => rw [← smul_dir X z.1 hne]
    rw [coneDet_smul_card]; ring
  have hD1 : X.detProduct₂ (dir X z.1) ≤ Dm := by
    have := hDm0 _ hzd; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hD2 : (X.detProduct₂ (dir X z.1))⁻¹ ≤ Di := by
    have := hDi0 _ hzd; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hDp : 0 < X.detProduct₂ (dir X z.1) := zero_lt_coneDeterminant X _ (hC'c hzd)
  have hAp : 0 < Setup.adet z.2.out := adelicDet_positive _
  have hA1 := hAm _ hza
  have hA2 := hAi _ hza
  have hsL : 0 < s ^ L := pow_pos hs L
  have hDA : 0 < Dm * Am := mul_pos hDm hAm0
  have hlow : (Dm * Am)⁻¹ ≤ s ^ L := by
    refine (inv_le_iff_one_le_mul₀ hDA).2 ?_
    calc (1 : ℝ) ≤ X.m z := hm1
      _ = s ^ L * (X.detProduct₂ (dir X z.1) * Setup.adet z.2.out) := hm
      _ ≤ s ^ L * (Dm * Am) := mul_le_mul_of_nonneg_left (mul_le_mul hD1 hA1 hAp.le hDm.le) hsL.le
  have hup : s ^ L ≤ Real.exp 1 * Di * Ai := by
    have h1 : 1 ≤ X.detProduct₂ (dir X z.1) * Di := by
      rw [← inv_mul_le_iff₀ hDp, mul_one]; exact hD2
    have h2 : 1 ≤ Setup.adet z.2.out * Ai := by
      rw [← inv_mul_le_iff₀ hAp, mul_one]; exact hA2
    calc s ^ L ≤ s ^ L * ((X.detProduct₂ (dir X z.1) * Di) * (Setup.adet z.2.out * Ai)) := by
          have : 1 ≤ (X.detProduct₂ (dir X z.1) * Di) * (Setup.adet z.2.out * Ai) := one_le_mul_of_one_le_of_one_le h1 h2
          nlinarith
      _ = X.m z * Di * Ai := by rw [hm]; ring
      _ ≤ Real.exp 1 * Di * Ai := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 hDi.le) hAi0.le
  constructor
  · rcases le_total 1 s with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (hlow.trans (pow_le_of_le_one hs.le h hL))
  · rcases le_total s 1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact (le_self_pow₀ h hL).trans (hup.trans (le_max_right _ _))

end ArtinGaloisProofs.ThetaIntegralUnfolding
