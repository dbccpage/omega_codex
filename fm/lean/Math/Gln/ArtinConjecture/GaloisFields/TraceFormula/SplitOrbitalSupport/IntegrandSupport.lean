import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalSupport.CoordinateBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoordinateBounds
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem natAbs_le_sum_natAbs {r : ℕ} (μ : Fin r → ℤ) (i : Fin r) : ((μ i).natAbs : ℤ) ≤ ((∑ j, (μ j).natAbs : ℕ) : ℤ) := by
  exact_mod_cast Finset.single_le_sum (f := fun j => (μ j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

theorem sA_le {r : ℕ} (μ : Fin r → ℤ) : (∑ j, μ j) ≤ ((∑ j, (μ j).natAbs : ℕ) : ℤ) := by
  push_cast; exact Finset.sum_le_sum fun j _ => le_abs_self _

theorem st : SplitOrbitalIntegrandSupport (F := F) (k := k) := by
  intro G m r' hmr Q
  refine ⟨4 * (r' + 1) + 9, ?_⟩
  intro ω Φ hT hU
  obtain ⟨⟨V, hV, hinv⟩, ⟨C, hC, hCd, hsupp⟩, hequi⟩ := hT
  have hC' : IsCompact ((fun s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K => s⁻¹) '' C) := by
    refine hC.image_of_continuousOn fun s hs => ContinuousAt.continuousWithinAt ?_
    refine continuousAt_matrix_inv _ ?_
    have := (hCd s hs).ne_zero
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ this
  obtain ⟨R₀, hR₀, hb₀⟩ := EB.of_cpt hC
  obtain ⟨R₁, hR₁, hb₁⟩ := EB.of_cpt hC'
  obtain ⟨δ₀, hδ₀, hδ₀C⟩ := det_lb hC hCd
  obtain ⟨δ₁, hδ₁, hδ₁C⟩ := det_lb hC' (by rintro _ ⟨s, hs, rfl⟩; exact isUnit_nonsing_inv_det s (hCd s hs))
  obtain ⟨B₀, hB₀, hbB⟩ := exists_bound_on_entryBoundedSet hV Φ hinv (max R₀ R₁)
  have hd : (2 : Q.x.K) * Q.dv ≠ 0 := two_mul_splitDelta_ne_zero Q
  have hdn : 0 < ‖(2 : Q.x.K) * Q.dv‖ := norm_pos_iff.2 hd
  have hq : 1 < (Q.x.q : ℝ) := one_lt_q Q.x
  have hq0 : (0 : ℝ) < Q.x.q := zero_lt_one.trans hq
  set A : ℝ := R₀ * R₁ * (‖(2 : Q.x.K) * Q.dv‖ + ‖(2 : Q.x.K) * Q.dv‖⁻¹ + 1) with hAdef
  obtain ⟨β, hβ⟩ := pow_unbounded_of_one_lt (max (A ^ (4 * (r' + 1) + 9))
    (max ((R₀ * ‖(2 : Q.x.K) * Q.dv‖⁻¹) ^ (m + 1) / δ₀) ((R₁ * ‖(2 : Q.x.K) * Q.dv‖⁻¹) ^ (m + 1) / δ₁))) hq
  refine ⟨β, B₀, fun s => ?_, ?_⟩
  · by_cases h0 : Φ s = 0
    · rw [h0, norm_zero]; exact hB₀
    obtain ⟨-, ζ, hζ⟩ := hsupp s h0
    have e : ‖Φ s‖ = ‖Φ ((ζ : Q.x.K) • s)‖ := by rw [hequi, norm_mul, hU ζ, one_mul]
    rw [e]
    exact hbB _ ⟨(hb₀ _ hζ).mono (le_max_left _ _), ((ζ : Q.x.K) • s)⁻¹,
      (hb₁ _ ⟨_, hζ, rfl⟩).mono (le_max_right _ _), mul_nonsing_inv _ (hCd _ hζ)⟩
  intro z μ₁ μ₂ k₁ k₂ p hne
  have h3 : r' + 1 + ((m + 1 - 2 * (r' + 1)) + (r' + 1)) = m + 1 := by omega
  have hrn : r' + 1 < m + 1 := by omega
  set G₁ := Q.splitUnipotentSection (m + 1) (r' + 1) p.1 p.2.1.1 p.2.1.2 * upperLeftBlockEmbed (m + 1) (aI Q.D μ₁ k₁) *
    Q.nUp (m + 1) (r' + 1) (r' + 1) z.1 with hG₁
  set G₂ := Q.splitUnipotentSection (m + 1) (r' + 1) 0 p.2.2.1 p.2.2.2 * upperLeftBlockEmbed (m + 1) (aI Q.D μ₂ k₂) *
    Q.nUp (m + 1) (r' + 1) (r' + 1) z.2 with hG₂
  set Mx := G₁⁻¹ * Q.sX (m + 1) (r' + 1) (Q.eRS (m + 1) (r' + 1)) * G₂ with hMx
  have hΦ : Φ Mx ≠ 0 := by
    intro h0; apply hne
    have eqx : (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1)⁻¹ *
        ((Q.splitUnipotentSection (m + 1) (r' + 1) p.1 p.2.1.1 p.2.1.2 * upperLeftBlockEmbed (m + 1) (aI Q.D μ₁ k₁))⁻¹ *
          Q.sX (m + 1) (r' + 1) (Q.eRS (m + 1) (r' + 1)) *
          (Q.splitUnipotentSection (m + 1) (r' + 1) 0 p.2.2.1 p.2.2.2 * upperLeftBlockEmbed (m + 1) (aI Q.D μ₂ k₂))) *
        Q.nUp (m + 1) (r' + 1) (r' + 1) z.2 = Mx := by
      rw [hMx, hG₁, hG₂, Matrix.mul_inv_rev (Q.splitUnipotentSection (m + 1) (r' + 1) p.1 p.2.1.1 p.2.1.2 * upperLeftBlockEmbed (m + 1) (aI Q.D μ₁ k₁))
        (Q.nUp (m + 1) (r' + 1) (r' + 1) z.1)]
      simp only [Matrix.mul_assoc]
    simp only [QS.SplitOrbitalIntegrand, QS.twoSidedTranslate]
    rw [show (diagonal fun i => ((Q.D.ϖ ^ μ₁ i : Q.x.Kˣ) : Q.x.K)) * k₁.1.val = aI Q.D μ₁ k₁ from rfl,
      show (diagonal fun i => ((Q.D.ϖ ^ μ₂ i : Q.x.Kˣ) : Q.x.K)) * k₂.1.val = aI Q.D μ₂ k₂ from rfl, eqx, h0,
      zero_mul, zero_mul]
  obtain ⟨hMu, ζ, hζ⟩ := hsupp _ hΦ
  have hM : EB ((ζ : Q.x.K) • Mx) R₀ := hb₀ _ hζ
  have hinvζ : ((ζ : Q.x.K) • Mx)⁻¹ = ((ζ⁻¹ : Q.x.Kˣ) : Q.x.K) • Mx⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
      nonsing_inv_mul _ hMu]
  have hN : EB (((ζ⁻¹ : Q.x.Kˣ) : Q.x.K) • Mx⁻¹) R₁ := hinvζ ▸ hb₁ _ ⟨_, hζ, rfl⟩
  obtain ⟨z1, z2, hbd⟩ := core Q h3 (Fin.last r') (by simp) p.1 p.2.1.1 p.2.2.1 p.2.1.2 p.2.2.2 μ₁ μ₂ k₁ k₂ z.1 z.2 ζ
    hM hN
  set dd := ‖(2 : Q.x.K) * Q.dv‖ with hdd
  set S : ℕ := ∑ i, (μ₁ i).natAbs + ∑ i, (μ₂ i).natAbs with hS
  have hScast : (S : ℤ) = ((∑ i, (μ₁ i).natAbs : ℕ) : ℤ) + ((∑ i, (μ₂ i).natAbs : ℕ) : ℤ) := by
    rw [hS, Nat.cast_add]
  have hS₁ := natAbs_le_sum_natAbs μ₁
  have hS₂ := natAbs_le_sum_natAbs μ₂
  have hsum₁ := sA_le μ₁
  have hsum₂ := sA_le μ₂
  have hN₁ : (0 : ℤ) ≤ ((∑ i, (μ₁ i).natAbs : ℕ) : ℤ) := Nat.cast_nonneg _
  have hN₂ : (0 : ℤ) ≤ ((∑ i, (μ₂ i).natAbs : ℕ) : ℤ) := Nat.cast_nonneg _
  set qS : ℝ := (Q.x.q : ℝ) ^ S with hqS
  have hqS1 : 1 ≤ qS := one_le_pow₀ hq.le
  have hle : ∀ a : ℤ, a ≤ (S : ℤ) → (Q.x.q : ℝ) ^ a ≤ qS := fun a ha => by
    rw [hqS, ← zpow_natCast]; exact zpow_le_zpow_right₀ hq.le ha
  set X : ℝ := dd + dd⁻¹ + 1 with hX
  have hX1 : 1 ≤ X := by have := inv_nonneg.2 hdn.le; linarith
  have hRR : 1 ≤ R₀ * R₁ := one_le_mul_of_one_le_of_one_le hR₀ hR₁
  have hA0 : 0 ≤ A := by positivity
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hRR hX1
  have key : ∀ u v : ℝ, u ≤ R₀ * R₁ → 0 ≤ v → v ≤ X → u * v ≤ A := fun u v huR hv hvX =>
    mul_le_mul huR hvX hv (by positivity)
  have hdi0 : 0 ≤ dd⁻¹ := inv_nonneg.2 hdn.le
  have hR₀A : R₀ ≤ A := by simpa using key R₀ 1 (le_mul_of_one_le_right (by linarith) hR₁) zero_le_one hX1
  have hR₁A : R₁ ≤ A := by simpa using key R₁ 1 (le_mul_of_one_le_left (by linarith) hR₀) zero_le_one hX1
  have hdA : dd ≤ A := by simpa using key 1 dd hRR hdn.le (by linarith)
  have hyA : dd⁻¹ ≤ A := by simpa using key 1 dd⁻¹ hRR hdi0 (by linarith)
  have hR₀y : R₀ * dd⁻¹ ≤ A := key R₀ dd⁻¹ (le_mul_of_one_le_right (by linarith) hR₁) hdi0 (by linarith)
  have hR₁y : R₁ * dd⁻¹ ≤ A := key R₁ dd⁻¹ (le_mul_of_one_le_left (by linarith) hR₀) hdi0 (by linarith)
  set P : ℝ := A * qS with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hA1 hqS1
  have hPA : ∀ y, y ≤ A → y ≤ P := fun y hy => hy.trans (le_mul_of_one_le_right hA0 hqS1)
  have hPq : ∀ y, y ≤ qS → y ≤ P := fun y hy => hy.trans (le_mul_of_one_le_left (zero_le_one.trans hqS1) hA1)
  have hz0 : 0 < ‖(ζ : Q.x.K)‖ := norm_pos_iff.2 ζ.ne_zero
  have hzi0 : 0 < ‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖ := norm_pos_iff.2 (ζ⁻¹).ne_zero
  have hzz : ‖(ζ : Q.x.K)‖ = ‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖⁻¹ := by rw [Units.val_inv_eq_inv_val, norm_inv, inv_inv]
  have hwW : ∀ a : ℤ, (Q.x.q : ℝ) ^ (-a) * (Q.x.q : ℝ) ^ a = 1 := fun a => by
    rw [← zpow_add₀ hq0.ne', neg_add_cancel, zpow_zero]
  have hζup : ‖(ζ : Q.x.K)‖ ≤ R₀ * dd⁻¹ * (Q.x.q : ℝ) ^ (μ₂ (Fin.last r')) :=
    inv_up hz0 hdn (zpow_pos hq0 _) (hwW _) (by rw [hzz, inv_inv]; exact z1)
  have hζiup : ‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖ ≤ R₁ * dd⁻¹ * (Q.x.q : ℝ) ^ (μ₁ (Fin.last r')) :=
    inv_up hzi0 hdn (zpow_pos hq0 _) (hwW _) (by rw [← hzz]; exact z2)
  have hζP : ‖(ζ : Q.x.K)‖ ≤ P := hζup.trans
    (mul_le_mul hR₀y (hle _ (by have := hS₂ (Fin.last r'); omega)) (zpow_nonneg hq0.le _) hA0)
  have hζiP : ‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖ ≤ P := hζiup.trans
    (mul_le_mul hR₁y (hle _ (by have := hS₁ (Fin.last r'); omega)) (zpow_nonneg hq0.le _) hA0)
  have ha₁ : EB (aI Q.D μ₁ k₁) P := entry_bound_aI Q.D μ₁ k₁ fun i => hPq _ (hle _ (by have := hS₁ i; omega))
  have ha₂ : EB (aI Q.D μ₂ k₂) P := entry_bound_aI Q.D μ₂ k₂ fun i => hPq _ (hle _ (by have := hS₂ i; omega))
  have hda₁ : ‖(aI Q.D μ₁ k₁).det‖⁻¹ ≤ P := by
    rw [norm_det_aI, ← _root_.zpow_neg, neg_neg]; exact hPq _ (hle _ (by omega))
  have hda₂ : ‖(aI Q.D μ₂ k₂).det‖⁻¹ ≤ P := by
    rw [norm_det_aI, ← _root_.zpow_neg, neg_neg]; exact hPq _ (hle _ (by omega))
  obtain ⟨bG₁, bG₂⟩ := hbd P hP1 (hPA _ hdA) (hPA _ hyA) hζP hζiP (hPA _ hR₀A) (hPA _ hR₁A) ha₁ ha₂ hda₁ hda₂
  have hAβ : A ^ (4 * (r' + 1) + 9) ≤ (Q.x.q : ℝ) ^ β := ((le_max_left _ _).trans hβ.le)
  have hX₁ : (R₀ * dd⁻¹) ^ (m + 1) / δ₀ ≤ (Q.x.q : ℝ) ^ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ.le
  have hX₂ : (R₁ * dd⁻¹) ^ (m + 1) / δ₁ ≤ (Q.x.q : ℝ) ^ β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hβ.le
  have hPR : P ^ (4 * (r' + 1) + 9) ≤ (Q.x.q : ℝ) ^ ((4 * (r' + 1) + 9) * S + β) := by
    calc P ^ (4 * (r' + 1) + 9) = A ^ (4 * (r' + 1) + 9) * (Q.x.q : ℝ) ^ (S * (4 * (r' + 1) + 9)) := by
          rw [hP, mul_pow, hqS, ← pow_mul]
      _ ≤ (Q.x.q : ℝ) ^ β * (Q.x.q : ℝ) ^ (S * (4 * (r' + 1) + 9)) :=
          mul_le_mul_of_nonneg_right hAβ (by positivity)
      _ = (Q.x.q : ℝ) ^ ((4 * (r' + 1) + 9) * S + β) := by rw [pow_add, mul_comm S]; ring
  have hup : ∀ y, y ≤ P ^ (3 * (r' + 1) + 8) → y ≤ (Q.x.q : ℝ) ^ ((4 * (r' + 1) + 9) * S + β) :=
    fun y hy => hy.trans ((pow_le_pow_right₀ hP1 (by omega)).trans hPR)
  have hdet : ‖Mx.det‖ = (Q.x.q : ℝ) ^ (∑ i, μ₁ i - ∑ i, μ₂ i) := by
    rw [hMx, det_mul, det_mul, det_nonsing_inv, hG₁, hG₂, G_det Q hrn.le, G_det Q hrn.le, det_orbitPoint_of_le Q hrn.le, mul_one,
      norm_mul, Ring.inverse_eq_inv', norm_inv, norm_det_aI, norm_det_aI, ← _root_.zpow_neg, ← zpow_add₀ hq0.ne']
    congr 1; ring
  have hd₀ := hδ₀C _ hζ
  rw [det_smul, Fintype.card_fin, norm_mul, norm_pow, hdet] at hd₀
  have hd₁ := hδ₁C _ ⟨_, hζ, rfl⟩
  simp only at hd₁
  rw [hinvζ, det_smul, Fintype.card_fin, norm_mul, norm_pow, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, hdet,
    ← _root_.zpow_neg] at hd₁
  refine ⟨?_, ?_, ?_⟩
  · have := expo hq hδ₁ hzi0.le (by positivity) hζiup hd₁ hX₂
    push_cast at this; exact this
  · have := expo (a := ∑ i, μ₂ i - ∑ i, μ₁ i) hq hδ₀ hz0.le (by positivity) hζup
      (by rw [neg_sub]; exact hd₀) hX₁
    push_cast at this; exact this
  intro R
  have hai : EB (aI Q.D μ₁ k₁)⁻¹ (P * P ^ (r' + 1)) := by
    simpa using inv_bd ha₁ hP1 hda₁
  have hai₂ : EB (aI Q.D μ₂ k₂)⁻¹ (P * P ^ (r' + 1)) := by
    simpa using inv_bd ha₂ hP1 hda₂
  have hu₁ : IsUnit (aI Q.D μ₁ k₁).det := by
    refine isUnit_iff_ne_zero.2 fun e => ?_
    have := norm_det_aI Q.D μ₁ k₁; rw [e, norm_zero] at this; exact (zpow_pos hq0 _).ne' this.symm
  have hu₂ : IsUnit (aI Q.D μ₂ k₂).det := by
    refine isUnit_iff_ne_zero.2 fun e => ?_
    have := norm_det_aI Q.D μ₂ k₂; rw [e, norm_zero] at this; exact (zpow_pos hq0 _).ne' this.symm
  have hzb : ∀ (a : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (Gm : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K)
      (zz : Fin (r' + 1) → Q.x.K) (i : Fin (r' + 1)), EB a⁻¹ (P * P ^ (r' + 1)) → EB Gm (P ^ (3 * (r' + 1) + 8)) →
      zz i = ∑ j, a⁻¹ i j * Gm ⟨j.val, by omega⟩ ⟨r' + 1, hrn⟩ → ‖zz i‖ ≤ R := fun a Gm zz i ha hG e => by
    rw [e]
    refine (norm_sum_le_of_forall_norm_le₄ _ _ (by positivity) fun j _ => ?_).trans hPR
    rw [norm_mul]
    calc _ ≤ (P * P ^ (r' + 1)) * P ^ (3 * (r' + 1) + 8) :=
          mul_le_mul (ha i j) (hG _ _) (norm_nonneg _) (by positivity)
      _ = P ^ (4 * (r' + 1) + 9) := by ring
  refine ⟨fun i => ⟨hzb _ _ _ i hai bG₁ (pz Q p.1 p.2.1.1 p.2.1.2 _ z.1 hrn hu₁ i),
      hzb _ _ _ i hai₂ bG₂ (pz Q 0 p.2.2.1 p.2.2.2 _ z.2 hrn hu₂ i)⟩, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · rw [pA Q p.1 p.2.1.1 p.2.1.2 _ z.1 hrn.le t]; exact hup _ (bG₁ _ _)
  · rw [pB Q p.1 p.2.1.1 p.2.1.2 _ z.1 hrn.le t]; exact hup _ (bG₁ _ _)
  · rw [pZ Q p.1 p.2.1.1 p.2.1.2 _ z.1 hrn.le t]; exact hup _ (bG₁ _ _)
  · rw [pB Q 0 p.2.2.1 p.2.2.2 _ z.2 hrn.le t]; exact hup _ (bG₂ _ _)
  · rw [pZ Q 0 p.2.2.1 p.2.2.2 _ z.2 hrn.le t]; exact hup _ (bG₂ _ _)

end ArtinGaloisProofs.IwasawaCoordinateBounds
