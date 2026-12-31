import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.WhittakerFunctions.LargeRootDecay

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem bound (k1d : InducedSpaceStability) {P : List CharacterEntry} {c : 𝕜} (hc : c ≠ 0) {l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries P)
    (hl : ∀ f ∈ NormalisedPrincipalSeries P, ∀ y, Uni y → l (fun x => f (x * y)) = ek (c * SymmetricFunctions.sup 0 y) * l f) {N0 r : ℕ} {A0 : ℝ}
    (h0 : ∀ G ∈ NormalisedPrincipalSeries P, ∀ B, PBk N0 G B → ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖l (fun x => G (x * g))‖ ≤ A0 * B * C ^ r)
    (A δ : ℕ → ℝ)
    (hAδ : ∀ N, 0 < δ N ∧ ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) P, ∀ B (y : GL (Fin n) 𝕜) (ε : ℝ),
      0 ≤ ε → ε ≤ δ N → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk (N + 1) f B →
        PBk N (fun x : GL (Fin n) 𝕜 => f (x * y) - f x) (A N * ε * B))
    (hA0 : 0 ≤ A0) (hA : ∀ N, 0 ≤ A N) (N : ℕ) {C1 : ℝ} (hC1 : 1 ≤ C1) {Bm : ℝ} (hBm : PBk (N0 + N * n) f Bm)
    (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) (ho1 : HasEntriesBoundedBy C1 o) :
    ‖l (fun x => f (x * (dg t * o)))‖ * ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N ≤
      A0 * (C1 ^ r * (Bm * (1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ (N * n) +
        (∏ k ∈ Finset.range (N * n), A (N0 + k)) * (C1 ^ 2 * ‖x0 c‖) ^ (N * n) * Bm)) * hgt t ^ r := by
  have hBm' := derivBound_constant_nonneg hBm
  have hB0 : PBk N0 f Bm := PBk_of_order_le hBm (Nat.le_add_right _ _)
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hAδ (N0 + k)).1.le
  have hK : 0 ≤ ∏ k ∈ Finset.range (N * n), A (N0 + k) := Finset.prod_nonneg fun k _ => hA _
  have hCg : 1 ≤ C1 * hgt t := one_le_mul_of_one_le_of_one_le hC1 (one_le_torusHeight₂ t)
  have hh : 0 ≤ hgt t := by linarith [one_le_torusHeight₂ t]
  have hC0 : 0 ≤ C1 := by linarith
  have hcard : (Finset.univ.filter fun i : Fin n => i.val + 1 < n).card ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hX := norm_nonneg (l fun x => f (x * (dg t * o)))
  by_cases norms_le_uniformBound : ∃ i : Fin n, i.val + 1 < n ∧ 1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k) < ‖(rt t i).val‖
  · obtain ⟨i0, hi0, hT0⟩ := norms_le_uniformBound
    obtain ⟨i, hiS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i : Fin n => i.val + 1 < n)
      (fun i => ‖(rt t i).val‖) ⟨i0, by simp [hi0]⟩
    have hi : i.val + 1 < n := (Finset.mem_filter.1 hiS).2
    have hM : 1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k) < ‖(rt t i).val‖ :=
      hT0.trans_le (hmax i0 (by simp [hi0]))
    have hM1 : 1 ≤ ‖(rt t i).val‖ := by linarith
    have hδ : ∀ k < N * n, C1 ^ 2 * ‖x0 c‖ / ‖(rt t i).val‖ ≤ δ (N0 + k) := by
      intro k hk
      have hd := (hAδ (N0 + k)).1
      have h1 : C1 ^ 2 * ‖x0 c‖ / δ (N0 + k) ≤ ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k) :=
        Finset.single_le_sum (f := fun k => C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))
          (fun k _ => div_nonneg (by positivity) (hAδ (N0 + k)).1.le) (Finset.mem_range.2 hk)
      have h2 : C1 ^ 2 * ‖x0 c‖ / δ (N0 + k) < ‖(rt t i).val‖ := by linarith
      rw [div_lt_iff₀ hd] at h2
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hcl := core_large k1d hc hf hl h0 A δ hAδ t o hC1 ho1 i hi (N * n) hBm hδ
    have hP : ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N ≤ (2 * ‖(rt t i).val‖) ^ (N * n) := by
      calc ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N
          ≤ ∏ _j : Fin n with _j.val + 1 < n, (2 * ‖(rt t i).val‖) ^ N :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
              pow_le_pow_left₀ (by positivity) (by linarith [hmax j hj]) N
        _ = ((2 * ‖(rt t i).val‖) ^ N) ^ (Finset.univ.filter fun i : Fin n => i.val + 1 < n).card := Finset.prod_const _
        _ ≤ ((2 * ‖(rt t i).val‖) ^ N) ^ n := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hcard
        _ = (2 * ‖(rt t i).val‖) ^ (N * n) := by rw [← pow_mul]
    have hq : (C1 ^ 2 * ‖x0 c‖ / ‖(rt t i).val‖) ^ (N * n) * ‖(rt t i).val‖ ^ (N * n) = (C1 ^ 2 * ‖x0 c‖) ^ (N * n) := by
      rw [← mul_pow]; congr 1; field_simp
    calc ‖l fun x => f (x * (dg t * o))‖ * ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N
        ≤ ‖l fun x => f (x * (dg t * o))‖ * (2 * ‖(rt t i).val‖) ^ (N * n) := mul_le_mul_of_nonneg_left hP hX
      _ = (‖l fun x => f (x * (dg t * o))‖ * 2 ^ (N * n)) * ‖(rt t i).val‖ ^ (N * n) := by rw [mul_pow]; ring
      _ ≤ (A0 * ((∏ k ∈ Finset.range (N * n), A (N0 + k)) * (C1 ^ 2 * ‖x0 c‖ / ‖(rt t i).val‖) ^ (N * n) * Bm) * (C1 * hgt t) ^ r) *
            ‖(rt t i).val‖ ^ (N * n) := mul_le_mul_of_nonneg_right hcl (by positivity)
      _ = A0 * (C1 ^ r * ((∏ k ∈ Finset.range (N * n), A (N0 + k)) *
            ((C1 ^ 2 * ‖x0 c‖ / ‖(rt t i).val‖) ^ (N * n) * ‖(rt t i).val‖ ^ (N * n)) * Bm)) * hgt t ^ r := by
          rw [mul_pow]; ring
      _ ≤ _ := by
          rw [hq]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hA0)
            (by positivity)
          have : 0 ≤ Bm * (1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ (N * n) :=
            mul_nonneg hBm' (by positivity)
          linarith
  · push Not at norms_le_uniformBound
    have hP : ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N ≤
        (1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ (N * n) := by
      calc ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N
          ≤ ∏ _j : Fin n with _j.val + 1 < n, (1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ N :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
              pow_le_pow_left₀ (by positivity) (by linarith [norms_le_uniformBound j (Finset.mem_filter.1 hj).2]) N
        _ = _ := Finset.prod_const _
        _ ≤ ((1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ N) ^ n :=
            pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hcard
        _ = _ := by rw [← pow_mul]
    have hs := h0 f hf Bm hB0 _ _ hCg (Bn_mul_hgt_dg_mul ho1 hC0)
    calc ‖l fun x => f (x * (dg t * o))‖ * ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N
        ≤ ‖l fun x => f (x * (dg t * o))‖ * (1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ (N * n) :=
          mul_le_mul_of_nonneg_left hP hX
      _ ≤ A0 * Bm * (C1 * hgt t) ^ r *
            (1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ (N * n) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
      _ = A0 * (C1 ^ r * (Bm * (1 + (1 + ∑ k ∈ Finset.range (N * n), C1 ^ 2 * ‖x0 c‖ / δ (N0 + k))) ^ (N * n)))
            * hgt t ^ r := by rw [mul_pow]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hA0)
            (by positivity)
          have : 0 ≤ (∏ k ∈ Finset.range (N * n), A (N0 + k)) * (C1 ^ 2 * ‖x0 c‖) ^ (N * n) * Bm := by positivity
          linarith

end GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
