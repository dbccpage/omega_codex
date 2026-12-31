import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}

theorem smul_mem_chart_of_abs_le_one (hv : IsNonarchimedean v) (L L' : IntermediateField (Qb p) F) [IsGalois L F] {y : F} (hy : y ∈ L)
    (h2 : ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y) (h3 : ∀ σ : F ≃ₐ[L] F, ∀ b ∈ L', v (σ b) = v b) :
    ∀ a ∈ ModelChart L' y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L' y := by
  intro a ha c h
  refine ⟨L'.smul_mem ha.1, isIntegral_elementSubring_of_abs_conj_le_one hv L hy h2 (isIntegral_of_forall_valuationSubring_mem fun W hW => ?_) fun σ => by rw [h3 σ _ (L'.smul_mem ha.1)]; exact h⟩
  rw [Algebra.smul_def]
  exact mul_mem (hW ⟨_, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, rfl⟩)⟩) (mem_valuationSubring_of_isIntegral₆ ha.2 W fun r => hW ⟨r.1, u3_R_S y r.2⟩)

theorem inv_one_add_mem_of_abs_lt_one (hv : IsNonarchimedean v) (W : ValuationSubring F) (hm : ∀ a, v a < 1 → a ∈ W) {u : F} (hu : v u < 1) :
    (1 + u)⁻¹ ∈ W := by
  have h1 : v (1 + u) = 1 := by
    have := d1_eq hv (a := 1) (b := 1 + u) (by
      rw [map_one, show (1 : F) - (1 + u) = -u by ring, v.map_neg]; exact hu)
    rw [this, map_one]
  have h0 : 1 + u ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
  have e : (1 + u)⁻¹ = 1 + (-u) * (1 + u)⁻¹ := by field_simp; ring
  rw [e]
  refine add_mem (one_mem _) (hm _ ?_)
  rw [map_mul, map_inv₀, h1, inv_one, mul_one, v.map_neg]; exact hu

theorem exists_mem_lr_abs_sub_lt_one (hv : IsNonarchimedean v) (L' : IntermediateField (Qb p) F) {x y : F} (hy : y = x ∨ y = x⁻¹)
    (hU : ∀ h ∈ L', (∀ W, IsSpecialFibrePoint₂ p v W → y ∈ W → h ∈ W) → ∃ a ∈ ModelChart L' y, v (a - h) < 1)
    (W : ValuationSubring F) (hW : IsSpecialFibrePoint₂ p v W) (hyW : y ∈ W) {a d0 : F} (ha : a ∈ L') (haW : a ∈ W) (hd : d0 ∈ L') (h0 : d0 ≠ 0) (hdW : d0 ∈ W)
    (hdi : d0⁻¹ ∈ W) (hr : ∀ W', IsSpecialFibrePoint₂ p v W' → y ∈ W' → d0 ∈ W' ∧ a * d0 ∈ W') : ∃ b ∈ ModelLocalRing L' x W, v (a - b) < 1 := by
  obtain ⟨d, hdC, hd1⟩ := hU d0 hd fun W' h1 h2 => (hr W' h1 h2).1
  obtain ⟨n, hnC, hn1⟩ := hU (a * d0) (L'.mul_mem ha hd) fun W' h1 h2 => (hr W' h1 h2).2
  have vd0 : v d0 = 1 := by
    have h1 := hW.1 _ hdW
    have h2 := hW.1 _ hdi
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (v.pos h0)).1 h2)
  have d00 : d0 ≠ 0 := fun h => by rw [h, map_zero] at vd0; exact zero_ne_one vd0
  have hu : v ((d - d0) * d0⁻¹) < 1 := by rw [map_mul, map_inv₀, vd0, inv_one, mul_one]; exact hd1
  have ed : d = d0 * (1 + (d - d0) * d0⁻¹) := by field_simp; ring
  have vd : v d = 1 := by
    have := d1_eq hv (a := d0) (b := d) (by rw [vd0, v.map_sub]; exact hd1)
    rw [this, vd0]
  have d0' : d ≠ 0 := fun h => by rw [h, map_zero] at vd; exact zero_ne_one vd
  have hdW' : d ∈ W := by
    have : d = d0 + (d - d0) := by ring
    rw [this]; exact add_mem hdW (hW.2.1 _ hd1)
  have hdi' : d⁻¹ ∈ W := by
    rw [ed, mul_inv]; exact mul_mem hdi (inv_one_add_mem_of_abs_lt_one hv W hW.2.1 hu)
  have hval : W.valuation d = 1 := by
    refine le_antisymm ((W.valuation_le_one_iff _).2 hdW') ?_
    have := (W.valuation_le_one_iff _).2 hdi'
    rw [map_inv₀] at this
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 d0'))).1 this
  refine ⟨n * d⁻¹, ⟨y, hyW, hy, d, hdC, hval, by rw [mul_assoc, inv_mul_cancel₀ d0', mul_one]; exact hnC⟩, ?_⟩
  have e : a - n * d⁻¹ = (a * (d - d0) - (n - a * d0)) * d⁻¹ := by field_simp; ring
  rw [e, map_mul, map_inv₀, vd, inv_one, mul_one, sub_eq_add_neg]
  refine lt_of_le_of_lt (hv _ _) (max_lt ?_ (by rw [v.map_neg]; exact hn1))
  rw [map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right (hW.1 _ haW) (v.nonneg _) hd1
end

def UGc : Prop := ForallUnramifiedInertiaFreeCovering fun p _ _ _ _ v _ _ L' x => ∀ W, IsSpecialFibrePoint₂ p v W → ∀ a ∈ L', a ∈ W → ∃ b ∈ ModelLocalRing L' x W, v (a - b) < 1
def UGf : Prop := ForallUnramifiedInertiaFreeCovering fun p _ F _ _ v _ L L' _ => ∀ (σ : F ≃ₐ[L] F) W, IsSpecialFibrePoint₂ p v W → (∀ a ∈ L', σ a ∈ W ↔ a ∈ W) →
  ∀ a ∈ L', v a ≤ 1 → v (σ a - a) < 1

theorem ug_of_u1_u3_ugc_ugf (u1 : U1) (u3 : U3) (hC : UGc) (hF : UGf) : UnramifiedCoveringsAreGood := by
  intro p _ F _ _ v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ
  have h1 := (u1 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ).1
  have h3 := u3 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ
  have h4 := hC p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ
  have h5 := hF p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ
  have hxL : x ∈ L := hGd.1.1.1
  refine ⟨⟨h1, fun y hy => ?_, h4⟩, hLL, fun σ => ⟨fun a ha => ⟨(hσ σ).1 a ha, h3 σ a ha⟩, fun W hW hk =>
    (hσ σ).2 (h5 σ W hW hk)⟩⟩
  have hyL : y ∈ L := by
    rcases hy with rfl | rfl
    · exact hxL
    · exact L.inv_mem hxL
  exact smul_mem_chart_of_abs_le_one hv L L' hyL (hGd.2.1 y hy) h3
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
