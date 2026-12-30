import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.UnitTriples.Cocycle
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YUnit
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)}

theorem eq_zero_of_spans (hs : z.pt.Spans) (f : Mat n z.k →ₗ[z.k] z.k) (h : ∀ g, F.ε g = 1 → f (z.pt.x g).y = 0) (M : Mat n z.k) :
    f M = 0 := by
  have : LinearMap.ker f = ⊤ := top_le_iff.1 (hs ▸ Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact h g hg))
  exact LinearMap.mem_ker.1 (this ▸ Submodule.mem_top)

variable (h0 : I0 n b S ≤ z.ker) {j : Fin n}
include h0

theorem cR_eq_one_of_mul_self_eq_one (g : F.G) (h : cR z.pt j g * cR z.pt j g = 1) : cR z.pt j g = 1 := by
  set a : Y n b S := ((upt n b S).x g).y j.castSucc j.castSucc
  set c : Y n b S := ((upt n b S).x g).y j.succ j.succ
  have ha : z.pt.χ j.castSucc g = z.f a := rfl
  have hc : z.pt.χ j.succ g = z.f c := rfl
  have hc0 := χ_ne h0 j.succ g
  have : z.f ((a - c) * (a + c)) = 0 := by
    rw [map_mul, map_sub, map_add, ← ha, ← hc]
    simp only [cR] at h
    field_simp at h
    linear_combination h
  rw [map_mul, mul_eq_zero] at this
  rcases this with e | e
  · rw [map_sub, sub_eq_zero, ← ha, ← hc] at e
    rw [cR, e, div_self hc0]
  · exfalso
    have hu : IsUnit (a + c) := by
      have hm : ∀ i, ((upt n b S).x g).y i i - 1 ∈ maximalIdeal (Y n b S) := fun i => by
        simpa [GPt.coord, Frame.o] using (isLocPt_universalPoint n b S).mem (.y g i i)
      have h2 : IsUnit (2 : Y n b S) := by
        by_contra hn
        obtain ⟨u, w, hu⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm F.odd)) : IsCoprime ((2 : ℕ) : ℤ) (p : ℤ))
        have := congrArg (fun x : ℤ => (x : Y n b S)) hu
        push_cast at this
        exact (maximalIdeal.isMaximal (Y n b S)).ne_top ((Ideal.eq_top_iff_one _).2 (this ▸
          add_mem (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_left _ _ (isLocPt_universalPoint n b S).p_mem)))
      by_contra hn
      refine absurd h2 ?_
      have := (maximalIdeal (Y n b S)).sub_mem (show a + c ∈ maximalIdeal _ from hn) (add_mem (hm j.castSucc) (hm j.succ))
      rw [show a + c - (a - 1 + (c - 1)) = 2 by ring] at this
      exact this
    exact (hu.map z.f).ne_zero e

theorem exists_reg (hs : z.pt.Spans) : ∃ g, F.ε g = 1 ∧ cR z.pt j g ≠ 1 := by
  by_contra hn
  push Not at hn
  have := eq_zero_of_spans hs (Matrix.entryLinearMap z.k z.k j.castSucc j.castSucc - Matrix.entryLinearMap z.k z.k j.succ j.succ) ?_
    (Matrix.single j.castSucc j.castSucc 1)
  · simp [Matrix.single_apply, j.castSucc_lt_succ.ne, j.castSucc_lt_succ.ne'] at this
  · intro g hg
    have := (div_eq_one_iff_eq (χ_ne h0 j.succ g)).1 (hn g hg)
    simpa [GPt.χ, sub_eq_zero] using this

theorem comm_spec (u w : F.G) : cR z.pt j (u * w * u⁻¹ * w⁻¹) = 1 ∧
    cB z.pt j (u * w * u⁻¹ * w⁻¹) = cB z.pt j (u * w) - cB z.pt j (w * u) ∧
    cC z.pt j (u * w * u⁻¹ * w⁻¹) * cR z.pt j (w * u) = cC z.pt j (u * w) - cC z.pt j (w * u) := by
  have e : u * w * u⁻¹ * w⁻¹ * (w * u) = u * w := by group
  have hR : cR z.pt j (u * w * u⁻¹ * w⁻¹) = 1 := by
    have := cR_ne_zero (j := j) h0 u; have := cR_ne_zero (j := j) h0 w
    simp only [cR_map_mul h0, cR_map_inv h0]; field_simp
  refine ⟨hR, ?_, ?_⟩
  · have := offDiagonalCocycle_mul (j := j) h0 (u * w * u⁻¹ * w⁻¹) (w * u)
    rw [e, hR] at this; linear_combination -this
  · have := cC_mul (j := j) h0 (u * w * u⁻¹ * w⁻¹) (w * u)
    rw [e] at this; linear_combination -this

theorem exists_cB_ne_zero (hs : z.pt.Spans) : ∃ u, F.ε u = 1 ∧ cR z.pt j u = 1 ∧ cB z.pt j u ≠ 0 := by
  obtain ⟨s, hse, hsR⟩ := exists_reg (j := j) h0 hs
  by_contra hn
  push Not at hn
  set β := cB z.pt j s / (cR z.pt j s - 1)
  have := eq_zero_of_spans hs (Matrix.entryLinearMap z.k z.k j.castSucc j.succ -
    β • (Matrix.entryLinearMap z.k z.k j.castSucc j.castSucc - Matrix.entryLinearMap z.k z.k j.succ j.succ)) ?_
    (Matrix.single j.castSucc j.succ 1)
  · simp [Matrix.single_apply, j.castSucc_lt_succ.ne, j.castSucc_lt_succ.ne'] at this
  · intro g hg
    obtain ⟨a, c, -⟩ := comm_spec (j := j) h0 g s
    have := hn _ (by simp [map_mul, map_inv, hg, hse]) a
    rw [c, offDiagonalCocycle_mul h0, offDiagonalCocycle_mul h0] at this
    have hs1 := sub_ne_zero.2 hsR
    have hl := χ_ne h0 j.succ g
    have hg1 : cB z.pt j g = β * (cR z.pt j g - 1) := by
      simp only [β]; field_simp; linear_combination -this
    simp only [cB, cR, GPt.χ] at hg1
    simp only [GPt.χ] at hl
    field_simp at hg1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply, smul_eq_mul]
    linear_combination hg1

theorem exists_cC (hs : z.pt.Spans) : ∃ u, F.ε u = 1 ∧ cR z.pt j u = 1 ∧ cC z.pt j u ≠ 0 := by
  obtain ⟨s, hse, hsR⟩ := exists_reg (j := j) h0 hs
  by_contra hn
  push Not at hn
  set γ := cC z.pt j s / (cR z.pt j s - 1)
  have := eq_zero_of_spans hs (Matrix.entryLinearMap z.k z.k j.succ j.castSucc -
    γ • (Matrix.entryLinearMap z.k z.k j.castSucc j.castSucc - Matrix.entryLinearMap z.k z.k j.succ j.succ)) ?_
    (Matrix.single j.succ j.castSucc 1)
  · simp [Matrix.single_apply, j.castSucc_lt_succ.ne, j.castSucc_lt_succ.ne'] at this
  · intro g hg
    obtain ⟨a, -, c⟩ := comm_spec (j := j) h0 g s
    rw [hn _ (by simp [map_mul, map_inv, hg, hse]) a, zero_mul, cC_mul h0, cC_mul h0] at c
    have hs1 := sub_ne_zero.2 hsR
    have hl := χ_ne h0 j.succ g
    have hg1 : cC z.pt j g = γ * (cR z.pt j g - 1) := by
      simp only [γ]; field_simp; linear_combination -c
    simp only [cC, cR, GPt.χ] at hg1
    simp only [GPt.χ] at hl
    field_simp at hg1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply, smul_eq_mul]
    linear_combination hg1

theorem exists_theta_ne (hs : z.pt.Spans) (η : F.G → z.k) (hη : ∀ g h, η (g * h) = η g + η h) :
    ∃ g, F.ε g = 1 ∧ cR z.pt j g ≠ 1 ∧ theta z.pt j g ≠ η g := by
  by_contra hn
  push Not at hn
  obtain ⟨g, hge, hgR⟩ := exists_reg (j := j) h0 hs
  obtain ⟨u, hue, huR, hu⟩ : ∃ u, F.ε u = 1 ∧ cR z.pt j u = 1 ∧ cB z.pt j u ≠ 0 ∧ cC z.pt j u ≠ 0 := by
    obtain ⟨u, a, c, d⟩ := exists_cB_ne_zero (j := j) h0 hs
    obtain ⟨w, a', c', d'⟩ := exists_cC (j := j) h0 hs
    by_cases h1 : cC z.pt j u = 0
    · by_cases h2 : cB z.pt j w = 0
      · exact ⟨u * w, by simp [map_mul, a, a'], by rw [cR_map_mul h0, c, c', one_mul],
          by rw [offDiagonalCocycle_mul h0, c, h2]; simpa using d, by rw [cC_mul h0, c', h1]; simpa using d'⟩
      · exact ⟨w, a', c', h2, d'⟩
    · exact ⟨u, a, c, d, h1⟩
  obtain ⟨w, hw⟩ : ∃ w, w = g * u * g⁻¹ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = u * w * u⁻¹ * w⁻¹ := ⟨_, rfl⟩
  have hwe : F.ε w = 1 := by simp [hw, map_mul, map_inv, hue, hge]
  have hhe : F.ε h = 1 := by simp [hh, map_mul, map_inv, hue, hwe]
  have hgne := cR_ne_zero (j := j) h0 g
  have hwR : cR z.pt j w = 1 := by rw [hw]; simp only [cR_map_mul h0, cR_map_inv h0, huR]; field_simp
  obtain ⟨hR, hB, hC⟩ := comm_spec (j := j) h0 u w
  rw [← hh] at hR hB hC
  simp only [offDiagonalCocycle_mul h0, cC_mul h0, cR_map_mul h0, huR, hwR] at hB hC
  have hB' : cB z.pt j h = 0 := hB.trans (by ring)
  have hC' : cC z.pt j h = 0 := by linear_combination hC
  have hη0 : η h = 0 := by
    have e := hη h (w * u)
    rw [show h * (w * u) = u * w by rw [hh]; group, hη u w, hη w u] at e
    linear_combination -e
  have hE : cE z.pt j h = cC z.pt j u * cB z.pt j w - cC z.pt j w * cB z.pt j u := by
    have e := cE_mul_eq_add (j := j) h0 h (w * u)
    rw [show h * (w * u) = u * w by rw [hh]; group, cE_mul_eq_add h0 u w, cE_mul_eq_add h0 w u, hC'] at e
    linear_combination -e
  have hgh : cR z.pt j (g * h) ≠ 1 := by rwa [cR_map_mul h0, hR, mul_one]
  have key := hn (g * h) (by simp [map_mul, hge, hhe]) hgh
  have k1 := hn g hge hgR
  rw [hη, hη0, add_zero, ← k1] at key
  simp only [theta, cE_mul_eq_add h0, cC_mul h0, offDiagonalCocycle_mul h0, cR_map_mul h0, hR, hB', hC', mul_zero, add_zero, mul_one] at key
  have hz : cE z.pt j h = 0 := by linear_combination key
  rw [hz] at hE
  rw [hw] at hE
  simp only [offDiagonalCocycle_mul h0, cC_mul h0, cR_map_mul h0, cB_inv_eq_neg_div h0, cC_inv h0, cR_map_inv h0, huR] at hE
  field_simp at hE
  have h2 : cC z.pt j u * cB z.pt j u * (cR z.pt j g * cR z.pt j g - 1) = 0 := by linear_combination -hE
  rcases mul_eq_zero.1 h2 with e | e
  · exact (mul_ne_zero hu.2 hu.1) e
  · exact hgR (cR_eq_one_of_mul_self_eq_one h0 g (sub_eq_zero.1 e))

end ArtinAllFieldsProofs.YUnit
