import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunction.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

section U8B
variable {F : Type} [Field F]

theorem legendre_equation_of_coords₂ {lam : F} {p : Pt lam} {x y : F} (h : HasAffineCoordinates₂ p x y) : y ^ 2 = x * (x - 1) * (x - lam) := by
  obtain ⟨hn, -⟩ := h
  have := (WeierstrassCurve.Affine.equation_iff _ _).1 hn.1
  simp only [LegendreAffineCurve] at this
  linear_combination this

theorem legendre_nonsingular_of_equation₂ {lam x y : F} (h2 : (2 : F) ≠ 0) (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (he : y ^ 2 = x * (x - 1) * (x - lam)) : (LegendreAffineCurve lam).Nonsingular x y := by
  have hΔ : (LegendreAffineCurve lam).Δ ≠ 0 := by
    have : (LegendreAffineCurve lam).Δ = 16 * lam ^ 2 * (lam - 1) ^ 2 := by
      simp only [LegendreAffineCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    rw [this]
    have h16 : (16 : F) = 2 ^ 4 := by norm_num
    rw [h16]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h0)) (pow_ne_zero _ (sub_ne_zero.2 h1))
  refine (equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 ((WeierstrassCurve.Affine.equation_iff _ _).2 ?_)
  simp only [LegendreAffineCurve]
  linear_combination he

theorem point_eq_of_coords_eq₂ {lam : F} {p p' : Pt lam} {x y : F} (h : HasAffineCoordinates₂ p x y) (h' : HasAffineCoordinates₂ p' x y) : p = p' := by
  obtain ⟨hn, rfl⟩ := h
  obtain ⟨hn', rfl⟩ := h'
  rfl

theorem coords_some_of_eq {lam x y x' y' : F} (h : (LegendreAffineCurve lam).Nonsingular x y) (hx : x = x') (hy : y = y') :
    HasAffineCoordinates₂ (Point.some x y h) x' y' := by
  subst hx hy
  exact ⟨h, rfl⟩


theorem coords_sub_two_torsion {lam : F} (h1 : lam ≠ 1) {P P' : Pt lam} (hP : HasAffineCoordinates₂ P lam 0) (hP' : HasAffineCoordinates₂ P' 1 0) :
    HasAffineCoordinates₂ (P - P') 0 0 := by
  obtain ⟨hn, rfl⟩ := hP
  obtain ⟨hn', rfl⟩ := hP'
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne h1]
  apply coords_some_of_eq
  · rw [slope_of_X_ne h1]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, LegendreAffineCurve]
    ring
  · rw [slope_of_X_ne h1]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY, LegendreAffineCurve]
    ring

theorem coords_add_of_line_through_origin {lam w xt yt xq yq : F} (hw : w ≠ 0) (ht : xt = -w * yt) (hq : xq = -w * yq)
    (et : yt ^ 2 = xt * (xt - 1) * (xt - lam)) (eq : yq ^ 2 = xq * (xq - 1) * (xq - lam))
    (hne : xt ≠ xq) (ht0 : xt ≠ 0) (hq0 : xq ≠ 0) {T Q : Pt lam} (hT : HasAffineCoordinates₂ T xt yt) (hQ : HasAffineCoordinates₂ Q xq yq) :
    HasAffineCoordinates₂ (T + Q) 0 0 := by
  obtain ⟨hn, rfl⟩ := hT
  obtain ⟨hn', rfl⟩ := hQ
  rw [Point.add_of_X_ne hne]
  have e1 : xt = w ^ 2 * (xt - 1) * (xt - lam) :=
    mul_left_cancel₀ ht0 (by linear_combination (xt - w * yt) * ht + w ^ 2 * et)
  have e2 : xq = w ^ 2 * (xq - 1) * (xq - lam) :=
    mul_left_cancel₀ hq0 (by linear_combination (xq - w * yq) * hq + w ^ 2 * eq)
  have key : w ^ 2 * (xt + xq - 1 - lam) = 1 :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination e2 - e1)
  have hy : yt - yq ≠ 0 := fun h => hne (by rw [ht, hq, sub_eq_zero.1 h])
  have hs : (yt - yq) / (xt - xq) = -w⁻¹ := by
    rw [div_eq_iff (sub_ne_zero.2 hne), ht, hq]
    field_simp
    ring
  have hX : (LegendreAffineCurve lam).addX xt xq ((LegendreAffineCurve lam).slope xt xq yt yq) = 0 := by
    rw [slope_of_X_ne hne, hs]
    simp only [WeierstrassCurve.Affine.addX, LegendreAffineCurve]
    have : xt + xq - 1 - lam = (w ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right key
    linear_combination -this
  apply coords_some_of_eq _ hX
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, hX]
  rw [slope_of_X_ne hne, hs, ht]
  simp only [LegendreAffineCurve]
  field_simp
  ring

theorem coords_sub_of_chord {lam x₀ y₀ x₁ y₁ xq yq : F} (hx : x₁ ≠ x₀) (hq0 : xq ≠ x₀) (hq1 : xq ≠ x₁)
    (e0 : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - lam)) (e1 : y₁ ^ 2 = x₁ * (x₁ - 1) * (x₁ - lam))
    (eq : yq ^ 2 = xq * (xq - 1) * (xq - lam)) (hl : (xq - x₀) * (y₁ + y₀) = (x₁ - x₀) * (yq + y₀))
    {p₀ p₁ : Pt lam} (h₀ : HasAffineCoordinates₂ p₀ x₀ y₀) (h₁ : HasAffineCoordinates₂ p₁ x₁ y₁) : HasAffineCoordinates₂ (p₀ - p₁) xq yq := by
  obtain ⟨hn, rfl⟩ := h₀
  obtain ⟨hn', rfl⟩ := h₁
  have hsub : Point.some x₀ y₀ hn - Point.some x₁ y₁ hn' = -(Point.some x₁ y₁ hn' + -Point.some x₀ y₀ hn) := by
    abel
  rw [hsub, Point.neg_some, Point.add_of_X_ne' hx, neg_neg]
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 hx
  obtain ⟨s, hsdef⟩ : ∃ s, s = (y₁ + y₀) / (x₁ - x₀) := ⟨_, rfl⟩
  have hs : s * (x₁ - x₀) = y₁ + y₀ := by rw [hsdef]; field_simp
  have hyq : yq = s * (xq - x₀) - y₀ := by
    apply mul_left_cancel₀ hx'
    linear_combination -hl - (xq - x₀) * hs
  have hsl : (LegendreAffineCurve lam).slope x₁ x₀ y₁ ((LegendreAffineCurve lam).negY x₀ y₀) = s := by
    rw [slope_of_X_ne hx]
    simp only [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
    rw [hsdef]; ring
  have hF0 : x₀ * (x₀ - 1) * (x₀ - lam) - (s * (x₀ - x₀) - y₀) ^ 2 = 0 := by linear_combination -e0
  have hF1 : x₁ * (x₁ - 1) * (x₁ - lam) - (s * (x₁ - x₀) - y₀) ^ 2 = 0 := by
    rw [show s * (x₁ - x₀) - y₀ = y₁ by linear_combination hs]; linear_combination -e1
  have hFq : xq * (xq - 1) * (xq - lam) - (s * (xq - x₀) - y₀) ^ 2 = 0 := by
    rw [← hyq]; linear_combination -eq
  have key : (x₁ - x₀) * ((xq - x₀) * (xq - x₁) * (xq - (s ^ 2 + 1 + lam - x₁ - x₀))) = 0 := by
    linear_combination (x₁ - x₀) * hFq + (xq - x₁) * hF0 - (xq - x₀) * hF1
  have hr : xq = s ^ 2 + 1 + lam - x₁ - x₀ := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hx'
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (sub_eq_zero.1 h) hq0
      · exact absurd (sub_eq_zero.1 h) hq1
    · exact sub_eq_zero.1 h
  have hX : (LegendreAffineCurve lam).addX x₁ x₀ s = xq := by
    simp only [WeierstrassCurve.Affine.addX, LegendreAffineCurve]; rw [hr]; ring
  apply coords_some_of_eq
  · rw [hsl, hX]
  · rw [hsl]
    simp only [WeierstrassCurve.Affine.negAddY, hX]
    linear_combination -hyq - hs

end U8B

section U8C
theorem norm_pt_sub_one_le₂ {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1)) (z : S) :
    ‖L.pt j z - 1‖ ≤ ‖z‖ := by
  set g : LaurentCoefficientFamily r S := Pi.single j (Pi.single (-1) z) with hg
  have hb : ∀ j' i, ‖g j' i‖ ≤ ‖z‖ := by
    intro j' i
    by_cases h1 : j' = j <;> by_cases h2 : i = -1 <;> simp [hg, h1, h2]
  have hex : ∃ x, L.co x = g := (L.rg g).2 ⟨⟨‖z‖, hb⟩, fun j' =>
    tendsto_const_nhds.congr' (Filter.eventually_atBot.2 ⟨-2, fun i hi => by
      have h2 : i ≠ -1 := by omega
      by_cases h1 : j' = j <;> simp [hg, h1, h2]⟩)⟩
  have hco : L.co (L.of g) = g := Classical.epsilon_spec hex
  have hn : ‖L.of g‖ ≤ ‖z‖ := (L.nr _ ‖z‖ (norm_nonneg _)).2 fun j' i => by rw [hco]; exact hb j' i
  simp only [Lr.pt]
  rw [← hg, sub_sub_cancel_left, norm_neg]
  exact hn

theorem class_one_eq_zero {K : Type} [NormedCommRing K] (C : Ce K) : C.cl 1 = 0 := by
  simp [Ce.cl]
end U8C

section U8D
theorem chordFunctionClassFormula_of_factorisation (hG : G1) (h1 : ChordFunctionFactorisation) : ChordFunctionClassFormula := by
  intro l f _ k ρ R Ω κ _ _ _ P b a ε E xs x y hxs1 hxs2 hxs3 hco hxA hyA hEq
  obtain ⟨-, hSs, -, -, ⟨c, hcj, hcr⟩, hW, hGa⟩ := E.ok
  have hOk := hSs.1
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hmem := b.ok.2.2.1
  have hunit : ∀ d : b.O, b.r d ≠ 0 → ‖b.j (d : Ω)‖ = 1 := by
    intro d hd
    obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r d (Ne.isUnit hd)
    have e1 : ‖b.j ((u : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u : b.O).2
    have e2 : ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u⁻¹ : b.Oˣ).1.2
    have e3 : ‖b.j ((u : b.O) : Ω)‖ * ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one, norm_one]
    rw [← hu]
    nlinarith [norm_nonneg (b.j ((u : b.O) : Ω)), norm_nonneg (b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)),
      mul_nonneg (norm_nonneg (b.j ((u : b.O) : Ω))) (sub_nonneg.2 e2)]
  have hla1 : ‖(E.la : ℂ_[l])‖ = 1 := by
    rw [← hcj]; exact hunit c (by rw [hcr]; exact hOk.2.1)
  have hla2 : ‖(E.la : ℂ_[l]) - 1‖ = 1 := by
    have := hunit (c - 1) (by rw [map_sub, map_one, hcr]; exact sub_ne_zero.2 hOk.2.2)
    have e : b.j ((c - 1 : b.O) : Ω) = b.j c - 1 := by simp
    rwa [e, hcj] at this
  have h2n : ‖(2 : ℂ_[l])‖ = 1 := by
    have := hunit (1 + 1) (by rw [map_add, map_one, one_add_one_eq_two]; exact hOk.1)
    rw [show ((1 + 1 : b.O) : Ω) = 1 + 1 from rfl, map_add, map_one, one_add_one_eq_two] at this
    exact this
  have h2ne : (2 : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at h2n; exact zero_ne_one h2n
  have hlz : (E.la : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1
  have hlo : (E.la : ℂ_[l]) ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  have hι : E.C.ι = (IntegerSubring₃ k).subtype := E.V.md.1
  have hιla : E.C.ι E.la = E.la.1 := by rw [hι]; rfl
  obtain ⟨-, hD⟩ := hG (IntegerSubring₃ k) ℂ_[l] E.K E.D E.C E.la hW inferInstance h2n (by rw [hιla]; exact hla1)
    (by rw [hιla]; exact hla2)
  rw [hιla] at hD
  have hadd : ∀ g ∈ E.C.toCe.G 1, ∀ g' ∈ E.C.toCe.G 1, E.γ (g + g') = E.γ g + E.γ g' := hGa.2.1
  have γ0 : E.γ 0 = 0 := by
    have := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    simpa using this
  have γneg : ∀ g ∈ E.C.toCe.G 1, E.γ (-g) = -E.γ g := fun g hg => by
    have := hadd g hg (-g) (neg_mem hg)
    rw [add_neg_cancel, γ0] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  refine ⟨0, one_pos, ?_⟩
  intro p₀ p₁ x₀ y₀ x₁ y₁ h₀ h₁ hx0 hy0 hx hy
  have e0 := legendre_equation_of_coords₂ h₀
  have e1 := legendre_equation_of_coords₂ h₁
  by_cases hxx : x₁ = x₀
  · have hyy : y₁ = y₀ := by
      have hsq : (y₁ - y₀) * (y₁ + y₀) = 0 := by rw [hxx] at e1; linear_combination e1 - e0
      rcases mul_eq_zero.1 hsq with h | h
      · exact sub_eq_zero.1 h
      · exfalso
        have h' : y₁ - y₀ = -(2 * y₀) := by linear_combination h
        rw [h', norm_neg, norm_mul, h2n, hy0, one_mul] at hy
        exact lt_irrefl _ hy
    have hp : p₁ = p₀ := point_eq_of_coords_eq₂ h₁ (by rw [hxx, hyy]; exact h₀)
    refine ⟨0, zero_mem _, by rw [γ0, hp, sub_self], ?_⟩
    have hep1 : ep E.toSv x y x₀ y₀ x₁ y₁ = 1 := by
      simp only [ep, hxx, sub_self, zero_div, map_zero, zero_mul, sub_zero]
    rw [hep1, class_one_eq_zero, add_zero]
    exact zero_mem _
  · obtain ⟨w, xq, yq, hw0, hw1, hcl, hqe, hqw, hq1, hl⟩ :=
      h1 l f k ρ R Ω κ P b a ε E xs x y hxs1 hxs2 hxs3 hco hxA hyA hEq x₀ y₀ x₁ y₁ hx0 hy0 hx hy hxx
    have hpt : ‖E.C.pt 0 w - 1‖ ≤ ‖w‖ := norm_pt_sub_one_le₂ E.C.toLr 0 w
    have hclG : E.C.toCe.cl (E.C.pt 0 w) ∈ E.C.toCe.G ‖w‖ :=
      AddSubgroup.subset_closure ⟨_, ⟨lt_of_le_of_lt hpt hw1, hpt⟩, rfl⟩
    have hclG1 := class_filtration_mono _ hw1.le hclG
    obtain ⟨xt, yt, hT, htw⟩ := hGa.2.2.2 w hw0 hw1
    set t := E.γ (E.C.toCe.cl (E.C.pt 0 w)) with htdef
    have htE : t ∈ NearOriginSubgroup E.la.1 ‖w‖ := by
      have hm : t ∈ (E.γ '' (E.C.toCe.G ‖w‖ : Set _)) := ⟨_, hclG, rfl⟩
      rw [hGa.2.2.1 _ (norm_nonneg _)] at hm
      exact hm
    have hx1n : ‖x₁‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max x₀ (x₁ - x₀)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hx0 hx.le)
    have hq0 : xq ≠ x₀ := fun h => by rw [h] at hq1; linarith
    have hq1' : xq ≠ x₁ := fun h => by rw [h] at hq1; linarith
    have hd_ns := legendre_nonsingular_of_equation₂ h2ne hlz hlo hqe
    have hdco : HasAffineCoordinates₂ (Point.some xq yq hd_ns) xq yq := ⟨hd_ns, rfl⟩
    have hdd : p₀ - p₁ = Point.some xq yq hd_ns :=
      point_eq_of_coords_eq₂ (coords_sub_of_chord hxx hq0 hq1' e0 e1 hqe hl h₀ h₁) hdco
    have hT0 : ∀ δ, 0 ≤ δ → δ < 1 → ∀ T : Pt E.la.1, HasAffineCoordinates₂ T 0 0 → T ∉ NearOriginSubgroup E.la.1 δ := by
      intro δ hδ0 hδ T hT' hTm
      have hnP : (LegendreAffineCurve E.la.1).Nonsingular E.la.1 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
      have hnP' : (LegendreAffineCurve E.la.1).Nonsingular 1 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
      have hsub := coords_sub_two_torsion hlo (⟨hnP, rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP) E.la.1 0)
        (⟨hnP', rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP') 1 0)
      have hPT := point_eq_of_coords_eq₂ hsub hT'
      rw [← hPT] at hTm
      have := ((hD δ hδ _ _ E.la.1 0 1 0 ⟨hnP, rfl⟩ ⟨hnP', rfl⟩ hla1.le hδ0).1 hTm).1
      rw [hla2] at this
      linarith
    set δ1 := max ‖x₁ - x₀‖ ‖y₁ - y₀‖ with hδ1
    have hdE : p₀ - p₁ ∈ NearOriginSubgroup E.la.1 δ1 :=
      (hD δ1 (max_lt hx hy) p₀ p₁ x₀ y₀ x₁ y₁ h₀ h₁ hx0 (le_max_of_le_left (norm_nonneg _))).2
        ⟨by rw [norm_sub_rev]; exact le_max_left _ _, by rw [norm_sub_rev]; exact le_max_right _ _⟩
    have hδ2 : max ‖w‖ δ1 < 1 := max_lt hw1 (max_lt hx hy)
    have hδ20 : 0 ≤ max ‖w‖ δ1 := le_max_of_le_left (norm_nonneg _)
    have ht2 : t ∈ NearOriginSubgroup E.la.1 (max ‖w‖ δ1) := nearOriginSubgroup_mono₃ _ (le_max_left _ _) htE
    have hd2 : Point.some xq yq hd_ns ∈ NearOriginSubgroup E.la.1 (max ‖w‖ δ1) :=
      hdd ▸ nearOriginSubgroup_mono₃ _ (le_max_right _ _) hdE
    have htd : t = Point.some xq yq hd_ns := by
      by_contra hne
      have hxtq : xt ≠ xq := by
        intro h
        apply hne
        have hyq : yt = yq := by
          have : -w * yt = -w * yq := by rw [← htw, ← hqw, h]
          exact mul_left_cancel₀ (neg_ne_zero.2 hw0) this
        rw [h, hyq] at hT
        exact point_eq_of_coords_eq₂ hT hdco
      have hxt0 : xt ≠ 0 := by
        intro h
        have hyt : yt = 0 := by
          have : -w * yt = 0 := by rw [← htw, h]
          exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hw0)
        rw [h, hyt] at hT
        exact hT0 _ hδ20 hδ2 t hT ht2
      have hxq0 : xq ≠ 0 := fun h => by rw [h, norm_zero] at hq1; linarith
      have hsum := coords_add_of_line_through_origin hw0 htw hqw (legendre_equation_of_coords₂ hT) hqe hxtq hxt0 hxq0 hT hdco
      exact hT0 _ hδ20 hδ2 _ hsum (add_mem ht2 hd2)
    refine ⟨-E.C.toCe.cl (E.C.pt 0 w), neg_mem hclG1, ?_, ?_⟩
    · rw [γneg _ hclG1, ← htdef, htd, ← hdd, neg_sub]
    · rw [hcl, neg_add_cancel]
      exact zero_mem _
end U8D

end PadicSections.G.LocalCurveModels
