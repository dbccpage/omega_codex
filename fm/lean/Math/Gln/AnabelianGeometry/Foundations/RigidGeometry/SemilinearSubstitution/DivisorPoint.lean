import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Part04
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U5Um
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {a : κ} {ε : ℤˣ}

theorem lift_coords_near_values (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) {x : F} {jj : Fin (r + 1)} (hx : x ∈ M.V (X.w jj).1) {w w' : ℂ_[l]}
    (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    ‖S.C.ev (X.ex x) jj w‖ ≤ 1 ∧ ‖S.C.ev (X.ex x) jj w - S.C.ev (X.ex x) jj w'‖ ≤ max ‖w‖ ‖w'‖ := by
  have hc : ∀ n, ‖S.C.co (X.ex x) jj n‖ ≤ 1 := ((X.xp.2.2 x).2.2.2 jj).1.1 hx
  exact ⟨norm_tsum_series_le_one hc hw, norm_tsum_series_sub_le_max hc hw hw'⟩

theorem norm_sub_le_max_of_le_of_le {A B C : ℂ_[l]} {s t : ℝ} (h1 : ‖A - B‖ ≤ s) (h2 : ‖B - C‖ ≤ t) : ‖A - C‖ ≤ max s t := by
  have : A - C = (A - B) + (B - C) := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 h2)

theorem norm_le_one_of_norm_sub_le₂ {A B : ℂ_[l]} {s : ℝ} (h1 : ‖A - B‖ ≤ s) (hs : s ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A‖ ≤ 1 := by
  have : A = (A - B) + B := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans hs) hB)

theorem divisor_point_diff_near_zero (hG1 : G1) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (σ : Au l) (hσ : Iso σ) (m : ℕ)
    (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) {i i' : Fin M.n} (hi' : ∀ z, z ∈ M.V i' ↔ s.σ z ∈ M.V i)
    {x y x' y' : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hx' : x' ∈ M.V i') (hy' : y' ∈ M.V i')
    {p p' : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {δ δ' η : ℝ}
    (hp0 : ∀ jj, (X.w jj).1 ≠ i → p jj = 0)
    (hp1 : ∀ jj, (X.w jj).1 = i → ∀ w, ‖w‖ < 1 → ∃ x0 y0, HasAffineCoordinates₂ (p jj w) x0 y0 ∧
      ‖x0 - S.C.ev (X.ex x) jj w‖ ≤ δ ∧ ‖y0 - S.C.ev (X.ex y) jj w‖ ≤ δ)
    (hq0 : ∀ jj, (X.w jj).1 ≠ i' → p' jj = 0)
    (hq1 : ∀ jj, (X.w jj).1 = i' → ∀ w, ‖w‖ < 1 → ∃ x0 y0, HasAffineCoordinates₂ (p' jj w) x0 y0 ∧
      ‖x0 - S.C.ev (X.ex x') jj w‖ ≤ δ' ∧ ‖y0 - S.C.ev (X.ex y') jj w‖ ≤ δ')
    (hρl : (l : ℝ)⁻¹ ≤ ρ) (hρη : ρ ≤ η) (hδη : δ ≤ η) (hδ'η : δ' ≤ η) (hη1 : η < 1) (hδ0 : 0 ≤ δ) (hδ'0 : 0 ≤ δ')
    (hla : ‖E.la.1 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m E.la.1‖ ≤ η)
    {jq j1 : Fin (r + 1)} {zq z1 z0 : Ω} (hzq : ‖b.j zq‖ < 1) (hz1 : ‖b.j z1‖ < 1) (hz0 : ‖b.j z0‖ < 1)
    (hpq : HPlace.push s (X.Q jq zq) = X.Q j1 z1)
    (hev : (X.w jq).1 = i' → (X.w j1).1 = i ∧
      S.C.ev (X.ex x') jq (b.j zq) = RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (S.C.ev (X.ex x) j1 (b.j z1)) ∧
      S.C.ev (X.ex y') jq (b.j zq) = RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (S.C.ev (X.ex y) j1 (b.j z1)) ∧
      S.C.ev (X.ex x') jq 0 = RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (S.C.ev (X.ex x) j1 (b.j z0)) ∧
      S.C.ev (X.ex y') jq 0 = RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m (S.C.ev (X.ex y) j1 (b.j z0))) :
    p' jq (b.j zq) - p' jq 0 ∈ NearOriginSubgroup E.la.1 1 ∧ p j1 (b.j z1) - p j1 (b.j z0) ∈ NearOriginSubgroup E.la.1 1 ∧
      ‖tc (p' jq (b.j zq) - p' jq 0) - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m
        (tc (p j1 (b.j z1) - p j1 (b.j z0)))‖ ≤ η := by
  have hT := norm_symm_apply_of_isometry σ hσ
  have hTc := isNormContracting_frobeniusTwistMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom hT m
  have hW := E.ok.2.2.2.2.2.1
  obtain ⟨hln1, hln2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E
  have hEι : E.C.ι E.la = E.la.1 := by rw [E.V.md.1]; rfl
  have hEn1 : ‖E.C.ι E.la‖ = 1 := by rw [hEι]; exact hln1
  have hEn2 : ‖E.C.ι E.la - 1‖ = 1 := by rw [hEι]; exact hln2
  have hEbc := (sub_mem_nearOriginSubgroup_iff_coords E.C hG1 hW inferInstance h2n hEn1 hEn2 hEι).2
  have hEb : ∀ {P1 P0 : Pt E.la.1} {x1 y1 x0 y0 : ℂ_[l]} {θ : ℝ}, HasAffineCoordinates₂ P1 x1 y1 → HasAffineCoordinates₂ P0 x0 y0 → ‖x1‖ ≤ 1 → 0 ≤ θ → θ < 1 →
      ‖x1 - x0‖ ≤ θ → ‖y1 - y0‖ ≤ θ → P1 - P0 ∈ NearOriginSubgroup E.la.1 1 := by
    intro P1 P0 x1 y1 x0 y0 θ c1 c0 hx1 hθ0 hθ1 hdx hdy
    exact nearOriginSubgroup_mono₃ E.la.1 hθ1.le ((hEbc θ hθ1 P1 P0 x1 y1 x0 y0 c1 c0 hx1 hθ0).2 ⟨hdx, hdy⟩)
  have hδ1 : δ < 1 := lt_of_le_of_lt hδη hη1
  have hδ'1 : δ' < 1 := lt_of_le_of_lt hδ'η hη1
  by_cases hjq : (X.w jq).1 = i'
  · obtain ⟨hj1, e1, e2, e3, e4⟩ := hev hjq
    obtain ⟨x1, y1, c1, ex1, ey1⟩ := hp1 j1 hj1 _ hz1
    obtain ⟨x0, y0, c0, ex0, ey0⟩ := hp1 j1 hj1 _ hz0
    obtain ⟨X1, Y1, C1, eX1, eY1⟩ := hq1 jq hjq _ hzq
    obtain ⟨X0, Y0, C0, eX0, eY0⟩ := hq1 jq hjq 0 (by simp)
    have hxV : x ∈ M.V (X.w j1).1 := hj1 ▸ hx
    have hyV : y ∈ M.V (X.w j1).1 := hj1 ▸ hy
    have hx'V : x' ∈ M.V (X.w jq).1 := hjq ▸ hx'
    have hy'V : y' ∈ M.V (X.w jq).1 := hjq ▸ hy'
    obtain ⟨hevx1, hdx10⟩ := lift_coords_near_values S X hxV hz1 hz0
    obtain ⟨hevx0, -⟩ := lift_coords_near_values S X hxV hz0 hz1
    obtain ⟨hevy1, hdy10⟩ := lift_coords_near_values S X hyV hz1 hz0
    obtain ⟨hevy0, -⟩ := lift_coords_near_values S X hyV hz0 hz1
    have h00 : ‖(0 : ℂ_[l])‖ < 1 := by simp
    obtain ⟨hevX1, hdX10⟩ := lift_coords_near_values S X hx'V hzq h00
    obtain ⟨hevY1, hdY10⟩ := lift_coords_near_values S X hy'V hzq h00
    set θ := max δ (max ‖b.j z1‖ ‖b.j z0‖) with hθd
    have hθ0 : 0 ≤ θ := le_max_of_le_left hδ0
    have hθ1 : θ < 1 := max_lt hδ1 (max_lt hz1 hz0)
    have hdx : ‖x1 - x0‖ ≤ θ := by
      have := norm_sub_le_max_of_le_of_le (norm_sub_le_max_of_le_of_le ex1 hdx10) (show ‖S.C.ev (X.ex x) j1 (b.j z0) - x0‖ ≤ δ by rw [norm_sub_rev]; exact ex0)
      exact this.trans (max_le (max_le (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    have hdy : ‖y1 - y0‖ ≤ θ := by
      have := norm_sub_le_max_of_le_of_le (norm_sub_le_max_of_le_of_le ey1 hdy10) (show ‖S.C.ev (X.ex y) j1 (b.j z0) - y0‖ ≤ δ by rw [norm_sub_rev]; exact ey0)
      exact this.trans (max_le (max_le (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    have hx1 : ‖x1‖ ≤ 1 := norm_le_one_of_norm_sub_le₂ ex1 hδ1.le hevx1
    have hx0 : ‖x0‖ ≤ 1 := norm_le_one_of_norm_sub_le₂ ex0 hδ1.le hevx0
    have hy1 : ‖y1‖ ≤ 1 := norm_le_one_of_norm_sub_le₂ ey1 hδ1.le hevy1
    have hy0 : ‖y0‖ ≤ 1 := norm_le_one_of_norm_sub_le₂ ey0 hδ1.le hevy0
    have hsl := fun {A B : ℂ_[l]} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) => norm_frobeniusTwistMap_sub_le _ hT m hA hB
    have eXa : ‖X1 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m x1‖ ≤ η := by
      rw [e1] at eX1
      exact (norm_sub_le_max_of_le_of_le eX1 (hsl hevx1 hx1)).trans (max_le hδ'η (by rw [norm_sub_rev]; exact ex1.trans hδη))
    have eYa : ‖Y1 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m y1‖ ≤ η := by
      rw [e2] at eY1
      exact (norm_sub_le_max_of_le_of_le eY1 (hsl hevy1 hy1)).trans (max_le hδ'η (by rw [norm_sub_rev]; exact ey1.trans hδη))
    have eXb : ‖X0 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m x0‖ ≤ η := by
      rw [e3] at eX0
      exact (norm_sub_le_max_of_le_of_le eX0 (hsl hevx0 hx0)).trans (max_le hδ'η (by rw [norm_sub_rev]; exact ex0.trans hδη))
    have eYb : ‖Y0 - RingHomPrimePowerMap (σ.symm : ℂ_[l] ≃+* ℂ_[l]).toRingHom m y0‖ ≤ η := by
      rw [e4] at eY0
      exact (norm_sub_le_max_of_le_of_le eY0 (hsl hevy0 hy0)).trans (max_le hδ'η (by rw [norm_sub_rev]; exact ey0.trans hδη))
    set θ' := max δ' (max ‖b.j zq‖ ‖(0 : ℂ_[l])‖) with hθ'd
    have hθ'0 : 0 ≤ θ' := le_max_of_le_left hδ'0
    have hθ'1 : θ' < 1 := max_lt hδ'1 (max_lt hzq h00)
    have hdX : ‖X1 - X0‖ ≤ θ' := by
      have := norm_sub_le_max_of_le_of_le (norm_sub_le_max_of_le_of_le eX1 hdX10) (show ‖S.C.ev (X.ex x') jq 0 - X0‖ ≤ δ' by rw [norm_sub_rev]; exact eX0)
      exact this.trans (max_le (max_le (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    have hdY : ‖Y1 - Y0‖ ≤ θ' := by
      have := norm_sub_le_max_of_le_of_le (norm_sub_le_max_of_le_of_le eY1 hdY10) (show ‖S.C.ev (X.ex y') jq 0 - Y0‖ ≤ δ' by rw [norm_sub_rev]; exact eY0)
      exact this.trans (max_le (max_le (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    have hX1 : ‖X1‖ ≤ 1 := norm_le_one_of_norm_sub_le₂ eX1 hδ'1.le hevX1
    refine ⟨hEb C1 C0 hX1 hθ'0 hθ'1 hdX hdY, hEb c1 c0 hx1 hθ0 hθ1 hdx hdy, ?_⟩
    exact norm_param_sub_frobeniusTwistMap_le _ hT m hρl hρη hη1 hθ1 h2n hln1 hln2 hla c1 c0 C1 C0 hx1 hx0 hdx hdy eXa eYa eXb eYb
  · have hpq0 : p' jq = 0 := hq0 jq hjq
    have hj1 : (X.w j1).1 ≠ i := by
      intro h
      have e := disc_index_eq_of_push_eq X s he hzq hz1 hpq
      rw [e] at h
      exact hjq (component_eq_of_valuationRing_comap X s he hi' jq h)
    have hp00 : p j1 = 0 := hp0 j1 hj1
    simp only [hpq0, hp00, Pi.zero_apply, sub_self, pointParameter_zero, hTc.1, norm_zero]
    exact ⟨zero_mem _, zero_mem _, le_trans hδ0 hδη⟩

end U5Um
end PadicSections.G.LocalCurveModels
