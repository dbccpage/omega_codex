import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.TermwiseTraces
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.NearbySums
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXW
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem norm_eq_one_of_residue_ne_zero₂ (d : b.O) (hd : b.r d ≠ 0) : ‖b.j d‖ = 1 := by
  have := b.ok.1.2.2
  obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r d (isUnit_iff_ne_zero.2 hd)
  have h1 : ‖b.j d‖ ≤ 1 := (b.ok.2.2.1 _).1 d.2
  have h2 : ‖b.j ((u⁻¹ : b.Oˣ) : b.O)‖ ≤ 1 := (b.ok.2.2.1 _).1 ((u⁻¹ : b.Oˣ) : b.O).2
  have e : (((u⁻¹ : b.Oˣ) : b.O) : Ω) = ((d : Ω))⁻¹ := by
    exact (map_units_inv b.O.toSubring.subtype u).trans (by rw [hu]; rfl)
  rw [e, map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖b.j d‖ := by
    rcases (norm_nonneg (b.j d)).lt_or_eq with h | h
    · exact h
    · rw [← h, inv_zero] at h2
      exfalso
      have hd0 : (d : Ω) ≠ 0 := fun h0 => hd (by rw [show d = 0 from Subtype.ext h0, map_zero])
      exact (norm_ne_zero_iff.2 ((map_ne_zero b.j).2 hd0)) h.symm
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)
theorem place_value_unique₄ {Q : HPlace Ω F} {z : F} {c c' : Ω} (h : Val Q z c) (h' : Val Q z c') : c = c' := by
  by_contra hne
  have hv : Q.1.valuation (algebraMap Ω F (c' - c)) < 1 := by
    have : algebraMap Ω F (c' - c) = (z - algebraMap Ω F c) - (z - algebraMap Ω F c') := by rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [valuation_algebraMap_eq_one_of_ne_zero₇ Q _ (sub_ne_zero.2 (Ne.symm hne))] at hv
  exact lt_irrefl _ hv
theorem constPoint_zeroZero_coords {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (ha : a ≠ 0) :
    HasAffineCoordinates₂ (ct a (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha)) : PtL a L) 0 0 := by
  have ha' : algebraMap K L a ≠ 0 := by simpa using ha
  have hc1 : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha)) (0 : K) 0 := by unfold HasAffineCoordinates₂; exact ⟨_, rfl⟩
  have hc2 : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero _ ha') : PtL a L) (0 : L) 0 := by unfold HasAffineCoordinates₂; exact ⟨_, rfl⟩
  have hex : ∃ P' : PtL a L, ∃ x y x' y', HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero a ha)) x y ∧
      algebraMap K L x = x' ∧ algebraMap K L y = y' ∧ HasAffineCoordinates₂ P' x' y' := ⟨_, 0, 0, 0, 0, hc1, map_zero _, map_zero _, hc2⟩
  unfold ct im
  rw [dif_pos hex]
  obtain ⟨x, y, x', y', ⟨h', hP⟩, hx, hy, hco⟩ := hex.choose_spec
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hP
  rw [← hP.1, map_zero] at hx
  rw [← hP.2, map_zero] at hy
  rw [← hx, ← hy] at hco
  exact hco
theorem exists_lift_near_sum_points (hAP : SumsOfMapsOnDiscsStatement) (M : GaussModel b F) (c₀ : b.O) (hOk : IsLegendreParameter (b.r c₀)) (hE : LegendreBallCoordinates.EbC (b.j c₀)) (h0' : b.j c₀ ≠ 0) (h1' : b.j c₀ ≠ 1)
    (hn0 : ‖b.j c₀‖ = 1) (hn1 : ‖b.j c₀ - 1‖ = 1) (h2n : ‖(2 : ℂ_[l])‖ = 1) (i₀ : Fin M.n) {n : ℕ} (us : Fin n → PtL (b.r c₀) (M.Fb i₀))
    (xs ys : Fin n → F) (x' y' : F) (δ : ℝ) (hδ : δ < 1) (hL : ∀ s, M.LiftsAffineCoordinates _ i₀ (us s) (xs s) (ys s)) (hL' : M.LiftsAffineCoordinates _ i₀ (∑ s, us s) x' y') :
    ∃ δ₁ < (1 : ℝ), ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ Pr : Fin n → Pt (b.j c₀), (∀ s, IsNearValues b Q (xs s) (ys s) δ (Pr s)) →
      IsNearValues b Q x' y' δ₁ (∑ s, Pr s) := by
  obtain ⟨δA, hδA, hev⟩ := hAP l Ω κ F b M c₀ n i₀ us xs ys x' y' hOk hL hL'
  have hδ₁ : max (max δ δA) 0 < 1 := max_lt (max_lt hδ hδA) zero_lt_one
  refine ⟨max (max δ δA) 0, hδ₁, hev.mono fun W hW Q hQ Pr hPr => ?_⟩
  have hδ0 : 0 ≤ max (max δ δA) 0 := le_max_right _ _
  have hA : δA ≤ max (max δ δA) 0 := (le_max_right δ δA).trans (le_max_left _ _)
  have hD : δ ≤ max (max δ δA) 0 := (le_max_left δ δA).trans (le_max_left _ _)
  obtain ⟨p, hp, hpsum⟩ := hW Q hQ
  have hpp : ∀ s ∈ Finset.univ, p s - Pr s ∈ NearOriginSubgroup (b.j c₀) (max (max δ δA) 0) := by
    intro s _
    obtain ⟨c, c', X, Y, hvc, hvc', hco, h1, h2⟩ := hp s
    obtain ⟨d, d', X', Y', hvd, hvd', hco', h1', h2'⟩ := hPr s
    have e1 : (c : Ω) = d := place_value_unique₄ hvc hvd
    have e2 : (c' : Ω) = d' := place_value_unique₄ hvc' hvd'
    rw [← e1] at h1'
    rw [← e2] at h2'
    exact LegendreBallCoordinates.near_sub hE hδ₁ hδ0 ((b.ok.2.2.1 _).1 c.2) hco hco' (h1.trans hA) (h2.trans hA) (h1'.trans hD) (h2'.trans hD)
  obtain ⟨e, e', X₀, Y₀, hve, hve', hco0, g1, g2⟩ := hpsum
  obtain ⟨x'', y'', hco'', k1, k2⟩ := LegendreBallCoordinates.repl hE h0' h1' hn0 hn1 h2n hδ₁ hδ0 Finset.univ p Pr ((b.ok.2.2.1 _).1 e.2) hco0
    (g1.trans hA) (g2.trans hA) hpp
  exact ⟨e, e', x'', y'', hve, hve', hco'', k1, k2⟩
end PXW
theorem termMulPrimePower_holds (hAP : SumsOfMapsOnDiscsStatement) (hG0 : G0) (hL0 : L0) (hL2 : L2) (hG1 : G1) : TermMulPrimePower := by
  intro l _ Ω κ F _ _ _ _ b M c₀ i₀ u x y δ R T k hOk hδ hT hL hR
  have hn0 : ‖b.j c₀‖ = 1 := norm_eq_one_of_residue_ne_zero₂ c₀ hOk.2.1
  have hn1 : ‖b.j c₀ - 1‖ = 1 := by
    have : b.j c₀ - 1 = b.j ((c₀ - 1 : b.O) : Ω) := by simp
    rw [this]
    exact norm_eq_one_of_residue_ne_zero₂ _ (by rw [map_sub, map_one]; exact sub_ne_zero.2 hOk.2.2)
  have h2n : ‖(2 : ℂ_[l])‖ = 1 := by
    have e2 : ((1 + 1 : b.O) : Ω) = 2 := by push_cast; norm_num
    rw [show (2 : ℂ_[l]) = b.j ((1 + 1 : b.O) : Ω) by rw [e2, map_ofNat]]
    exact norm_eq_one_of_residue_ne_zero₂ _ (by rw [map_add, map_one, one_add_one_eq_two]; exact hOk.1)
  have h0' : b.j c₀ ≠ 0 := fun h => by rw [h, norm_zero] at hn0; exact zero_ne_one hn0
  have h1' : b.j c₀ ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hn1; exact zero_ne_one hn1
  have hE : LegendreBallCoordinates.EbC (b.j c₀) := LegendreBallCoordinates.legendre_ball_coord_of hG0 hL0 hL2 hG1 _ hn0 hn1 h2n
  have hδ' : max δ 0 < 1 := max_lt hδ zero_lt_one
  have hR' : ∀ W ∉ T, ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ P, R Q P → IsNearValues b Q x y (max δ 0) P :=
    fun W hW Q hQ P hP => np_of_radius_le (hR W hW Q hQ P hP) (le_max_left _ _)
  have hlift : ∀ w : PtL (b.r c₀) (M.Fb i₀), w ≠ 0 → ∃ x' y', M.LiftsAffineCoordinates _ i₀ w x' y' := by
    intro w hw
    obtain ⟨X, Y, hXY, rfl⟩ : ∃ X Y h, w = WeierstrassCurve.Affine.Point.some X Y h := by
      cases w with
      | zero => exact absurd rfl hw
      | some X Y h => exact ⟨X, Y, h, rfl⟩
    obtain ⟨⟨x₀, hx₀⟩, ex⟩ := (M.rd i₀).2.2.1 X
    obtain ⟨⟨y₀, hy₀⟩, ey⟩ := (M.rd i₀).2.2.1 Y
    refine ⟨x₀, y₀, hx₀, hy₀, ?_⟩
    rw [red_eq_residue_of_mem₃ M i₀ x₀ hx₀, red_eq_residue_of_mem₃ M i₀ y₀ hy₀, ex, ey]
    unfold HasAffineCoordinates₂
    exact ⟨hXY, rfl⟩
  by_cases hu : l ^ k • u = 0
  · set c0L : PtL (b.r c₀) (M.Fb i₀) := ct (b.r c₀) (WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero (b.r c₀) hOk.2.1))
    have hc0 : c0L ≠ 0 := constPoint_zeroZero_ne_zero _ hOk.2.1
    let us : Fin (l ^ k + 1) → PtL (b.r c₀) (M.Fb i₀) := Fin.lastCases c0L (fun _ => u)
    let xs : Fin (l ^ k + 1) → F := Fin.lastCases 0 (fun _ => x)
    let ys : Fin (l ^ k + 1) → F := Fin.lastCases 0 (fun _ => y)
    have hsum : ∑ s, us s = c0L := by
      rw [Fin.sum_univ_castSucc]
      simp only [us, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hu, zero_add]
    obtain ⟨x', y', hL'⟩ := hlift _ hc0
    have hLs : ∀ s, M.LiftsAffineCoordinates _ i₀ (us s) (xs s) (ys s) := by
      intro s
      refine Fin.lastCases ?_ (fun j => ?_) s
      · simp only [us, xs, ys, Fin.lastCases_last]
        refine ⟨(M.V i₀).zero_mem, (M.V i₀).zero_mem, ?_⟩
        rw [gaussModel_red_zero₃]
        exact constPoint_zeroZero_coords _ hOk.2.1
      · simp only [us, xs, ys, Fin.lastCases_castSucc]
        exact hL
    obtain ⟨δ₁, hδ₁, hev⟩ := exists_lift_near_sum_points hAP M c₀ hOk hE h0' h1' hn0 hn1 h2n i₀ us xs ys x' y' (max δ 0) hδ' hLs (hsum ▸ hL')
    have hfin : {W : HPlace κ (M.Fb i₀) | ¬ (∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ Pr : Fin (l ^ k + 1) → Pt (b.j c₀), (∀ s, IsNearValues b Q (xs s) (ys s) (max δ 0) (Pr s)) → IsNearValues b Q x' y' δ₁ (∑ s, Pr s))}.Finite := Filter.eventually_cofinite.1 hev
    set p₁ : Pt (b.j c₀) := WeierstrassCurve.Affine.Point.some 0 0 (legendre_nonsingular_zero_zero (b.j c₀) h0')
    refine ⟨c0L, x', y', p₁, δ₁, T ∪ {W : HPlace κ (M.Fb i₀) | ¬ (∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ Pr : Fin (l ^ k + 1) → Pt (b.j c₀), (∀ s, IsNearValues b Q (xs s) (ys s) (max δ 0) (Pr s)) → IsNearValues b Q x' y' δ₁ (∑ s, Pr s))}, hδ₁, hT.union hfin, hL', ?_⟩
    intro W hW Q hQ P hP
    have hW1 : W ∉ T := fun h => hW (Or.inl h)
    have hW2 : (∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ Pr : Fin (l ^ k + 1) → Pt (b.j c₀), (∀ s, IsNearValues b Q (xs s) (ys s) (max δ 0) (Pr s)) → IsNearValues b Q x' y' δ₁ (∑ s, Pr s)) := not_not.1 fun h => hW (Or.inr h)
    have hp₁ : IsNearValues b Q (0 : F) 0 (max δ 0) p₁ := by
      refine ⟨0, 0, 0, 0, ?_, ?_, by unfold HasAffineCoordinates₂; exact ⟨_, rfl⟩, by simp, by simp⟩
      · show Q.1.valuation ((0 : F) - algebraMap Ω F ((0 : b.O) : Ω)) < 1
        simp
      · show Q.1.valuation ((0 : F) - algebraMap Ω F ((0 : b.O) : Ω)) < 1
        simp
    have := hW2 Q hQ (Fin.lastCases p₁ fun _ => P) (fun s => by
      refine Fin.lastCases ?_ (fun j => ?_) s
      · simp only [xs, ys, Fin.lastCases_last]; exact hp₁
      · simp only [xs, ys, Fin.lastCases_castSucc]; exact hR' W hW1 Q hQ P hP)
    rw [Fin.sum_univ_castSucc] at this
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · obtain ⟨x', y', hL'⟩ := hlift _ hu
    have hsum : ∑ _s : Fin (l ^ k), u = l ^ k • u := by simp
    obtain ⟨δ₁, hδ₁, hev⟩ := exists_lift_near_sum_points hAP M c₀ hOk hE h0' h1' hn0 hn1 h2n i₀ (fun _ : Fin (l ^ k) => u) (fun _ => x) (fun _ => y)
      x' y' (max δ 0) hδ' (fun _ => hL) (hsum ▸ hL')
    have hfin : {W : HPlace κ (M.Fb i₀) | ¬ (∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ Pr : Fin (l ^ k) → Pt (b.j c₀), (∀ s, IsNearValues b Q ((fun _ : Fin (l ^ k) => x) s) ((fun _ : Fin (l ^ k) => y) s) (max δ 0) (Pr s)) → IsNearValues b Q x' y' δ₁ (∑ s, Pr s))}.Finite := Filter.eventually_cofinite.1 hev
    refine ⟨_, x', y', 0, δ₁, T ∪ {W : HPlace κ (M.Fb i₀) | ¬ (∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ Pr : Fin (l ^ k) → Pt (b.j c₀), (∀ s, IsNearValues b Q ((fun _ : Fin (l ^ k) => x) s) ((fun _ : Fin (l ^ k) => y) s) (max δ 0) (Pr s)) → IsNearValues b Q x' y' δ₁ (∑ s, Pr s))}, hδ₁, hT.union hfin, hL', ?_⟩
    intro W hW Q hQ P hP
    have hW1 : W ∉ T := fun h => hW (Or.inl h)
    have hW2 : (∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W⟩ → ∀ Pr : Fin (l ^ k) → Pt (b.j c₀), (∀ s, IsNearValues b Q ((fun _ : Fin (l ^ k) => x) s) ((fun _ : Fin (l ^ k) => y) s) (max δ 0) (Pr s)) → IsNearValues b Q x' y' δ₁ (∑ s, Pr s)) := not_not.1 fun h => hW (Or.inr h)
    have := hW2 Q hQ (fun _ => P) (fun _ => hR' W hW1 Q hQ P hP)
    have e : ∑ _s : Fin (l ^ k), P = l ^ k • P := by simp
    rw [add_zero, ← e]
    exact this
end PadicSections.G.LocalCurveModels
