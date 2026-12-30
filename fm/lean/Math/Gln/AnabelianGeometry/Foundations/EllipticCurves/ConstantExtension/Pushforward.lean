import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.NoPrimePowerTorsion
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ConstantExtensionPoints
section Q
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem valuation_eq_one_of_inv_mem₃ (V : ValuationSubring E) {z : E} (hz0 : z ≠ 0) (hz : z ∈ V) (hz' : z⁻¹ ∈ V) : V.valuation z = 1 := by
  have h1 := (V.valuation_le_one_iff z).mpr hz
  have h2 := (V.valuation_le_one_iff z⁻¹).mpr hz'
  refine le_antisymm h1 ?_
  have e : V.valuation z * V.valuation z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
  calc (1 : _) = V.valuation z * V.valuation z⁻¹ := e.symm
    _ ≤ V.valuation z * 1 := by gcongr
    _ = V.valuation z := mul_one _

theorem valuation_const_eq_one₃ (Q : HPlace k E) {c : k} (hc : c ≠ 0) : Q.1.valuation (algebraMap k E c) = 1 :=
  valuation_eq_one_of_inv_mem₃ Q.1 ((map_ne_zero _).mpr hc) (Q.2.1 c) (by rw [← map_inv₀]; exact Q.2.1 _)

theorem place_val_unique₂ (Q : HPlace k E) {f : E} {c c' : k} (h : Val Q f c) (h' : Val Q f c') : c = c' := by
  by_contra hne
  have e : algebraMap k E (c' - c) = (f - algebraMap k E c) - (f - algebraMap k E c') := by rw [map_sub]; ring
  have := valuation_const_eq_one₃ Q (sub_ne_zero.mpr (Ne.symm hne))
  rw [e] at this
  have hlt := lt_of_le_of_lt (Q.1.valuation.map_sub _ _) (max_lt h h')
  rw [this] at hlt; exact lt_irrefl _ hlt

theorem mem_valuationSubring_of_val (Q : HPlace k E) {f : E} {c : k} (h : Val Q f c) : f ∈ Q.1 := by
  have h1 : f - algebraMap k E c ∈ Q.1 := (Q.1.valuation_le_one_iff _).mp h.le
  have := Q.1.add_mem _ _ h1 (Q.2.1 c); simpa using this

theorem pointValue_eq_some {a : k} (u : PtL a E) (Q : HPlace k E) {x y : E} {c d : k} (hu : HasAffineCoordinates₂ u x y)
    (hc : Val Q x c) (hd : Val Q y d) (hn : (LegendreAffineCurve a).Nonsingular c d) : vp a u Q = .some c d hn := by
  have hex : ∃ P' : Pt a, ∃ x0 y0 x1 y1, HasAffineCoordinates₂ u x0 y0 ∧ Val Q x0 x1 ∧ Val Q y0 y1 ∧ HasAffineCoordinates₂ P' x1 y1 :=
    ⟨.some c d hn, x, y, c, d, hu, hc, hd, ⟨hn, rfl⟩⟩
  unfold vp im; rw [dif_pos hex]
  obtain ⟨x0, y0, x1, y1, h0, s1, s2, ⟨h1, e1⟩⟩ := hex.choose_spec
  rw [e1]
  obtain ⟨rfl, rfl⟩ := coords_unique₄ h0 hu
  obtain rfl := place_val_unique₂ Q s1 hc; obtain rfl := place_val_unique₂ Q s2 hd; rfl

theorem pointValue_eq_zero_of_not_nonsingular {a : k} (u : PtL a E) (Q : HPlace k E) {x y : E} (hu : HasAffineCoordinates₂ u x y)
    (hno : ∀ c d, Val Q x c → Val Q y d → ¬ (LegendreAffineCurve a).Nonsingular c d) : vp a u Q = 0 := by
  unfold vp im; rw [dif_neg]
  rintro ⟨P', x0, y0, x1, y1, h0, s1, s2, ⟨h1, -⟩⟩
  obtain ⟨rfl, rfl⟩ := coords_unique₄ h0 hu
  exact hno _ _ s1 s2 h1

theorem pointValue_zero {a : k} (Q : HPlace k E) : vp a (0 : PtL a E) Q = 0 := point_image_zero _ _

end Q

section T
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem algebraMap_mem_iff_of_comap_eq₂ {W : HPlace κ F} {W' : HPlace K L} (hW : W'.1.comap (algebraMap F L) = W.1) {z : F} :
    algebraMap F L z ∈ W'.1 ↔ z ∈ W.1 := by rw [← ValuationSubring.mem_comap, hW]

theorem valuation_algebraMap_lt_one_of_comap_eq₄ {W : HPlace κ F} {W' : HPlace K L} (hW : W'.1.comap (algebraMap F L) = W.1) {z : F}
    (h : W.1.valuation z < 1) : W'.1.valuation (algebraMap F L z) < 1 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzW : z ∈ W.1 := (W.1.valuation_le_one_iff z).mp h.le
  have hzW' : algebraMap F L z ∈ W'.1 := (algebraMap_mem_iff_of_comap_eq₂ hW).mpr hzW
  by_contra hge; push Not at hge
  have h1 : W'.1.valuation (algebraMap F L z) = 1 := le_antisymm ((W'.1.valuation_le_one_iff _).mpr hzW') hge
  have hinv : (algebraMap F L z)⁻¹ ∈ W'.1 := by
    rw [← W'.1.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have : z⁻¹ ∈ W.1 := by rw [← algebraMap_mem_iff_of_comap_eq₂ hW, map_inv₀]; exact hinv
  have := valuation_eq_one_of_inv_mem₃ W.1 hz0 hzW this
  rw [this] at h; exact lt_irrefl _ h

variable (hx : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
include hx

theorem val_algebraMap_of_comap_eq {W : HPlace κ F} {W' : HPlace K L} (hW : W'.1.comap (algebraMap F L) = W.1) {z : F} {c : κ}
    (h : Val W z c) : Val W' (algebraMap F L z) (algebraMap κ K c) := by
  have := valuation_algebraMap_lt_one_of_comap_eq₄ hW h
  show W'.1.valuation (_ - _) < 1
  rwa [map_sub, hx] at this

theorem pointValue_image_eq_constPoint [IsAlgClosed κ] (hF : IsFunField κ F) (a : κ) {W : HPlace κ F} {W' : HPlace K L}
    (hW : W'.1.comap (algebraMap F L) = W.1) (v0 : PtL a F) :
    vp (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v0 : PtL (algebraMap κ K a) L) W' =
      ct a (vp a v0 W) := by
  rcases v0 with _ | ⟨x, y, h⟩
  · rw [show (Point.zero : PtL a F) = 0 from rfl, point_image_zero, pointValue_zero, pointValue_zero, constPoint_zero]
  · obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hx a) h
    rw [e1]
    by_cases hxy : x ∈ W.1 ∧ y ∈ W.1
    · obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hF W hxy.1
      obtain ⟨d, hd⟩ := ZeroSetFiniteness.val_ex hF W hxy.2
      have hc' := val_algebraMap_of_comap_eq hx hW hc
      have hd' := val_algebraMap_of_comap_eq hx hW hd
      by_cases hn : (LegendreAffineCurve a).Nonsingular c d
      · have hn' := (legendre_nonsingular_map_iff₂ (algebraMap κ K) a c d).mpr hn
        rw [pointValue_eq_some _ W' ⟨h1, rfl⟩ hc' hd' hn', pointValue_eq_some _ W ⟨h, rfl⟩ hc hd hn]
        obtain ⟨h2, e2⟩ := constPoint_some (L := K) hn
        rw [e2]
      · rw [pointValue_eq_zero_of_not_nonsingular _ W' ⟨h1, rfl⟩ ?_, pointValue_eq_zero_of_not_nonsingular _ W ⟨h, rfl⟩ ?_, constPoint_zero]
        · intro c1 d1 s1 s2; rw [← place_val_unique₂ W hc s1, ← place_val_unique₂ W hd s2]; exact hn
        · intro c1 d1 s1 s2; rw [← place_val_unique₂ W' hc' s1, ← place_val_unique₂ W' hd' s2, legendre_nonsingular_map_iff₂]; exact hn
    · rw [pointValue_eq_zero_of_not_nonsingular _ W' ⟨h1, rfl⟩ ?_, pointValue_eq_zero_of_not_nonsingular _ W ⟨h, rfl⟩ ?_, constPoint_zero]
      · intro c d s1 s2 _; exact hxy ⟨mem_valuationSubring_of_val W s1, mem_valuationSubring_of_val W s2⟩
      · intro c d s1 s2 _
        exact hxy ⟨(algebraMap_mem_iff_of_comap_eq₂ hW).mp (mem_valuationSubring_of_val W' s1), (algebraMap_mem_iff_of_comap_eq₂ hW).mp (mem_valuationSubring_of_val W' s2)⟩

theorem pushforward_image_eq_constPoint (hE2 : E2) [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L) (a : κ) (ha : IsLegendreParameter a)
    (ψ : Pic κ F →+ Pic K L) (Wp : HPlace κ F → HPlace K L) (hWp : ∀ W, (Wp W).1.comap (algebraMap F L) = W.1)
    (hψ : ∀ W, ψ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single (Wp W) 1))
    (v0 : PtL a F) (x : Pic κ F) :
    pu (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v0 : PtL (algebraMap κ K a) L) (ψ x) =
      ct a (pu a v0 x) := by
  let ctH : Pt a →+ Pt (algebraMap κ K a) := AddMonoidHom.mk' (fun P => (ct a P : PtL a K)) (fun P Q => ct_add₂ P Q)
  have key : (pu _ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v0 : PtL (algebraMap κ K a) L)).comp ψ =
      ctH.comp (pu a v0) := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply Finsupp.addHom_ext'
    intro W
    apply AddMonoidHom.ext_int
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, QuotientAddGroup.mk'_apply]
    rw [hψ, (hE2 K L _ hL (ok_algebraMap_of_ok₂ a ha) _).1 (Wp W), (hE2 κ F a hF ha v0).1 W]
    exact pointValue_image_eq_constPoint hx hF a (hWp W) v0
  exact DFunLike.congr_fun key x

end T
end ConstantExtensionPoints
end PadicSections.G.LocalCurveModels
