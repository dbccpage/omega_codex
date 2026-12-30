import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.Pushforward
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ConstantExtensionPoints
section T
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem coords_ne_zero_of_isNonconstantPoint (a : κ) {x y : F} (h : (LegendreAffineCurve (algebraMap κ F a)).Nonsingular x y) (hw : IsNonconstantPoint a (.some x y h : PtL a F)) :
    x ≠ 0 ∧ y ≠ 0 := by
  have heq : y * y = x * (x - 1) * (x - algebraMap κ F a) := by
    have := (equation_iff _ _).mp h.1; simp only [LegendreAffineCurve] at this; linear_combination this
  have hnc : ∀ c d : κ, x = algebraMap κ F c → y = algebraMap κ F d → False := by
    intro c d hc hd; subst hc hd
    have h0 := (legendre_nonsingular_map_iff₂ (algebraMap κ F) a c d).mp h
    obtain ⟨h3, e3⟩ := constPoint_some (L := F) h0
    exact hw ⟨_, e3⟩
  have hy : y ≠ 0 := by
    intro hy0; rw [hy0, mul_zero] at heq
    rcases mul_eq_zero.mp heq.symm with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hnc 0 0 (by simp [h2]) (by simp [hy0])
      · exact hnc 1 0 (by rw [map_one]; exact sub_eq_zero.mp h2) (by simp [hy0])
    · exact hnc a 0 (sub_eq_zero.mp h1) (by simp [hy0])
  refine ⟨fun hx0 => hy ?_, hy⟩
  rw [hx0] at heq
  exact mul_self_eq_zero.mp (heq.trans (by ring))

theorem valuation_algebraMap_eq_zpow₃ {W : HPlace κ F} {W' : HPlace K L} (hW : W'.1.comap (algebraMap F L) = W.1) {z t : F} (ht0 : t ≠ 0) (e : ℤ)
    (h : W.1.valuation z = W.1.valuation t ^ e) : W'.1.valuation (algebraMap F L z) = W'.1.valuation (algebraMap F L t) ^ e := by
  have hvt : W.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  by_cases hz : z = 0
  · exfalso; rw [hz, map_zero] at h; exact zpow_ne_zero e hvt h.symm
  set w := z / t ^ e with hwdef
  have htz : t ^ e ≠ 0 := zpow_ne_zero e ht0
  have hw0 : w ≠ 0 := div_ne_zero hz htz
  have hv1 : W.1.valuation w = 1 := by rw [hwdef, map_div₀, map_zpow₀, h, div_self (zpow_ne_zero e hvt)]
  have hwm : w ∈ W.1 := (W.1.valuation_le_one_iff w).mp hv1.le
  have hwi : w⁻¹ ∈ W.1 := (W.1.valuation_le_one_iff _).mp (by rw [map_inv₀, hv1, inv_one])
  have h1 : W'.1.valuation (algebraMap F L w) = 1 :=
    valuation_eq_one_of_inv_mem₃ W'.1 ((map_ne_zero _).mpr hw0) ((algebraMap_mem_iff_of_comap_eq₂ hW).mpr hwm) (by rw [← map_inv₀]; exact (algebraMap_mem_iff_of_comap_eq₂ hW).mpr hwi)
  have hz' : z = w * t ^ e := by rw [hwdef, div_mul_cancel₀ _ htz]
  rw [hz', map_mul, map_zpow₀, map_mul, h1, one_mul, map_zpow₀]


variable (hx : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
include hx

theorem constantExtension_image_sub (a : κ) (v w : PtL a F) :
    (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (v - w) : PtL (algebraMap κ K a) L) =
      im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v -
        im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') w :=
  map_sub (AddMonoidHom.mk' (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x'))
    (LtL_existsEquivariantCorrespondence_im_add (algebraMap F L) (hx a))) v w

theorem pullback_divisor_mapDomain [IsAlgClosed κ] (hF : IsFunField κ F) (a : κ) (Wp : HPlace κ F → HPlace K L)
    (hWp : ∀ W, (Wp W).1.comap (algebraMap F L) = W.1)
    (hsurj : ∀ Q : HPlace K L, Q.1.comap (algebraMap F L) ≠ ⊤ → ∃ W, Wp W = Q)
    (hU : ∀ W t, IsUnif W t → IsUnif (Wp W) (algebraMap F L t))
    (u : PtL a F) (hu : IsNonconstantPoint a u) (P : Pt a) (E : HDiv κ F) (hE : IsPointPullback a u P E) :
    IsPointPullback (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u : PtL (algebraMap κ K a) L)
      (ct a P) (Finsupp.mapDomain Wp E) := by
  have hinj : Function.Injective Wp := fun W1 W2 e => Subtype.ext (by rw [← hWp W1, ← hWp W2, e])
  have hw : IsNonconstantPoint a (u - ct a P) := by
    rintro ⟨c, hc⟩; exact hu ⟨c + P, by rw [ct_add₂, hc, sub_add_cancel]⟩
  have hsub : (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u : PtL (algebraMap κ K a) L) -
      ct (algebraMap κ K a) (ct a P : PtL a K) =
      im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (u - ct a P) := by
    rw [constantExtension_image_sub hx, image_constPoint hx]
  have hco : ∀ x' y', HasAffineCoordinates₂ ((im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u : PtL (algebraMap κ K a) L) -
      ct (algebraMap κ K a) (ct a P : PtL a K)) x' y' →
      ∃ x1 y1, HasAffineCoordinates₂ (u - ct a P) x1 y1 ∧ x' = algebraMap F L x1 ∧ y' = algebraMap F L y1 ∧ x1 ≠ 0 ∧ y1 ≠ 0 := by
    intro x' y' hc
    rw [hsub] at hc
    generalize hwq : u - ct a P = w at hc hw ⊢
    rcases w with _ | ⟨x1, y1, h1⟩
    · rw [show (Point.zero : PtL a F) = 0 from rfl, point_image_zero] at hc; exact absurd rfl (ne_zero_of_coords₃ hc)
    · obtain ⟨h2, e2⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hx a) h1
      rw [e2] at hc
      obtain ⟨rfl, rfl⟩ := coords_unique₄ ⟨h2, rfl⟩ hc
      exact ⟨x1, y1, ⟨h1, rfl⟩, rfl, rfl, coords_ne_zero_of_isNonconstantPoint a h1 hw⟩
  intro Q
  by_cases hQ : Q.1.comap (algebraMap F L) = ⊤
  · have h0 : Finsupp.mapDomain Wp E Q = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨W, rfl⟩; exact W.2.2 ((hWp W).symm.trans hQ))
    refine ⟨fun _ => h0, fun _ x' y' t' hc ht' => ?_⟩
    obtain ⟨x1, y1, -, rfl, rfl, hx1, hy1⟩ := hco x' y' hc
    rw [h0, zpow_zero, ← map_div₀]
    have hz0 : x1 / y1 ≠ 0 := div_ne_zero hx1 hy1
    have hm : ∀ z : F, algebraMap F L z ∈ Q.1 := fun z => by
      rw [← ValuationSubring.mem_comap, hQ]; trivial
    exact valuation_eq_one_of_inv_mem₃ Q.1 ((map_ne_zero _).mpr hz0) (hm _) (by rw [← map_inv₀]; exact hm _)
  · obtain ⟨W, rfl⟩ := hsurj Q hQ
    rw [Finsupp.mapDomain_apply_of_injective hinj]
    have hv := pointValue_image_eq_constPoint hx hF a (hWp W) u
    refine ⟨fun hne => (hE W).1 (fun heq => hne (by rw [hv, heq])), fun heq x' y' t' hc ht' => ?_⟩
    have hP : vp a u W = P := point_image_injective (algebraMap κ K) rfl (hv.symm.trans heq)
    obtain ⟨x1, y1, hc1, rfl, rfl, -, -⟩ := hco x' y' hc
    obtain ⟨t, ht⟩ := ZeroSetFiniteness.unif_ex hF W
    have e := (hE W).2 hP x1 y1 t hc1 ht
    rw [← map_div₀, ZeroSetFiniteness.unif_eq ht' (hU W t ht)]
    exact valuation_algebraMap_eq_zpow₃ (hWp W) (fun h0 => valuation_ne_zero_of_isUnif₄ ht (by rw [h0, map_zero])) _ e

omit hx [Algebra κ K] [Algebra F L] in
theorem classMap_mk_eq_mk_mapDomain (ψ : Pic κ F →+ Pic K L) (Wp : HPlace κ F → HPlace K L)
    (hψ : ∀ W, ψ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single (Wp W) 1)) (D : HDiv κ F) :
    ψ (QuotientAddGroup.mk D) = QuotientAddGroup.mk (Finsupp.mapDomain Wp D) := by
  have key : ψ.comp (QuotientAddGroup.mk' _) = (QuotientAddGroup.mk' _).comp (Finsupp.mapDomain.addMonoidHom Wp) := by
    apply Finsupp.addHom_ext'; intro W; apply AddMonoidHom.ext_int
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, QuotientAddGroup.mk'_apply,
      Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    exact hψ W
  exact DFunLike.congr_fun key D

theorem pullback_class_constantExtension (hE3 : E3) [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L)
    (hE : PadicSections.V.IsConstantFieldExtension κ F K L) (a : κ) (ha : IsLegendreParameter a)
    (ψ : Pic κ F →+ Pic K L) (Wp : HPlace κ F → HPlace K L) (hWp : ∀ W, (Wp W).1.comap (algebraMap F L) = W.1)
    (hsurj : ∀ Q : HPlace K L, Q.1.comap (algebraMap F L) ≠ ⊤ → ∃ W, Wp W = Q)
    (hU : ∀ W t, IsUnif W t → IsUnif (Wp W) (algebraMap F L t))
    (hψ : ∀ W, ψ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single (Wp W) 1))
    (u : PtL a F) (hu : IsNonconstantPoint a u) (P : Pt a) :
    pl (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') u : PtL (algebraMap κ K a) L)
      (ct a P) = ψ (pl a u P) := by
  have h3 := hE3 κ F a hF ha u hu
  have h3' := hE3 K L (algebraMap κ K a) hL (ok_algebraMap_of_ok₂ a ha) _ (isNonconstantPoint_image hx hE a u hu)
  obtain ⟨E, hEP, -⟩ := h3.1 P
  obtain ⟨E0, hE0, -⟩ := h3.1 0
  have hb := pullback_divisor_mapDomain hx hF a Wp hWp hsurj hU u hu P E hEP
  have hb0 := pullback_divisor_mapDomain hx hF a Wp hWp hsurj hU u hu 0 E0 hE0
  rw [constPoint_zero] at hb0
  rw [h3.2.1 P E E0 hEP hE0, h3'.2.1 _ _ _ hb hb0, classMap_mk_eq_mk_mapDomain ψ Wp hψ, Finsupp.mapDomain_sub]

end T
end ConstantExtensionPoints
end PadicSections.G.LocalCurveModels
