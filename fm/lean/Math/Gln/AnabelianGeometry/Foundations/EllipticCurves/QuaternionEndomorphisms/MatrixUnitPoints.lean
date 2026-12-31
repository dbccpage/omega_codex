import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.MatrixUnit
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FrobeniusScalar
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.NoPrimePowerTorsion
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_H
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.ArtinSchreierPicard

section K
variable {l : ℕ} {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem nc_of_co_frobenius_sq [IsAlgClosed κ] (hF : IsFunField κ F) {a : κ} {x y : F}
    (hadj : IntermediateField.adjoin κ {x, y} = ⊤) {v : PtL a F} (hv : HasAffineCoordinates₂ v (x ^ l ^ 2) (y ^ l ^ 2))
    (hl : 0 < l) : IsNonconstantPoint a v := by
  rintro ⟨P, hP⟩
  rcases P with _ | ⟨x0, y0, h0⟩
  · have h0' : ct a (0 : Pt a) = (0 : PtL a F) := ConstantExtensionPoints.constPoint_zero a
    have : v = 0 := by rw [← hP]; exact h0'
    exact ConstantExtensionPoints.ne_zero_of_coords₃ hv this
  · obtain ⟨h', he⟩ := ConstantExtensionPoints.constPoint_some (L := F) h0
    have hc : HasAffineCoordinates₂ v (algebraMap κ F x0) (algebraMap κ F y0) := ⟨h', by rw [← hP]; exact he⟩
    obtain ⟨ex, ey⟩ := PadicSections.G.LtL_TR_A.co_eq hv hc
    have halg : ∀ z : F, ∀ c : κ, z ^ l ^ 2 = algebraMap κ F c → z ∈ Set.range (algebraMap κ F) := by
      intro z c hz
      apply hF.2.2
      refine ⟨Polynomial.X ^ l ^ 2 - Polynomial.C c, ?_, ?_⟩
      · exact Polynomial.X_pow_sub_C_ne_zero (pow_pos hl 2) c
      · simp [hz]
    have hx := halg x x0 ex
    have hy := halg y y0 ey
    have hbot : IntermediateField.adjoin κ {x, y} ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · obtain ⟨c, hc⟩ := hx; rw [← hc]; exact IntermediateField.algebraMap_mem _ c
      · obtain ⟨c, hc⟩ := hy; rw [← hc]; exact IntermediateField.algebraMap_mem _ c
    rw [hadj] at hbot
    obtain ⟨t, ht, -⟩ := hF.2.1
    have : t ∈ (⊥ : IntermediateField κ F) := hbot (IntermediateField.mem_top (x := t))
    rw [IntermediateField.mem_bot] at this
    obtain ⟨c, hc⟩ := this
    exact ht (hc ▸ isAlgebraic_algebraMap c)


theorem kappa_side (hZE : H.FrobeniusPointsStatement) (hE2 : E2) (hE3 : E3) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) (hl : l.Prime) [CharP κ l]
    [IsAlgClosed κ] (hfb : PadicSections.V.IsAlgebraicOverFiniteField κ) (hF : IsFunField κ F) {a : κ} {ε : ℤˣ} (hS : IsSupersingularParameter l ε a)
    {u0 : PtL a F} (hNc : IsNonconstantPoint a u0) (hv : Function.Bijective (vp a u0))
    (hPb : ∀ Q, IsPointPullback a u0 (vp a u0 Q) (Finsupp.single Q 1))
    (hU : ∀ w : PtL a F, IsNonconstantPoint a w → ∃ e : F →ₐ[κ] F, H.mp a e u0 = w)
    {x y : F} (hxy : HasAffineCoordinates₂ u0 x y) (hadj : IntermediateField.adjoin κ {x, y} = ⊤) (T : PicardTorsionBasis 2 κ F) :
    ∀ i j : Fin T.w, ∃ u : PtL a F, ∀ v, 2 • T.b v = 0 → pu a u (T.b v) = pu a u0 (T.b (LtL_T2_G.TwoAdicMatrixUnit T i j v)) := by
  have ha : IsLegendreParameter a := hS.1
  have hl2 : (2 : ℕ) ≠ l := by
    intro h2
    apply ha.1
    have : ((l : ℕ) : κ) = 0 := CharP.cast_eq_zero κ l
    rw [← h2] at this; exact_mod_cast this
  obtain ⟨hpupl, hplpu⟩ := LtL_T2_G.tor_facts hE2 hE3 hDeg hF ha hNc hv hPb
  have hvq := hS.2.2 F u0 x y hxy
  obtain ⟨e, he⟩ := hU _ (nc_of_co_frobenius_sq hF hadj hvq hl.pos)
  have hcm := PadicSections.G.LtL_TR_A.co_mp a e hxy
  rw [he] at hcm
  obtain ⟨hex, hey⟩ := PadicSections.G.LtL_TR_A.co_eq hcm hvq
  obtain ⟨s, hFo, hsx, hsy⟩ := LtL_T2_G.frob_aut hl hfb hadj e hex hey
  have hRt : HasCoordsIn₂ {z | s.σ z = z} u0 := by
    intro x' y' h'
    obtain ⟨rfl, rfl⟩ := PadicSections.G.LtL_TR_A.co_eq h' hxy
    exact ⟨hsx, hsy⟩
  have hXs := LtL_T2_G.constant_extension_self hl (inferInstance) (inferInstance) hfb hF
  have hpush : ∀ z : Pic κ F, (∃ k : ℕ, k ≠ 0 ∧ k • z = 0) → Pic.push s z = (((ε : ℤ) * l) ^ 1) • z := by
    intro z ⟨k, hk, hkz⟩
    have h1 : pu a u0 (Pic.push s z) = (((ε : ℤ) * l) ^ 1) • pu a u0 z :=
      pu_push_eq_frobenius_smul (κ := κ) (K := κ) (L := F) hE2 hF hS 1 s hFo.1 u0 hRt z
    have h2 : (∃ k : ℕ, k ≠ 0 ∧ k • Pic.push s z = 0) := ⟨k, hk, by rw [← map_nsmul, hkz, map_zero]⟩
    rw [← hplpu _ h2, h1, map_zsmul, hplpu _ ⟨k, hk, hkz⟩]
  intro i j
  let φ := LtL_T2_G.twoPrimaryMatrixUnitHom T i j (pu a u0)
  have heq : ∀ z w : AddCommGroup.primaryComponent (Pic κ F) 2, w.1 = Pic.push s z.1 →
      φ w = (((ε : ℤ) * l) ^ 1) • φ z := by
    intro z w hw
    obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp z.2
    have hw' : w = (((ε : ℤ) * l) ^ 1) • z := by
      apply Subtype.ext
      rw [hw, hpush _ ⟨2 ^ k, pow_ne_zero _ two_ne_zero, hk⟩]; rfl
    rw [hw', map_zsmul]
  obtain ⟨u, hu⟩ := hZE l 2 1 1 κ F a ε s φ hXs hl2 one_pos hS hFo heq
  refine ⟨u, fun v hv2 => ?_⟩
  have hmem : T.b v ∈ AddCommGroup.primaryComponent (Pic κ F) 2 :=
    (AddCommGroup.mem_primaryComponent).mpr ⟨1, by simpa using hv2⟩
  have := hu ⟨T.b v, hmem⟩ (by apply Subtype.ext; simpa using hv2)
  rw [← this]
  exact LtL_T2_G.twoPrimaryMatrixUnitHom_apply T i j (pu a u0) v hmem

end K
end PadicSections.G.LtL_T2_H
