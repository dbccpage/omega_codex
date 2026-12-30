import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Statement
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.Pairing

noncomputable section

open Classical

namespace PadicSections.G.HeightPairingNsmul

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointsAlgebraicOverParameter PadicSections.G.HeightSwapNeg PadicSections.G.HeightPairingSymmetry

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h : ℕ} {T : ThetaVarietyData K Ω} {τ : Ω}

theorem definedOverCurve_nsmul (hT : T.IsThetaVariety p k h) {a : T.M} (ha : IsAlgebraicOverSimpleExtension k T τ a) (n : ℕ) : IsAlgebraicOverSimpleExtension k T τ (n • a) := by
  induction n with
  | zero => simpa using definedOverCurve_zero hT τ
  | succ n ih => rw [succ_nsmul]; exact definedOverCurve_add hT ih ha

theorem bn1 (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (htr : Transcendental k τ) {a b : T.M} (ha : IsAlgebraicOverSimpleExtension k T τ a) (hb : IsAlgebraicOverSimpleExtension k T τ b) (n : ℕ) :
    HeightDifferencePairing k T τ (n • a) b = n * HeightDifferencePairing k T τ a b := by
  induction n with
  | zero =>
    simp only [zero_smul, Nat.cast_zero, zero_mul, HeightDifferencePairing, zero_add, zero_sub]
    rw [hneg hHt hp hU hT htr hb, sub_self]
  | succ n ih =>
    rw [succ_nsmul, (heightPairing_add_left_and_add_right hHt hp hU hT htr (definedOverCurve_nsmul hT ha n) ha hb hb).1, ih]
    push_cast; ring

theorem bn2 (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (htr : Transcendental k τ) {a b : T.M} (ha : IsAlgebraicOverSimpleExtension k T τ a) (hb : IsAlgebraicOverSimpleExtension k T τ b) (n : ℕ) :
    HeightDifferencePairing k T τ a (n • b) = n * HeightDifferencePairing k T τ a b := by
  rw [heightPairing_symm hHt hp hU hT htr ha (definedOverCurve_nsmul hT hb n), bn1 hHt hp hU hT htr hb ha n,
    heightPairing_symm hHt hp hU hT htr hb ha]

end PadicSections.G.HeightPairingNsmul

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.PointsAlgebraicOverParameter PadicSections.G.HeightSwapNeg PadicSections.G.HeightPairingSymmetry PadicSections.G.HeightPairingNsmul

theorem quotientBijectionAdjoint_of (hHt : HeightStatement) : QuotientBijectionAdjoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT ν₀ ν W₀ W hΛ₀ hΛ hW₀T hWT ū hcomp hht u u' huu
  refine ⟨fun X X' hX => ?_, fun Y X' hX => ?_, ?_⟩
  · obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (ū (QuotientAddGroup.mk X))
    rw [(huu X Y hY.symm).1] at hX
    have hXY : ν • Y - X' ∈ T.Λ := QuotientAddGroup.eq_iff_sub_mem.1 hX
    refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
    · rw [(huu _ _ ((hcomp X Y hY.symm).1 σ hσ)).1, QuotientAddGroup.eq_iff_sub_mem]
      have := (hT.o4 σ).1 _ hXY
      rwa [smul_sub, smul_comm] at this
    · rw [(huu _ _ ((hcomp X Y hY.symm).2 s hs)).1, QuotientAddGroup.eq_iff_sub_mem]
      have := (hT.o8 s hs).1 _ hXY
      rwa [map_sub, map_nsmul] at this
  · obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (ū.symm (QuotientAddGroup.mk Y))
    have hZY : ū (QuotientAddGroup.mk Z) = QuotientAddGroup.mk Y := by
      rw [hZ, ū.apply_symm_apply]
    rw [(huu Z Y hZY).2] at hX
    have hXY : ν₀ • Z - X' ∈ T.Λ := QuotientAddGroup.eq_iff_sub_mem.1 hX
    refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
    · rw [(huu _ _ ((hcomp Z Y hZY).1 σ hσ)).2, QuotientAddGroup.eq_iff_sub_mem]
      have := (hT.o4 σ).1 _ hXY
      rwa [smul_sub, smul_comm] at this
    · rw [(huu _ _ ((hcomp Z Y hZY).2 s hs)).2, QuotientAddGroup.eq_iff_sub_mem]
      have := (hT.o8 s hs).1 _ hXY
      rwa [map_sub, map_nsmul] at this
  · intro τ htr y v y' v' hy hy' hyv hyv'
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (ū (QuotientAddGroup.mk y))
    obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (ū.symm (QuotientAddGroup.mk y'))
    have hZY : ū (QuotientAddGroup.mk Z) = QuotientAddGroup.mk y' := by
      rw [hZ, ū.apply_symm_apply]
    have hcv' : cl T (ν • Y) = cl T v' := by rw [← (huu y Y hY.symm).1]; exact hyv
    have hcv : cl T (ν₀ • Z) = cl T v := by rw [← (huu Z y' hZY).2]; exact hyv'
    have hYo : IsAlgebraicOverSimpleExtension k T τ Y := ((hht τ htr y Y hY.symm).1).1 hy
    have hZo : IsAlgebraicOverSimpleExtension k T τ Z := ((hht τ htr Z y' hZY).1).2 hy'
    have ha1 : ū (QuotientAddGroup.mk (y + Z)) = QuotientAddGroup.mk (Y + y') := by
      rw [QuotientAddGroup.mk_add, map_add, ← hY, hZY, ← QuotientAddGroup.mk_add]
    have ha2 : ū (QuotientAddGroup.mk (y - Z)) = QuotientAddGroup.mk (Y - y') := by
      rw [QuotientAddGroup.mk_sub, map_sub, ← hY, hZY, ← QuotientAddGroup.mk_sub]
    have hr1 := (hht τ htr _ _ ha1).2 (definedOverCurve_add hT hy hZo)
    have hr2 := (hht τ htr _ _ ha2).2 (definedOverCurve_sub hT hy hZo)
    show HeightDifferencePairing k T τ v' y' = HeightDifferencePairing k T τ y v
    rw [← heightPairing_congr_class_left hHt hp hU hT htr (definedOverCurve_nsmul hT hYo ν) hy' hcv', bn1 hHt hp hU hT htr hYo hy' ν,
      ← heightPairing_congr_class_right hHt hp hU hT htr hy (definedOverCurve_nsmul hT hZo ν₀) hcv, bn2 hHt hp hU hT htr hy hZo ν₀]
    simp only [HeightDifferencePairing]
    linear_combination hr2 - hr1

end PadicSections.G.ZarhinThetaJacobians
