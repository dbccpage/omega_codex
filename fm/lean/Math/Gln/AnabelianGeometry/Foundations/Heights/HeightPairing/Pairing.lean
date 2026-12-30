import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.HeightSymmetry

noncomputable section

open Classical

namespace PadicSections.G.HeightPairingSymmetry

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointsAlgebraicOverParameter PadicSections.G.HeightSwapNeg

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def HeightDifferencePairing (T : ThetaVarietyData K Ω) (τ : Ω) (y v : T.M) : ℚ := ht k T τ (y + v) - ht k T τ (y - v)

theorem class_add (T : ThetaVarietyData K Ω) (a b : T.M) : cl T (a + b) = cl T a + cl T b := QuotientAddGroup.mk_add _ _ _

theorem cls (T : ThetaVarietyData K Ω) (a b : T.M) : cl T (a - b) = cl T a - cl T b := QuotientAddGroup.mk_sub _ _ _

variable {p h : ℕ} {T : ThetaVarietyData K Ω} {τ : Ω}

variable (k) in
def OvG (hT : T.IsThetaVariety p k h) (τ : Ω) : AddSubgroup T.M where
  carrier := {y | IsAlgebraicOverSimpleExtension k T τ y}
  add_mem' := fun ha hb => definedOverCurve_add hT ha hb
  zero_mem' := definedOverCurve_zero hT τ
  neg_mem' := fun ha => definedOverCurve_neg hT ha

theorem heightPairing_add_left_and_add_right (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (htr : Transcendental k τ) {a a' b b' : T.M} (ha : IsAlgebraicOverSimpleExtension k T τ a) (ha' : IsAlgebraicOverSimpleExtension k T τ a')
    (hb : IsAlgebraicOverSimpleExtension k T τ b) (hb' : IsAlgebraicOverSimpleExtension k T τ b') :
    HeightDifferencePairing k T τ (a + a') b = HeightDifferencePairing k T τ a b + HeightDifferencePairing k T τ a' b ∧
      HeightDifferencePairing k T τ a (b + b') = HeightDifferencePairing k T τ a b + HeightDifferencePairing k T τ a b' := by
  have H := quadratic_of_parallelogram_law_holds (OvG k hT τ) (fun g => ht k T τ (g : T.M))
    (fun g g' => hpar hHt hp hU hT htr g.2 g'.2) ⟨a, ha⟩ ⟨a', ha'⟩ ⟨b, hb⟩ ⟨b', hb'⟩
  exact ⟨H.1, H.2⟩

theorem heightPairing_neg_left (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (htr : Transcendental k τ) {y v : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (hv : IsAlgebraicOverSimpleExtension k T τ v) :
    HeightDifferencePairing k T τ (-y) v = - HeightDifferencePairing k T τ y v := by
  have H := (heightPairing_add_left_and_add_right hHt hp hU hT htr hy (definedOverCurve_neg hT hy) hv hv).1
  have h0 : HeightDifferencePairing k T τ (y + -y) v = 0 := by
    simp only [HeightDifferencePairing, add_neg_cancel, zero_add, zero_sub]
    rw [hneg hHt hp hU hT htr hv]; ring
  linarith

theorem heightPairing_neg_right {y v : T.M} : HeightDifferencePairing k T τ y (-v) = - HeightDifferencePairing k T τ y v := by
  simp only [HeightDifferencePairing, sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem heightPairing_congr_class_left (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (htr : Transcendental k τ) {y y' v : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (hv : IsAlgebraicOverSimpleExtension k T τ v)
    (he : cl T y = cl T y') : HeightDifferencePairing k T τ y v = HeightDifferencePairing k T τ y' v := by
  have hy' := Ov_of_cl_eq hT hy he
  have e1 : cl T (y + v) = cl T (y' + v) := by
    rw [class_add, class_add, he]
  have e2 : cl T (y - v) = cl T (y' - v) := by
    rw [cls, cls, he]
  simp only [HeightDifferencePairing]
  rw [hinv hHt hp hU hT htr (definedOverCurve_add hT hy hv) (definedOverCurve_add hT hy' hv) e1,
    hinv hHt hp hU hT htr (definedOverCurve_sub hT hy hv) (definedOverCurve_sub hT hy' hv) e2]

theorem heightPairing_congr_class_right (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (htr : Transcendental k τ) {y v v' : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (hv : IsAlgebraicOverSimpleExtension k T τ v)
    (he : cl T v = cl T v') : HeightDifferencePairing k T τ y v = HeightDifferencePairing k T τ y v' := by
  have hv' := Ov_of_cl_eq hT hv he
  have e1 : cl T (y + v) = cl T (y + v') := by
    rw [class_add, class_add, he]
  have e2 : cl T (y - v) = cl T (y - v') := by
    rw [cls, cls, he]
  simp only [HeightDifferencePairing]
  rw [hinv hHt hp hU hT htr (definedOverCurve_add hT hy hv) (definedOverCurve_add hT hy hv') e1,
    hinv hHt hp hU hT htr (definedOverCurve_sub hT hy hv) (definedOverCurve_sub hT hy hv') e2]

theorem heightPairing_symm (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (htr : Transcendental k τ) {y v : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (hv : IsAlgebraicOverSimpleExtension k T τ v) :
    HeightDifferencePairing k T τ y v = HeightDifferencePairing k T τ v y := by
  simp only [HeightDifferencePairing]
  rw [add_comm, hswap hHt hp hU hT htr hy hv]

end PadicSections.G.HeightPairingSymmetry
