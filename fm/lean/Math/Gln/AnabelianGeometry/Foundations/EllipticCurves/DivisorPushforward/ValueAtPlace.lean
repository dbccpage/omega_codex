import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E2_A
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem cst_one (Q : HPlace K L) {c : K} (hc : c ≠ 0) : Q.1.valuation (algebraMap K L c) = 1 := by
  have hx : algebraMap K L c ≠ 0 := (map_ne_zero _).2 hc
  have h1 : Q.1.valuation (algebraMap K L c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 _)
  have h2 : Q.1.valuation (algebraMap K L c)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (Q.1.valuation_le_one_iff _).2 (Q.2.1 _)
  have h3 : Q.1.valuation (algebraMap K L c) * Q.1.valuation (algebraMap K L c)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

theorem val_unique (Q : HPlace K L) {f : L} {c c' : K} (h : Val Q f c) (h' : Val Q f c') : c = c' := by
  by_contra hne
  have hd : Q.1.valuation (algebraMap K L (c - c')) < 1 := by
    have e : algebraMap K L (c - c') = (f - algebraMap K L c') - (f - algebraMap K L c) := by
      rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h' h)
  rw [cst_one Q (sub_ne_zero.2 hne)] at hd
  exact lt_irrefl _ hd

theorem val_mem (Q : HPlace K L) {f : L} {c : K} (h : Val Q f c) : f ∈ Q.1 := by
  rw [← Q.1.valuation_le_one_iff]
  have e : f = (f - algebraMap K L c) + algebraMap K L c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le ((Q.1.valuation_le_one_iff _).2 (Q.2.1 c)))

end LtL_E2_A
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E2_A
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem val_cst (Q : HPlace K L) (c : K) : Val Q (algebraMap K L c) c := by
  show Q.1.valuation _ < 1
  rw [sub_self, map_zero]; exact zero_lt_one

theorem val_add (Q : HPlace K L) {f g : L} {c d : K} (h : Val Q f c) (h' : Val Q g d) : Val Q (f + g) (c + d) := by
  show Q.1.valuation _ < 1
  have e : f + g - algebraMap K L (c + d) = (f - algebraMap K L c) + (g - algebraMap K L d) := by rw [map_add]; ring
  rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h h')

theorem val_mul (Q : HPlace K L) {f g : L} {c d : K} (h : Val Q f c) (h' : Val Q g d) : Val Q (f * g) (c * d) := by
  show Q.1.valuation _ < 1
  have e : f * g - algebraMap K L (c * d) = (f - algebraMap K L c) * g + algebraMap K L c * (g - algebraMap K L d) := by
    rw [map_mul]; ring
  have hg : Q.1.valuation g ≤ 1 := (Q.1.valuation_le_one_iff _).2 (val_mem Q h')
  have hc : Q.1.valuation (algebraMap K L c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hg) h
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) h'

def rv (Q : HPlace K L) (z : Q.1) : K := if h : ∃ c, Val Q z.1 c then h.choose else 0

variable [IsAlgClosed K] (hF : IsFunField K L)
include hF

theorem val_rv₂ (Q : HPlace K L) (z : Q.1) : Val Q z.1 (rv Q z) := by
  have h := ZeroSetFiniteness.val_ex hF Q z.2
  unfold rv; rw [dif_pos h]; exact h.choose_spec

theorem residueValue_eq_of_value (Q : HPlace K L) {z : Q.1} {c : K} (h : Val Q z.1 c) : rv Q z = c := val_unique Q (val_rv₂ hF Q z) h

def rs (Q : HPlace K L) : Q.1 →+* K where
  toFun := rv Q
  map_one' := residueValue_eq_of_value hF Q (by simpa using val_cst Q (1 : K))
  map_mul' z w := residueValue_eq_of_value hF Q (val_mul Q (val_rv₂ hF Q z) (val_rv₂ hF Q w))
  map_zero' := residueValue_eq_of_value hF Q (by simpa using val_cst Q (0 : K))
  map_add' z w := residueValue_eq_of_value hF Q (val_add Q (val_rv₂ hF Q z) (val_rv₂ hF Q w))

theorem residueHom_eq_iff_value (Q : HPlace K L) (x : L) (c : K) : (∃ h : x ∈ Q.1, rs hF Q ⟨x, h⟩ = c) ↔ Val Q x c := by
  constructor
  · rintro ⟨h, rfl⟩; exact val_rv₂ hF Q ⟨x, h⟩
  · intro h; exact ⟨val_mem Q h, residueValue_eq_of_value hF Q h⟩

theorem rs_algebraMap₂ (Q : HPlace K L) (c : K) : rs hF Q ⟨algebraMap K L c, Q.2.1 c⟩ = c := residueValue_eq_of_value hF Q (val_cst Q c)

theorem isLocalHom_residueHom (Q : HPlace K L) : IsLocalHom (rs hF Q) := by
  refine ⟨fun z hz => ?_⟩
  have hc : rs hF Q z ≠ 0 := hz.ne_zero
  have hs := val_rv₂ hF Q z
  have h1 := cst_one Q hc
  rw [ValuationSubring.valuation_eq_one_iff]
  have e : z.1 = (z.1 - algebraMap K L (rv Q z)) + algebraMap K L (rv Q z) := by ring
  show Q.1.valuation z.1 = 1
  rw [e, Valuation.map_add_eq_of_lt_right]
  · exact h1
  · have : Q.1.valuation (algebraMap K L (rv Q z)) = 1 := h1
    rw [this]; exact hs

end LtL_E2_A
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace LtL_E2_A
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem im_zero' {K' L' : Type} [Field K'] [Field L'] {b : K'} (b' : L') (s : K' → L' → Prop) : im b' s (0 : Pt b) = 0 := by
  unfold im; rw [dif_neg]
  rintro ⟨P', x0, y0, x1, y1, ⟨h0, e0⟩, -⟩
  cases e0

theorem pointValue_zero₂ (Q : HPlace K L) : vp a (0 : PtL a L) Q = 0 := im_zero' _ _

theorem vp_some_of_val (Q : HPlace K L) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) {x' y' : K}
    (h' : (LegendreAffineCurve a).Nonsingular x' y') (hx : Val Q x x') (hy : Val Q y y') :
    vp a (.some x y h : PtL a L) Q = .some x' y' h' := by
  have hex : ∃ P' : Pt a, ∃ x0 y0 x1 y1, HasAffineCoordinates₂ (.some x y h : PtL a L) x0 y0 ∧ Val Q x0 x1 ∧ Val Q y0 y1 ∧ HasAffineCoordinates₂ P' x1 y1 :=
    ⟨.some x' y' h', x, y, x', y', ⟨h, rfl⟩, hx, hy, ⟨h', rfl⟩⟩
  unfold vp im; rw [dif_pos hex]
  obtain ⟨x0, y0, x1, y1, ⟨h0, e0⟩, s1, s2, ⟨h1, e1⟩⟩ := hex.choose_spec
  rw [e1]
  simp only [Point.some.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain rfl := val_unique Q s1 hx
  obtain rfl := val_unique Q s2 hy
  rfl

theorem pointValue_constPoint (Q : HPlace K L) (P : Pt a) : vp a (ct a P : PtL a L) Q = P := by
  rcases P with _ | ⟨x, y, h⟩
  · show vp a (ct a (0 : Pt a) : PtL a L) Q = 0
    rw [ct_zero₂]; exact pointValue_zero₂ a Q
  · obtain ⟨h', e⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap K L) (a := a) rfl h
    unfold ct; rw [e]
    exact vp_some_of_val a Q h' h (val_cst Q x) (val_cst Q y)

variable [IsAlgClosed K] (hF : IsFunField K L)
include hF

theorem exists_addMonoidHom_pointValue (hE1 : E1) (ha : IsLegendreParameter a) (Q : HPlace K L) : ∃ φ : PtL a L →+ Pt a, ∀ u, φ u = vp a u Q := by
  obtain ⟨φ, hφ⟩ := hE1 L K Q.1 (rs hF Q) ⟨algebraMap K L a, Q.2.1 a⟩ (isLocalHom_residueHom hF Q) (by rw [rs_algebraMap₂]; exact ha)
  have key : ∀ (b : K) (hb : b = a) (ψ : PtL a L →+ Pt b),
      (∀ P, ψ P = im b (fun x x' => ∃ h : x ∈ Q.1, rs hF Q ⟨x, h⟩ = x') P) → ∃ φ : PtL a L →+ Pt a, ∀ u, φ u = vp a u Q := by
    rintro b rfl ψ hψ
    refine ⟨ψ, fun u => ?_⟩
    rw [hψ]; unfold vp; congr 1; funext x x'; exact propext (residueHom_eq_iff_value hF Q x x')
  exact key _ (rs_algebraMap₂ hF Q a) φ hφ

theorem pointValue_add (hE1 : E1) (ha : IsLegendreParameter a) (Q : HPlace K L) (u v : PtL a L) : vp a (u + v) Q = vp a u Q + vp a v Q := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_pointValue a hF hE1 ha Q
  rw [← hφ, ← hφ, ← hφ, map_add]

theorem pointValue_sub (hE1 : E1) (ha : IsLegendreParameter a) (Q : HPlace K L) (u v : PtL a L) : vp a (u - v) Q = vp a u Q - vp a v Q := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_pointValue a hF hE1 ha Q
  rw [← hφ, ← hφ, ← hφ, map_sub]

theorem vp_finset_sum (hE1 : E1) (ha : IsLegendreParameter a) (Q : HPlace K L) {ι : Type} (s : Finset ι) (u : ι → PtL a L) :
    vp a (∑ i ∈ s, u i) Q = ∑ i ∈ s, vp a (u i) Q := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_pointValue a hF hE1 ha Q
  simp only [← hφ, map_sum]

end LtL_E2_A
end PadicSections.G.LocalCurveModels
