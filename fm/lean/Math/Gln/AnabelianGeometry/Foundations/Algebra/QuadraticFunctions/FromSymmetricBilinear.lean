import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Construction

noncomputable section
open Classical

namespace PadicSections.G.ThetaVarieties

open QuadraticFromBilinear in
theorem quadratic_Qb_holds : Qb := by
  intro ι Ω _ b hb
  let _ : LinearOrder ι := IsWellOrder.linearOrder (WellOrderingRel (α := ι))
  let c : ι → ι → Ωˣ := fun V W => if V < W then b V W else 1
  refine ⟨fun Z => bil c Z Z * dg (fun W => b W W) Z,
    isQuadraticUnitsFunction_pointwise_mul (qd_diagonal_of_biadditive (bil c) (bil_add_left₂ c) (bil_addr c)) (qd_dg _), fun Z V => ?_⟩
  obtain ⟨Z', rfl⟩ : ∃ Z', Z = Z' + Finsupp.single V 1 :=
    ⟨Z - Finsupp.single V 1, (sub_add_cancel _ _).symm⟩
  rw [add_sub_cancel_right]
  show bil c Z' Z' * dg (fun W => b W W) Z' * lin (b V) (Z' + Finsupp.single V 1) =
    bil c (Z' + Finsupp.single V 1) (Z' + Finsupp.single V 1) *
      dg (fun W => b W W) (Z' + Finsupp.single V 1)
  have hbil : bil c (Z' + Finsupp.single V 1) (Z' + Finsupp.single V 1) =
      bil c Z' Z' * lin (fun W => c W V * c V W) Z' := by
    rw [bil_add_left₂, bil_addr, bil_addr]
    have e1 : bil c (Finsupp.single V 1) (Finsupp.single V 1) = 1 := by
      simp [bil, lin_single, c]
    have e2 : bil c Z' (Finsupp.single V 1) = lin (fun W => c W V) Z' := by
      simp [bil, lin_single]
    have e3 : bil c (Finsupp.single V 1) Z' = lin (c V) Z' := by
      simp [bil, lin_single]
    rw [e1, e2, e3, lin_mul]
    ext; simp only [Units.val_mul, Units.val_one]; ring
  have hbW : ∀ W, b V W = c W V * c V W * (if W = V then b V V else 1) := by
    intro W
    rcases lt_trichotomy W V with h | h | h
    · simp [c, h, not_lt.2 h.le, ne_of_lt h, hb W V]
    · subst h; simp [c]
    · simp [c, h, not_lt.2 h.le, ne_of_gt h]
  have hlin : lin (b V) Z' = lin (fun W => c W V * c V W) Z' * b V V ^ (Z' V) := by
    have hf : lin (b V) Z' = lin (fun W => c W V * c V W * (if W = V then b V V else 1)) Z' :=
      congrArg (fun f => lin f Z') (funext hbW)
    rw [hf, lin_mul]
    congr 1
    convert lin_ite (b V V) V Z'
  rw [hbil, diagonalFactor_eq_sub_single_mul _ (Z' + Finsupp.single V 1) V, add_sub_cancel_right, lin_add, lin_single,
    hlin]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  rw [zpow_add_one, zpow_one]
  ext; simp only [Units.val_mul]; ring

end PadicSections.G.ThetaVarieties
