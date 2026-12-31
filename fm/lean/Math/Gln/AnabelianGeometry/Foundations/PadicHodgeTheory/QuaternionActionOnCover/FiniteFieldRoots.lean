import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.IsometricExtension
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.ActionOnPoints
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.DivisionTowerStatement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem local_parameter_legendrePointMap {B : Type} [Field B] {t : B} (T : B →+* B) (ht : T t = t) (h2 : (2 : B) ≠ 0) (h0 : t ≠ 0)
    (h1 : t ≠ 1) (p : Pt t) : tc (LegendrePointMap₂ T ht h2 h0 h1 p) = T (tc p) := by
  rcases p with _ | ⟨x, y, h⟩
  · show tc (0 : Pt t) = T (tc (0 : Pt t)); rw [local_parameter_zero, map_zero]
  · have hco : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y h) x y := ⟨h, rfl⟩
    rw [local_parameter_eq_neg_div (legendrePointMap_coordinates T ht h2 h0 h1 hco), local_parameter_eq_neg_div hco, map_div₀, map_neg]

theorem exists_eq_algebraMap_of_pow_sq_eq_self {l : ℕ} [Fact l.Prime] {κ B : Type} [Field κ] [IsAlgClosed κ] [Field B] [Algebra κ B]
    {u : B} (hu : u ^ l ^ 2 = u) : ∃ d : κ, u = algebraMap κ B d := by
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  set P : Polynomial κ := X ^ (l ^ 2) - X with hP
  have hmon : P.Monic := by
    apply Polynomial.monic_X_pow_sub; rw [degree_X]; exact_mod_cast (by nlinarith : 1 < l ^ 2)
  have hprod : (P.roots.map fun c => X - C c).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree
  have hev := congrArg (fun Q => Polynomial.eval u (Polynomial.map (algebraMap κ B) Q)) hprod
  simp only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
    eval_sub, eval_X, eval_C, hP, Polynomial.map_pow, eval_pow, hu, sub_self] at hev
  obtain ⟨d, -, hd⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hev)
  exact ⟨d, sub_eq_zero.1 hd⟩

end PadicSections.G.LocalCurveModels
