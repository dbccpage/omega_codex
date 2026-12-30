import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FunctionDegreePoleDivisor

open B UltralimitFunctionField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def HasPoleDegreeAtMost (K F : Type) [Field K] [Field F] [Algebra K F] (x : F) (d : ℕ) : Prop :=
  ∃ P : Fin d → HPlace K F, x ∈ LSp (∑ j, Finsupp.single (P j) (1 : ℤ))

theorem deg_sum (hdeg : ∀ V : HPlace K F, V.deg = 1) {d : ℕ} (P : Fin d → HPlace K F) :
    HDiv.deg (∑ j, Finsupp.single (P j) (1 : ℤ) : HDiv K F) = d := by
  calc HDiv.deg (∑ j, Finsupp.single (P j) (1 : ℤ) : HDiv K F)
      = ∑ j : Fin d, HDiv.deg (Finsupp.single (P j) (1 : ℤ) : HDiv K F) := map_sum (degHom K F) _ _
    _ = ∑ _j : Fin d, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [divisor_deg_single₇, hdeg]; simp
    _ = d := by simp

theorem sum_nonneg {d : ℕ} (P : Fin d → HPlace K F) (V : HPlace K F) :
    0 ≤ (∑ j, Finsupp.single (P j) (1 : ℤ) : HDiv K F) V := by
  classical
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem decomp (D : HDiv K F) (hD : ∀ V, 0 ≤ D V) :
    ∃ l : List (HPlace K F), (l.map fun V => (Finsupp.single V (1 : ℤ) : HDiv K F)).sum = D := by
  classical
  obtain ⟨D', rfl⟩ : ∃ D' : HPlace K F →₀ ℕ,
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) D' = D := by
    refine ⟨D.mapRange Int.toNat (by simp), ?_⟩
    ext V
    simp [Int.toNat_of_nonneg (hD V)]
  clear hD
  refine Finsupp.induction D' ⟨[], by simp⟩ ?_
  rintro a b f - - ⟨l, hl⟩
  refine ⟨List.replicate b a ++ l, ?_⟩
  rw [List.map_append, List.sum_append, hl, map_add, List.map_replicate, List.sum_replicate]
  congr 1
  simp [Finsupp.smul_single]

theorem sum_get (l : List (HPlace K F)) :
    (∑ j : Fin l.length, Finsupp.single (l.get j) (1 : ℤ) : HDiv K F) =
      (l.map fun V => (Finsupp.single V (1 : ℤ) : HDiv K F)).sum := by
  simpa using Fin.sum_univ_fun_getElem l (fun V => (Finsupp.single V (1 : ℤ) : HDiv K F))


theorem poleDiv_apply (E : HDiv K F) (W : HPlace K F) : poleDiv E W = max 0 (-(E W)) := by
  simp [poleDiv]

theorem fdeg_le_iff_exists_le (hAC : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hG : IsGenus K F g)
    (x : F) (d : ℕ) : functionDegree₂ K F x ≤ d ↔ ∃ d' ≤ d, HasPoleDegreeAtMost K F x d' := by
  classical
  have := hAC
  obtain ⟨-, hunif, hdiv, hL0, -, hdeg, -⟩ := V.CBaseT_base K F hF
  have key := fun {f : F} (hf : ¬ IsAlgebraic K f) {E : HDiv K F} (hE : IsDivOf K F f E) =>
    key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor (K := K) (F := F) g) hAC hF hG hunif hdeg hL0 hf hE
  constructor
  · intro h
    by_cases hx : IsAlgebraic K x
    · obtain ⟨c, rfl⟩ := hF.2.2 x hx
      refine ⟨0, Nat.zero_le _, Fin.elim0, ?_⟩
      rw [mem_riemannRochSpace_iff₄]
      intro V t _
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finsupp.coe_zero, Pi.zero_apply, neg_zero,
        zpow_zero]
      exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    · obtain ⟨E, hE⟩ := hdiv x (ne_zero_of_not_isAlgebraic hx)
      obtain ⟨l, hl⟩ := decomp (poleDiv E) (fun V => by rw [poleDiv_apply]; exact le_max_left _ _)
      have hsum := (sum_get l).trans hl
      have hd := deg_sum hdeg (fun j : Fin l.length => l.get j)
      rw [hsum, ← key hx hE] at hd
      refine ⟨l.length, by omega, fun j => l.get j, ?_⟩
      rw [hsum, mem_riemannRochSpace_iff₄]
      refine V.inL_of_isDivOf_of_neg_le₄ hE fun W => ?_
      rw [poleDiv_apply]
      have := le_max_right 0 (-(E W))
      linarith
  · rintro ⟨d', hd', P, hP⟩
    by_cases hx : IsAlgebraic K x
    · rw [functionDegree_eq_zero_of_isAlgebraic₂ hF hx]; exact Nat.zero_le _
    · obtain ⟨E, hE⟩ := hdiv x (ne_zero_of_not_isAlgebraic hx)
      rw [mem_riemannRochSpace_iff₄] at hP
      have h := V.neg_le_of_isDivOf_of_inL hunif hE hP
      have hm : (poleDiv E).deg ≤ HDiv.deg (∑ j, Finsupp.single (P j) (1 : ℤ) : HDiv K F) := by
        apply divisor_deg_mono
        intro W
        rw [poleDiv_apply]
        exact max_le (sum_nonneg P W) (by linarith [h W])
      rw [deg_sum hdeg, ← key hx hE] at hm
      omega

end FunctionDegreePoleDivisor
end G
end PadicSections
