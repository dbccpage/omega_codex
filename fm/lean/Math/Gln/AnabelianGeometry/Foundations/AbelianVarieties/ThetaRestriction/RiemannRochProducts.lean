import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace RiemannRochSpaceProducts

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem frameSign_zero (Φ : C.Frm) (V : C.CurvePlace₂) : Cv.sg Φ (0 : C.Dv) V = 1 := by
  simp [Cv.sg]

theorem frameSign_add (Φ : C.Frm) (Z Z' : C.Dv) (V : C.CurvePlace₂) :
    Cv.sg Φ (Z + Z') V = Cv.sg Φ Z V * Cv.sg Φ Z' V := by
  have key : ∀ Z : C.Dv, (∑ W ∈ Z.support with Φ.lt W V, Z W) =
      Z.sum (fun W m => if Φ.lt W V then m else 0) := by
    intro Z; simp only [Finsupp.sum, Finset.sum_filter]
  unfold Cv.sg
  rw [key, key, key, Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by split_ifs <;> simp), zpow_add₀ (by norm_num)]

theorem frameSign_sum (Φ : C.Frm) {n : ℕ} (Z : Fin n → C.Dv) (V : C.CurvePlace₂) :
    Cv.sg Φ (∑ j, Z j) V = ∏ j, Cv.sg Φ (Z j) V := by
  induction n with
  | zero => simp [frameSign_zero]
  | succ m ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, frameSign_add, ih]

theorem placeValue_one₇ (V : C.CurvePlace₂) : C.vl V 1 = 1 := by
  unfold Cv.vl
  have hex : ∃ a : Ω, V.1.valuation (1 - algebraMap Ω C.F a) < 1 := ⟨1, by simp⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  by_contra hne
  have h1 : (1 : Ω) - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hc : algebraMap Ω C.F (1 - Classical.choose hex) ≠ 0 := (map_ne_zero _).2 h1
  have he : algebraMap Ω C.F (1 - Classical.choose hex) = 1 - algebraMap Ω C.F (Classical.choose hex) := by
    simp
  rw [← he] at hs
  have hle : V.1.valuation (algebraMap Ω C.F (1 - Classical.choose hex)) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have hle' : V.1.valuation (algebraMap Ω C.F (1 - Classical.choose hex))⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have hpos : 0 < V.1.valuation (algebraMap Ω C.F (1 - Classical.choose hex)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  rw [map_inv₀, inv_le_one₀ hpos] at hle'
  exact absurd (lt_of_lt_of_le hs hle') (lt_irrefl _)

theorem mem_riemannRochSpace_mul {D D' : C.Dv} {f f' : C.F} (h : B.InL D f) (h' : B.InL D' f') :
    B.InL (D + D') (f * f') := by
  intro V t ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (h V t ht) (h' V t ht)

theorem mem_riemannRochSpace_prod {n : ℕ} (D : Fin n → C.Dv) (f : Fin n → C.F) (h : ∀ j, B.InL (D j) (f j)) :
    B.InL (∑ j, D j) (∏ j, f j) := by
  induction n with
  | zero =>
    intro V t ht
    simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    exact mem_riemannRochSpace_mul (h 0) (ih (fun j => D j.succ) (fun j => f j.succ) (fun j => h j.succ))

end RiemannRochSpaceProducts

end PadicSections.G.ThetaVarieties
