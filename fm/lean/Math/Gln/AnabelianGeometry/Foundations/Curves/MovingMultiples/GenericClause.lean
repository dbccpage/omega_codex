import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.TranscendenceEquality

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem movingMultiplesClause_of_clauses (hJ5 : J5) (hJ6 : J6) (hJ12 : JacobianTwelfthClause) (hAc : PlaceDivisorThirdStatement) : MovingMultiplesClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L P X n hL hk0 hP hX hXL hn
  have h0 := c0_of p K k Ω hp hU
  obtain ⟨-, hiff, -⟩ := hJ6 p K k Ω hp hU C hC L hL
  have hA₀ := pointSum_sub_nInf_mem_div0 hp hU C hC P
  have hY := nInf_sub_kappa_mem_div0 hp hU C hC
  have hYL := divisorClassField_infinity_sub_thetaCharacteristic_le hJ5 hAc hp hU C hC L hL
  have hgA : C.Gen L (C.PlaceSumDivisor₂ P - C.nInf C.g) := (hiff _ hA₀).2 ⟨P, hP, by rw [sub_self]; exact zero_mem _⟩
  generalize C.PlaceSumDivisor₂ P - C.nInf C.g = A₀ at hA₀ hgA ⊢
  generalize hYd : C.nInf ((C.g : ℤ) - 1) - C.κ = Y at hY hYL
  have hZ : Y - X - n • A₀ ∈ B.DegreeZeroDivisors Ω C.F := sub_mem (sub_mem hY hX) (zsmul_mem hA₀ n)
  have hnA : n • A₀ = (Y - X) - (Y - X - n • A₀) := by abel
  have hflnA : C.fl (n • A₀) ≤ L ⊔ C.fl (Y - X - n • A₀) := by
    have h1 := (hJ5 p K k Ω hp hU C hC L (Y - X) _ (sub_mem hY hX) hZ).2.2.2.2.2.1
    have h2 : C.fl (n • A₀) = C.fl ((Y - X) - (Y - X - n • A₀)) := congrArg C.fl hnA
    have h3 : C.fl (Y - X) ≤ L :=
      (hJ5 p K k Ω hp hU C hC L Y X hY hX).2.2.2.2.2.1.trans (sup_le hYL hXL)
    rw [h2]
    exact h1.trans (sup_le_sup_right h3 _)
  have htrZ : Algebra.trdeg K (C.fl (Y - X - n • A₀)) ≤ C.g :=
    (hJ5 p K k Ω hp hU C hC L _ _ hZ hZ).2.2.2.2.1
  obtain ⟨L', hL', hle', halg'⟩ := h0.2.2.1 L (C.fl (Y - X - n • A₀)) hL.2
    (htrZ.trans_lt (Cardinal.natCast_lt_aleph0))
  have hflA : C.fl A₀ ≤ L' := divisorClassField_le_of_zsmul_le hJ5 hJ12 hp hU C hC L' hL' A₀ hA₀ n hn (hflnA.trans hle')
  have hGZ : C.Gen L (Y - X - n • A₀) :=
    trdeg_adjoin_eq_of_trdeg_adjoin_eq L L' _ _ C.g (le_sup_left.trans hle') hflA halg' htrZ hgA
  obtain ⟨Q, hQ, hQe⟩ := (hiff _ hZ).1 hGZ
  refine ⟨Q, hQ, ?_⟩
  have e2 : C.nInf (2 * (C.g : ℤ) - 1) = C.nInf ((C.g : ℤ) - 1) + C.nInf C.g := by
    rw [← nInf_add]; congr 1; ring
  have e : C.κ + X + n • A₀ - (C.nInf (2 * (C.g : ℤ) - 1) - C.PlaceSumDivisor₂ Q) =
      -((Y - X - n • A₀) - (C.PlaceSumDivisor₂ Q - C.nInf C.g)) := by
    rw [e2, ← hYd]; abel
  rw [e]; exact neg_mem hQe

end PadicSections.G.ThetaVarieties
