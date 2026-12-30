import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.PowerLaw

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

def st_Fn (A : Fin g → MvPowerSeries (Fin g) K) (F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K)
    (η : MvPowerSeries (Fin g ⊕ Fin g) K) (β : K) (j : Fin g) :
    Fin g → MvPowerSeries (Fin g ⊕ Fin g) K :=
  Function.update (fun i => subst (both A) (F i)) j
    (C β⁻¹ * ((1 + C β * X (Sum.inl j)) * (1 + C β * X (Sum.inr j)) *
      (1 + C β * subst (both A) η) - 1))

theorem st_newLaw {Z Z' A : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (hZ : Coord Z) (hL : Law Z F)
    (hF0 : ∀ i, constantCoeff (F i) = 0) (hZ'0 : ∀ i, constantCoeff (Z' i) = 0)
    (hA0 : ∀ i, constantCoeff (A i) = 0) (hcomp : ∀ i, Z i = subst Z' (A i))
    {E q q' : MvPowerSeries (Fin g) K} {η : MvPowerSeries (Fin g ⊕ Fin g) K} {β : K} {j : Fin g}
    (hβ : β ≠ 0) (hZ'j : Z' j = C β⁻¹ * (E * subst Z q' - 1)) (hZ'i : ∀ i, i ≠ j → Z' i = Z i)
    (hEa : addV E = inL E * inR E) (hH : inL q * inR q * subst F q' - 1 = C β * η)
    (hqq : q * q' = 1) : Law Z' (st_Fn A F η β j) := by
  have hsb : HasSubst (both Z) := st_hs (both_const hZ.1)
  have hsb' : HasSubst (both Z') := st_hs (both_const hZ'0)
  intro i
  by_cases hij : i = j
  · subst hij
    rw [st_Fn, Function.update_self]
    have eG : 1 + C β * Z' i = E * subst Z q' := by
      rw [hZ'j, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ, map_one, one_mul]; ring
    have eA : 1 + C β * addV (Z' i) = inL E * inR E * subst (both Z) (subst F q') := by
      have h1 : addV (1 + C β * Z' i) = 1 + C β * addV (Z' i) := by
        rw [addV_add, addV_one, addV_mul, addV_C]
      rw [← h1, eG, addV_mul, hEa, addV_subst hZ.1 hF0 hL]
    have eL : 1 + C β * inL (Z' i) = inL E * subst (both Z) (inL q') := by
      have h1 : inL (1 + C β * Z' i) = 1 + C β * inL (Z' i) := by
        rw [inL_add₂, inL_one₂, inL_mul₂, inL_C]
      rw [← h1, eG, inL_mul₂, inL_subst hZ.1]
    have eR : 1 + C β * inR (Z' i) = inR E * subst (both Z) (inR q') := by
      have h1 : inR (1 + C β * Z' i) = 1 + C β * inR (Z' i) := by
        rw [st_inR_add, st_inR_one, st_inR_mul, st_inR_C]
      rw [← h1, eG, st_inR_mul, inR_subst hZ.1]
    have eη : 1 + C β * subst (both Z) η = subst (both Z) (inL q * inR q * subst F q') := by
      rw [sub_eq_iff_eq_add'] at hH
      rw [hH, subst_add hsb, st_subst_one hsb, subst_C_mul hsb]
    have hLq : inL q * inL q' = 1 := by rw [← inL_mul₂, hqq, inL_one₂]
    have hRq : inR q * inR q' = 1 := by rw [← st_inR_mul, hqq, st_inR_one]
    have key : (1 + C β * inL (Z' i)) * (1 + C β * inR (Z' i)) * (1 + C β * subst (both Z) η) =
        1 + C β * addV (Z' i) := by
      rw [eL, eR, eη, eA]
      calc inL E * subst (both Z) (inL q') * (inR E * subst (both Z) (inR q')) *
            subst (both Z) (inL q * inR q * subst F q')
          = inL E * inR E * (subst (both Z) (inL q') * subst (both Z) (inR q') *
              subst (both Z) (inL q * inR q * subst F q')) := by ring
        _ = inL E * inR E * subst (both Z) ((inL q * inL q') * (inR q * inR q') * subst F q') := by
            rw [← subst_mul hsb, ← subst_mul hsb]; congr 2; ring
        _ = inL E * inR E * subst (both Z) (subst F q') := by rw [hLq, hRq, one_mul, one_mul]
    simp only [subst_C_mul hsb', subst_sub hsb', subst_mul hsb', subst_add hsb',
      st_subst_one hsb', subst_X hsb']
    have hbl : both Z' (Sum.inl i) = inL (Z' i) := rfl
    have hbr : both Z' (Sum.inr i) = inR (Z' i) := rfl
    rw [hbl, hbr, ← both_comp hZ'0 hA0 hcomp η, key, add_sub_cancel_left, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hβ, map_one, one_mul]
  · rw [st_Fn, Function.update_of_ne hij, hZ'i i hij, hL i, both_comp hZ'0 hA0 hcomp]

end

end AbsoluteGrothendieck.UltrametricPolydiscs
