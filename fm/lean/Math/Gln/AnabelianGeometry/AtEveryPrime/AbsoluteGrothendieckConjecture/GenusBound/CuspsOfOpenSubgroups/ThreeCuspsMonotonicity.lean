import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCuspsMonotonicity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem t3_mono_atEveryPrime (X : CtxAtEveryPrime p) (V V' : Subgroup X.F) (hV' : V' ≤ V) (h : T3AtEveryPrime X V) : T3AtEveryPrime X V' := by
  obtain ⟨c, t, hT⟩ := h
  exact ⟨c, t, fun i j hc ⟨v, hv, s, hs, he⟩ => hT i j hc ⟨v, hV' hv, s, hs, he⟩⟩

theorem t3_card_atEveryPrime (X : CtxAtEveryPrime p) (V : Subgroup X.F) (h : T3AtEveryPrime X V) (N : ℕ) (c : Fin N → Fin X.n)
    (t : Fin N → X.F) (hD : RepresentsCuspsAtEveryPrime X V c t) : 3 ≤ N := by
  obtain ⟨c3, t3, hT⟩ := h
  choose k hk _ using fun i : Fin 3 => hD (c3 i) (t3 i)
  have hinj : Function.Injective k := by
    intro i j hij
    obtain ⟨hci, v, hv, s, hs, he⟩ := hk i
    obtain ⟨hcj, v', hv', s', hs', he'⟩ := hk j
    rw [hij] at hci he
    have hcc : c3 j = c3 i := hcj.symm.trans hci
    rw [← hcc] at hs
    refine (hT j i hcc ⟨v * v'⁻¹, V.mul_mem hv (V.inv_mem hv'), s'⁻¹ * s,
      (Cyc _).mul_mem ((Cyc _).inv_mem hs') hs, ?_⟩).symm
    rw [he, he']; group
  simpa using Fintype.card_le_of_injective k hinj

theorem t3_cyc_one_atEveryPrime (X : CtxAtEveryPrime p) (z : X.F) (hz : z ∈ Cyc (1 : X.F)) : z = 1 := by
  have h1 : z ∈ closure ((Subgroup.zpowers (1 : X.F) : Subgroup X.F) : Set X.F) := hz
  rw [Subgroup.zpowers_one_eq_bot, Subgroup.coe_bot, closure_singleton] at h1
  exact h1

theorem t3_x_ne_atEveryPrime (X : CtxAtEveryPrime p) (c : Fin X.n) : X.x c ≠ 1 :=
  (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c).1

theorem t3_y_ne_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (X : CtxAtEveryPrime p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F))
    (c : Fin X.n) (t y v : X.F) (hy : Cyc (t * X.x c * t⁻¹) ⊓ V = Cyc (v * y * v⁻¹)) : y ≠ 1 := by
  intro h1
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have ha : t * X.x c * t⁻¹ ≠ 1 := by
    intro h'; apply t3_x_ne_atEveryPrime X c
    calc X.x c = t⁻¹ * (t * X.x c * t⁻¹) * t := by group
      _ = 1 := by rw [h']; group
  have hk := AbsoluteGrothendieck.CrossedProductTowers.CP.relIndex_cyc_pos V (t * X.x c * t⁻¹)
  have hmem : (t * X.x c * t⁻¹) ^ V.relIndex (Cyc (t * X.x c * t⁻¹)) ∈ Cyc (v * y * v⁻¹) := by
    rw [← hy, ← AbsoluteGrothendieck.CrossedProductTowers.CP.cyc_pow_relIndex_eq_cyc_inf V hV]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _
  rw [h1, mul_one, mul_inv_cancel] at hmem
  exact (genusZeroGroupCentreless_holds_atEveryPrime p h X c t _ (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _) ha).1 _ hk (t3_cyc_one_atEveryPrime X _ hmem)

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
