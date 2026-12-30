import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Marking
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.SmallOpenSubgroup

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_markSys_last_cusp_eq_inf_atEveryPrime (X : CtxAtEveryPrime p) (c : Fin X.n) (t : X.F) (U : Subgroup X.F) (hU : IsOpen (U : Set X.F)) :
    ∃ (g' m : ℕ) (α' β' : Fin g' → U) (y : Fin (m + 1) → U), MarkSys p α' β' y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x U y ∧
      Cyc (y (Fin.last m) : X.F) = Cyc (t * X.x c * t⁻¹) ⊓ U := by
  obtain ⟨g', m, α', β', y, h1, ⟨h2, h3⟩, h4⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n _ _ _ X.hyp.1.2.2.1
    (markSys_conj X.α X.β X.x X.hyp.2.1 t) U hU c
  refine ⟨g', m, α', β', y, h1, ⟨fun e => ?_, fun c' s => ?_⟩, h4⟩
  · obtain ⟨c', s, hs⟩ := h2 e
    exact ⟨c', s * t, by rw [hs]; congr 2; group⟩
  · obtain ⟨e, v, hv, h⟩ := h3 c' (s * t⁻¹)
    exact ⟨e, v, hv, by rw [← h]; congr 2; group⟩

theorem exists_marking_capped_cusp_last_atEveryPrime (hCus : Cus_Cut_atEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (U : Subgroup X.F)
    (hU : IsOpen (U : Set X.F)) (hN : c = c0 → ∀ n ∈ U, n * t ∉ Cyc (X.x c0)) (c1 : Fin X.n) (s : Fin 4 → X.F)
    (hs : ∀ j k : Fin 4, ∀ u ∈ U, ∀ a ∈ Cyc (X.x c1), s k = u * s j * a → j = k) (y0 : X.F)
    (hy0 : Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) :
    ∃ (g' m : ℕ) (α' β' : Fin g' → U) (y : Fin (m + 1) → U), MarkSys p α' β' y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x U y ∧
      (∃ v ∈ U, Cyc (y (Fin.last m) : X.F) = Cyc (v * y0 * v⁻¹)) ∧ 3 ≤ m ∧ (∀ e, (y e : X.F) ≠ 1) ∧
      ∃ e1 : Fin m, (y e1.castSucc : X.F) ∈ Cyc (X.x c0) := by
  obtain ⟨g', m, α', β', y, h1, ⟨h2, h3⟩, h4⟩ := exists_markSys_last_cusp_eq_inf_atEveryPrime X c t U hU
  have hmal := (hCus X A U hU).1
  have hne : ∀ e, (y e : X.F) ≠ 1 := by
    intro e he
    obtain ⟨c', r, hr⟩ := h2 e
    obtain ⟨d, hd1, hd⟩ := exists_ne_one_mem_procyclic_cusp_inf_atEveryPrime hCus X A U hU c1 s hs c' r
    rw [← hr, he] at hd
    exact hd1 (procyclic_le_of_isClosed₂ (W := ⊥) (by simp) (Subgroup.one_mem _) hd)
  have hin : ∀ (e : Fin (m + 1)) (c' : Fin X.n) (r v : X.F),
      Cyc (r * X.x c' * r⁻¹) ⊓ U = Cyc (v * y e * v⁻¹) → (y e : X.F) ∈ Cyc (v⁻¹ * r * X.x c' * (v⁻¹ * r)⁻¹) := by
    intro e c' r v h
    have := mem_procyclic_self₃ (v * y e * v⁻¹)
    rw [← h] at this
    simpa [mul_assoc] using cyc_conj_mem v⁻¹ this.1
  have hm : 3 ≤ m := by
    choose e v hv h using fun j => h3 c1 (s j)
    have hinj : Function.Injective e := by
      intro j k hjk
      have b1 := hin _ _ _ _ (h j)
      have b2 := hin _ _ _ _ (h k)
      rw [← hjk] at b2
      exact hs j k (v k * (v j)⁻¹) (U.mul_mem (hv k) (U.inv_mem (hv j))) _
        (hmal _ _ _ _ _ (hne _) b1 b2).2 (by group)
    have := Fintype.card_le_of_injective e hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨e, v, hv, h⟩ := h3 c0 1
  have hel : e ≠ Fin.last m := by
    rintro rfl
    have b1 := hin _ _ _ _ h
    have b2 := mem_procyclic_self₃ (y (Fin.last m) : X.F)
    rw [h4] at b2
    obtain ⟨hc, hb⟩ := hmal _ _ _ _ _ (hne _) b1 b2.1
    exact hN hc.symm v hv (by simpa using hb)
  refine ⟨g', m, _, _, _, markSys_conj α' β' y h1 ⟨v, hv⟩, ⟨fun e' => ?_, fun c' r => ?_⟩, ⟨v, hv, ?_⟩, hm,
    fun e' he => hne e' ?_, e.castPred hel, ?_⟩
  · obtain ⟨c', r, hr⟩ := h2 e'
    refine ⟨c', v * r, ?_⟩
    show Cyc (v * y e' * v⁻¹) = _
    rw [procyclic_conj_eq_inf hv hr]
    congr 2
    group
  · obtain ⟨e', w, hw, h'⟩ := h3 c' r
    refine ⟨e', w * v⁻¹, U.mul_mem hw (U.inv_mem hv), ?_⟩
    show _ = Cyc (w * v⁻¹ * (v * y e' * v⁻¹) * (w * v⁻¹)⁻¹)
    rw [h']
    congr 1
    group
  · show Cyc (v * y (Fin.last m) * v⁻¹) = _
    rw [procyclic_conj_eq_inf hv h4, procyclic_conj_eq_map y0 v, hy0, ← h4, ← procyclic_conj_eq_map, procyclic_conj_eq_inf hv h4]
  · have : v * y e' * v⁻¹ = 1 := he
    simpa using this
  · rw [Fin.castSucc_castPred]
    have := mem_procyclic_self₃ (v * y e * v⁻¹)
    rw [← h] at this
    have h5 := this.1
    rw [one_mul, inv_one, mul_one] at h5
    exact h5

end

end AbsoluteGrothendieck.CrossedProductTowers.GM
