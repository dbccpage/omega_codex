import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCuspsExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCuspsMonotonicity

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem three_le_card_cusps_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (X : CtxAtEveryPrime p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F))
    (h3 : T3AtEveryPrime X V) : N3AtEveryPrime X V := by
  obtain ⟨g', m, α', β', y, hMS, hC, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x
    X.hyp.1.2.2.1 X.hyp.2.1 V hV ⟨0, X.hyp.2.1.1⟩
  refine ⟨g', m + 1, α', β', y, hMS, hC, ?_⟩
  obtain ⟨c, t, hT⟩ := h3
  choose e v hv hcy using fun i : Fin 3 => hC.2 (c i) (t i)
  have hinj : Function.Injective e := by
    intro i j hij
    have hd1 : v j * (y (e j) : X.F) * (v j)⁻¹ ∈ Cyc (t j * X.x (c j) * (t j)⁻¹) := by
      have h0 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self (v j * (y (e j) : X.F) * (v j)⁻¹)
      rw [← hcy j] at h0; exact (Subgroup.mem_inf.1 h0).1
    have hd2 : v j * (y (e j) : X.F) * (v j)⁻¹ ∈
        Cyc ((v j * (v i)⁻¹ * t i) * X.x (c i) * (v j * (v i)⁻¹ * t i)⁻¹) := by
      rw [AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc]
      have h0 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self (v i * (y (e i) : X.F) * (v i)⁻¹)
      rw [← hcy i] at h0
      have h00 := (AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc (t i) _ _).1 (Subgroup.mem_inf.1 h0).1
      rw [hij] at h00
      convert h00 using 1; group
    have hne : v j * (y (e j) : X.F) * (v j)⁻¹ ≠ 1 := by
      intro h1
      apply t3_y_ne_atEveryPrime h X V hV (c j) (t j) _ (v j) (hcy j)
      calc (y (e j) : X.F) = (v j)⁻¹ * (v j * (y (e j) : X.F) * (v j)⁻¹) * v j := by group
        _ = 1 := by rw [h1]; group
    obtain ⟨hcc, hs⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 _ _ _ _ _ hne hd2 hd1
    exact hT i j hcc ⟨v j * (v i)⁻¹, V.mul_mem (hv j) (V.inv_mem (hv i)), _, hs, by group⟩
  simpa using Fintype.card_le_of_injective e hinj

theorem t3_cyc_ker_atEveryPrime {P : Type} [Group P] (X : CtxAtEveryPrime p) (T : X.F →* P) (hT : IsLocallyConstant T)
    (y s : X.F) (hy : T y = 1) (hs : s ∈ Cyc y) : T s = 1 := by
  have hk : IsClosed ((T.ker : Subgroup X.F) : Set X.F) := by
    have : ((T.ker : Subgroup X.F) : Set X.F) = {z | T z = 1} := by ext; simp
    rw [this]; exact (hT.isClopen_fiber 1).isClosed
  have hle : Cyc y ≤ T.ker := Subgroup.topologicalClosure_minimal _
    (by rw [Subgroup.zpowers_le, MonoidHom.mem_ker]; exact hy) hk
  exact (MonoidHom.mem_ker).1 (hle hs)

theorem t3_exists_atEveryPrime (X : CtxAtEveryPrime p) (h2 : 2 ≤ X.n) : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ T3AtEveryPrime X N := by
  by_cases h3 : 3 ≤ X.n
  · refine ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun i => ⟨i, by omega⟩, fun _ => 1,
      fun i j hc _ => ?_⟩
    exact Fin.ext (by simpa using congrArg Fin.val hc)
  · have hg : 0 < X.g := by have := X.hyp.2.1.2.1; omega
    have hrel : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel (fun i : Fin X.g => if i = ⟨0, hg⟩ then Multiplicative.ofAdd (1 : ZMod p) else 1)
        (fun _ => 1) (fun _ : Fin X.n => 1) = 1 := by simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel]
    obtain ⟨T, ⟨hT, hα, -, hx⟩, -⟩ := X.hyp.2.1.2.2.2 (Multiplicative (ZMod p))
      (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_zmod_pgroup p) _ _ _ hrel
    refine ⟨T.ker, ?_, ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩], ![1, X.α ⟨0, hg⟩, 1], ?_⟩
    · have : ((T.ker : Subgroup X.F) : Set X.F) = {z | T z = 1} := by ext; simp
      rw [this]; exact hT.isOpen_fiber 1
    · intro i j hc ⟨v, hv, s, hs, he⟩
      have hv1 : T v = 1 := (MonoidHom.mem_ker).1 hv
      have hs1 : T s = 1 := t3_cyc_ker_atEveryPrime X T hT _ s (hx _) hs
      have ha : T (X.α ⟨0, hg⟩) = Multiplicative.ofAdd (1 : ZMod p) := by rw [hα]; simp
      have hne : Multiplicative.ofAdd (1 : ZMod p) ≠ 1 := by simp
      fin_cases i <;> fin_cases j <;> simp at hc he ⊢
      · apply hne; rw [← ha, he]; simp [hv1, hs1]
      · apply hne; have := congrArg T he; simp [hv1, hs1, ha] at this; exact this.symm

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
