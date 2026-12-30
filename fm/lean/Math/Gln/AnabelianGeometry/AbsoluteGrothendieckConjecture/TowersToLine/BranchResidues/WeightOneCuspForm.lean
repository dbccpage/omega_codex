import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.SameClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.PadicPowers

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X}

theorem padicInt_coe_injective : Function.Injective (GaussFieldAbelConverse.zc p) := fun _ _ h =>
  Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)

theorem commute_of_mem_cyc₃ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    {x s : F} (hs : s ∈ Cyc x) : s * x = x * s := by
  have hc : ∀ a b : Subgroup.zpowers x, a * b = b * a := fun a b => by
    obtain ⟨a, i, rfl⟩ := a
    obtain ⟨b, j, rfl⟩ := b
    exact Subtype.ext (zpow_mul_comm x i j)
  let C := (Subgroup.zpowers x).commGroupTopologicalClosure hc
  have hx : x ∈ Cyc x := self_cyc x
  have := @mul_comm _ C.toCommMagma ⟨s, hs⟩ ⟨x, hx⟩
  exact congrArg Subtype.val this

theorem weightOne_apply_conj {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) {v z : X.F} (hv : v ∈ V)
    (hz : z ∈ V) : w (v * z * v⁻¹) = w z := by
  have h1 := hw.2.1
  rw [h1 _ (V.mul_mem hv hz) _ (V.inv_mem hv), h1 _ hv _ hz, CU.additiveOn_apply_inv h1 hv]
  ring

theorem exists_weight_one_form_cusp_pow_eq_one (h : In p) (hn : 2 ≤ X.n) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (c : Fin X.n)
    (t : X.F) : ∃ (e : ℕ) (w : X.F → ℂ_[p]), 0 < e ∧ w ∈ WeightOneHomomorphisms A V ∧ (t * X.x c * t⁻¹) ^ e ∈ V ∧
      w ((t * X.x c * t⁻¹) ^ e) = 1 := by
  classical
  obtain ⟨-, N, ci, ti, huq, hmain⟩ := h.cuspCondition₂ X A V hV
  obtain ⟨c', hc'⟩ : ∃ c' : Fin X.n, c' ≠ c := by
    by_contra hno
    push Not at hno
    have h01 := (hno ⟨0, by omega⟩).trans (hno ⟨1, by omega⟩).symm
    simp [Fin.ext_iff] at h01
  obtain ⟨i0, ⟨hci0, v1, hv1, s, hs, ht⟩, -⟩ := huq c t
  obtain ⟨i1, ⟨hci1, -⟩, -⟩ := huq c' 1
  have hi : i0 ≠ i1 := by
    intro e
    subst e
    exact hc' (hci1.symm.trans hci0)
  subst hci0
  subst ht
  obtain ⟨hcyc, -, hr⟩ := hmain (fun i => (ti i * X.x (ci i) * (ti i)⁻¹) ^
    V.relIndex (Cyc (ti i * X.x (ci i) * (ti i)⁻¹))) (fun i => rfl)
  set e := V.relIndex (Cyc (ti i0 * X.x (ci i0) * (ti i0)⁻¹)) with he
  set y0 := (ti i0 * X.x (ci i0) * (ti i0)⁻¹) ^ e with hy0
  let r : Fin N → ℤ_[p] := Pi.single i0 1 - Pi.single i1 1
  have hsum : ∑ i, r i = 0 := by simp [r, Finset.sum_sub_distrib]
  obtain ⟨-, w, hw, hwy⟩ := hr r hsum
  have hw0 : w y0 = 1 := by
    rw [hy0, he, hwy i0]
    simp [r, Pi.single_eq_of_ne hi]
  have hyV : y0 ∈ V := by
    have := self_cyc y0
    rw [hy0, he, hcyc i0] at this
    exact this.2
  have hsx : s * X.x (ci i0) * s⁻¹ = X.x (ci i0) := by rw [commute_of_mem_cyc₃ hs, mul_inv_cancel_right]
  have hconj : (v1 * ti i0 * s * X.x (ci i0) * (v1 * ti i0 * s)⁻¹) ^ e = v1 * y0 * v1⁻¹ := by
    have e1 : v1 * ti i0 * s * X.x (ci i0) * (v1 * ti i0 * s)⁻¹ =
        v1 * (ti i0 * (s * X.x (ci i0) * s⁻¹) * (ti i0)⁻¹) * v1⁻¹ := by group
    rw [e1, hsx, conj_pow]
  refine ⟨e, w, ?_, hw, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · exfalso
      rw [hy0, h0, pow_zero, CU.additiveOn_apply_one₂ hw.2.1] at hw0
      exact zero_ne_one hw0
    · exact h0
  · rw [hconj]
    exact V.mul_mem (V.mul_mem hv1 hyV) (V.inv_mem hv1)
  · rw [hconj, weightOne_apply_conj hw hv1 hyV, hw0]

end
end AbsoluteGrothendieck.TowerFormsPoints.S8
