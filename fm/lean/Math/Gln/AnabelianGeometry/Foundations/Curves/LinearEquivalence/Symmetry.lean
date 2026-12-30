import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerFields

namespace PadicSections
namespace G

open B

theorem normalFormPullback_holds : NormalFormPullback := by
  intro l k F k' F' _ _ _ _ _ _ β hdeg N'
  let e := Finsupp.domCongr (M := ℤ) β
  have hE : ∀ (Y : HDiv k' F') (V : HPlace k F), e.symm Y V = Y (β V) := by
    intro Y V
    simp [e, Finsupp.domCongr_symm, Finsupp.domCongr_apply]
  have hE' : ∀ (X : HDiv k F) (V : HPlace k F), e X (β V) = X V := by
    intro X V
    simp [e, Finsupp.domCongr_apply]
  let N : DisjointReducedDivisorNormalForm l k F :=
    { E := fun c => e.symm (N'.E c)
      red := fun c V => by rw [hE]; exact N'.red c (β V)
      deg0 := fun c => by
        have := hdeg (e.symm (N'.E c))
        change HDiv.deg (e (e.symm (N'.E c))) = _ at this
        rw [AddEquiv.apply_symm_apply] at this
        rw [← this]; exact N'.deg0 c
      disj := fun c c' V hcc h => by
        rw [hE] at h ⊢; exact N'.disj c c' (β V) hcc h
      range := fun c hc => by
        change e.symm (N'.E c) = 0
        rw [N'.range c hc, map_zero] }
  have hsum : e N.sum = N'.sum := by
    unfold DisjointReducedDivisorNormalForm.sum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_zsmul]
    change (c : ℤ) • e (e.symm (N'.E c)) = _
    rw [AddEquiv.apply_symm_apply]
  refine ⟨N, hsum, ?_, ?_, ?_⟩
  · intro D j
    unfold DisjointReducedDivisorNormalForm.M
    change e _ = _
    rw [map_add, map_zsmul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [map_zsmul]
    change _ • e (e.symm (N'.E c)) = _
    rw [AddEquiv.apply_symm_apply]
  · intro h1 h0
    apply h1
    have : e (N.E 1) = 0 := by rw [h0, map_zero]
    change e (e.symm (N'.E 1)) = 0 at this
    rwa [AddEquiv.apply_symm_apply] at this
  · intro X hX c V hV
    change e.symm (N'.E c) V = 0
    rw [hE]
    apply hX c (β V)
    rw [hE']; exact hV

theorem swapSidesOfInputs_holds : SwapSidesOfInputs := by
  intro l k F k' F' _ _ _ _ _ _ β S BB BB' hin
  have hE : ∀ (Y : HDiv k' F') (V : HPlace k F), Finsupp.domCongr β.symm Y V = Y (β V) := by
    intro Y V; simp [Finsupp.domCongr_apply]
  have hE' : ∀ (X : HDiv k F) (V : HPlace k F), Finsupp.domCongr β X (β V) = X V := by
    intro X V; simp [Finsupp.domCongr_apply]
  refine ⟨fun f' f h => (hin.nz f f' h).symm, fun f' hf' => hin.tot' f' hf',
    fun f hf => hin.tot f hf, fun f' f g' g h1 h2 => hin.mul f f' g g' h1 h2, ?_, ?_⟩
  · intro f' f D' D hS hD' hD
    obtain ⟨N, hN⟩ := hin.div f f' D D' hS hD hD'
    refine ⟨-(Finsupp.domCongr β.symm N), ?_⟩
    ext V
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, hE, hE, hN,
      Finsupp.add_apply, Finsupp.smul_apply, hE']
    simp
  · intro f' f D' D hS hD' hD hnp
    obtain ⟨N, hN⟩ := hin.div f f' D D' hS hD hD'
    have hnp' : LNotPow l D := by
      obtain ⟨W, hW⟩ := hnp
      refine ⟨β.symm W, fun hd => hW ?_⟩
      rw [hN, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have : Finsupp.domCongr β D W = D (β.symm W) := by simp [Finsupp.domCongr_apply]
      rw [this]
      exact dvd_add hd (dvd_mul_right _ _)
    exact (hin.ord f f' D D' hS hD hD' hnp').symm

end G
end PadicSections
