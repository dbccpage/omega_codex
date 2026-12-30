import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.CuspSeparation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.CuspSeparationLemmas

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_forms_separating_cusps₂_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (hn : 2 ≤ X.n) (c c' : Fin X.n) (t t' : X.F)
    (hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (t' * X.x c' * t'⁻¹)) :
    ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ ∃ y ∈ Cyc (t * X.x c * t⁻¹) ⊓ W,
      ∃ y' ∈ Cyc (t' * X.x c' * t'⁻¹) ⊓ W, ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A W, ∃ w' ∈ WeightOneHomomorphismsAtEveryPrime A W,
        w y = 0 ∧ w y' ≠ 0 ∧ w' y ≠ 0 ∧ w' y' = 0 := by
  classical
  obtain ⟨t'', h1, h2⟩ := exists_third_cusp_group_atEveryPrime h A hn c t (Cyc (t' * X.x c' * t'⁻¹))
  have n12 : t * X.x c * t⁻¹ ≠ t' * X.x c' * t'⁻¹ := fun he => hne (by rw [he])
  have n13 : t * X.x c * t⁻¹ ≠ t'' * X.x c * t''⁻¹ := fun he => h1 (by rw [he])
  have n23 : t' * X.x c' * t'⁻¹ ≠ t'' * X.x c * t''⁻¹ := fun he => h2 (by rw [he])
  let T : Set X.F := {g | g * (t * X.x c * t⁻¹) * g⁻¹ = t' * X.x c' * t'⁻¹} ∪
    {g | g * (t * X.x c * t⁻¹) * g⁻¹ = t'' * X.x c * t''⁻¹} ∪
    {g | g * (t' * X.x c' * t'⁻¹) * g⁻¹ = t'' * X.x c * t''⁻¹}
  have hcj : ∀ e : X.F, Continuous fun g : X.F => g * e * g⁻¹ := fun e =>
    (continuous_id.mul continuous_const).mul continuous_inv
  have hT : IsClosed T := ((isClosed_eq (hcj _) continuous_const).union
    (isClosed_eq (hcj _) continuous_const)).union (isClosed_eq (hcj _) continuous_const)
  have h1T : (1 : X.F) ∈ Tᶜ := by
    simp only [T, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, one_mul, inv_one, mul_one]
    tauto
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hT.isOpen_compl h1T
  let W : Subgroup X.F := H.toOpenSubgroup.toSubgroup
  have hWo : IsOpen (W : Set X.F) := H.toOpenSubgroup.isOpen'
  have hWT : ∀ g ∈ W, g ∉ T := fun g hg => hH hg
  obtain ⟨-, N, ci, ti, huq, hmain⟩ := h.h.cuspCondition₂ X A W hWo
  obtain ⟨i, hi, -⟩ := huq c t
  obtain ⟨i', hi', -⟩ := huq c' t'
  obtain ⟨i'', hi'', -⟩ := huq c t''
  have m1 : i ≠ i' := by
    rintro rfl
    obtain ⟨g, hg, hge⟩ := sep_idx_atEveryPrime hi hi'
    exact hWT g hg (Or.inl (Or.inl hge))
  have m2 : i ≠ i'' := by
    rintro rfl
    obtain ⟨g, hg, hge⟩ := sep_idx_atEveryPrime hi hi''
    exact hWT g hg (Or.inl (Or.inr hge))
  have m3 : i' ≠ i'' := by
    rintro rfl
    obtain ⟨g, hg, hge⟩ := sep_idx_atEveryPrime hi' hi''
    exact hWT g hg (Or.inr hge)
  obtain ⟨hcyc, -, hr⟩ := hmain (fun j => (ti j * X.x (ci j) * (ti j)⁻¹) ^
    W.relIndex (Cyc (ti j * X.x (ci j) * (ti j)⁻¹))) (fun j => rfl)
  obtain ⟨-, w, hw, hwy⟩ := hr (Pi.single i' 1 - Pi.single i'' 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨-, w', hw', hwy'⟩ := hr (Pi.single i 1 - Pi.single i'' 1) (by simp [Finset.sum_sub_distrib])
  obtain ⟨y, hy, hyw⟩ := exists_mem_cusp_group_form_apply_eq_atEveryPrime (A := A) hi (hcyc i)
  obtain ⟨y', hy', hyw'⟩ := exists_mem_cusp_group_form_apply_eq_atEveryPrime (A := A) hi' (hcyc i')
  refine ⟨W, hWo, y, hy, y', hy', w, hw, w', hw', ?_, ?_, ?_, ?_⟩
  · rw [hyw w hw, hwy i]
    simp [Pi.single_apply, m1, m2]
  · rw [hyw' w hw, hwy i']
    simp [Pi.single_apply, m3]
  · rw [hyw w' hw', hwy' i]
    simp [Pi.single_apply, m2]
  · rw [hyw' w' hw', hwy' i']
    simp [Pi.single_apply, m1.symm, m3]

end

end AbsoluteGrothendieck.W82.Md
