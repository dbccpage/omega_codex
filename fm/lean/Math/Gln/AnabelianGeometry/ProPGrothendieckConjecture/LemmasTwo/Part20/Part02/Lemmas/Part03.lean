import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise
def groupPartOfCurveDatum {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {F : ClosedCurveField p} (W : CurveWithCusps F) (h : F.Au → Q) (A : Subgroup Q) : Prop :=
  W.IsHyperbolic₂ ∧ (∀ s ∈ W.J, (h s = 1 ↔ s ∈ K.ProPQuotientKernel₂ W) ∧ ∀ t ∈ W.J, h (s * t) = h s * h t) ∧ h '' W.J = A ∧
    ∀ U : OpenSubgroup Q, ∃ H, W.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ W.J ∧ h s ∈ U
def cl_w : Prop := CurvesOverTowers.ForallCurvesWithCusps fun p _ F W => ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (h : F.Au → Q) (A : Subgroup Q),
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → groupPartOfCurveDatum W h A →
  (∀ (O : OpenSubgroup Q) U, W.IsCoveringWithSameCusps U → (∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O) → groupPartOfCurveDatum U h (O.toSubgroup ⊓ A)) ∧
  (∀ H, W.IsCoveringGroup H → K.ProPQuotientKernel₂ W ≤ H → ∃ O : OpenSubgroup Q, ∀ s ∈ W.J, h s ∈ O → s ∈ H) ∧
  ∀ e, W.IsPadicClass p e ↔ (∀ s ∉ W.J, e s = 0) ∧ ∃ f : A →* Multiplicative ℤ_[p], Continuous f ∧ ∀ s ∈ W.J, ∀ y : A, y = h s → e s = (f y).toAdd
theorem cl_e1 {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
    (j : Q →ₜ* E) (inj : Function.Injective j) (α : E →* MulAut Q) (hα : ∀ e q, j (α e q) = e * j q * e⁻¹) (O : OpenSubgroup Q) :
    ∃ M ∈ 𝓝 (1 : E), ∀ e ∈ M, ∀ x, α e x ∈ O ↔ x ∈ O := by
  have hc : IsClosed (j '' ((O : Set Q)ᶜ)) := (O.isOpen.isClosed_compl.isCompact.image j.continuous_toFun).isClosed
  have h1 : (1 : E) ∈ (j '' ((O : Set Q)ᶜ))ᶜ := by
    rintro ⟨x, hx, e⟩
    exact hx ((inj (e.trans (map_one j).symm)) ▸ O.one_mem)
  obtain ⟨M, hMn, hMo, hM⟩ : ∃ M : Subgroup E, M.Normal ∧ IsOpen (M : Set E) ∧ (M : Set E) ⊆ (j '' ((O : Set Q)ᶜ))ᶜ :=
    (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hc.isOpen_compl h1).elim fun M hM => ⟨M.toSubgroup, M.isNormal', M.isOpen', hM⟩
  have hj : ∀ x, j x ∈ M → x ∈ O := fun x m => by_contra fun n => hM m ⟨x, n, rfl⟩
  refine ⟨M, hMo.mem_nhds M.one_mem, fun e he x => ?_⟩
  have hd : α e x * x⁻¹ ∈ O := hj _ (by
    rw [map_mul, hα, map_inv]
    have h2 := M.mul_mem he (hMn.conj_mem e⁻¹ (M.inv_mem he) (j x))
    simpa [mul_assoc] using h2)
  constructor
  · intro a
    have h3 := O.mul_mem (O.inv_mem hd) a
    simpa using h3
  · intro a
    have h3 := O.mul_mem hd a
    simpa using h3
theorem cl_e2 {Q E : Type} [Group Q] [Group E] (j : Q →* E) (inj : Function.Injective j) (α : E →* MulAut Q) (hα : ∀ e q, j (α e q) = e * j q * e⁻¹) (q : Q) (e : E) (x : Q) :
    α (j q * e * (j q)⁻¹) (q * x * q⁻¹) = q * α e x * q⁻¹ := by
  apply inj
  rw [hα]
  simp only [map_mul, map_inv, hα]
  group
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
