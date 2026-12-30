import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable {p : ℕ} [Fact p.Prime]
theorem isometry_zC : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ norm_zC₂
theorem proP_su_group (Y : ClosedProPSurfaceGroup p) : ProP p Y.Q := fun N h _ => Y.pro ⟨N, h⟩
theorem surfSys_of_sf {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {a b : Fin h → O} (H : IsProPSurfaceGroup p a b) : SurfSys p O h a b :=
  ⟨H.1, H.2.1, fun P _ _ hP α β hr => by
    obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := H.2.2 P hP α β hr
    exact ⟨t, ⟨t1, congrFun t2, congrFun t3⟩, fun u ⟨u1, u2, u3⟩ => ht u ⟨u1, funext u2, funext u3⟩⟩⟩
theorem zc_one_zC_comp_of_isHom {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℤ_[p]} (H : IsHom p O l) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (zC p ∘ l) :=
  ⟨continuousOn_const, isometry_zC.continuous.comp_continuousOn H.1, rfl, fun a ha b hb => ⟨by simp, by simp [H.2 a ha b hb]⟩⟩
theorem sy_sum_mul_sum_mul {R ι : Type} [CommRing R] [Fintype ι] {h : ℕ} (a b : ι → R) (u v : ι → Ix h → R) :
    sy (fun i => ∑ j, u j i * a j) (fun i => ∑ j, v j i * b j) = ∑ j, ∑ k, a j * b k * sy (u j) (v k) := by
  simp only [sy, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
theorem shapiro_of_systemsCocyclesSecondHomology : SystemsCocyclesSecondHomology → SystemActionOnSecondHomology := by
  intro hy p _ Y O h x hx
  refine ⟨fun q l l' hl hl' => ?_, fun κ u hc hO H l m hl hm => ?_⟩
  · have k : ∀ l : Y.Q → ℤ_[p], IsHom p ⊤ l → (fun z => l (MulAut.conj q z)) = l := fun l hl => funext fun z => by
      have h1 := hl.2 (q * z * q⁻¹) trivial q trivial
      rw [inv_mul_cancel_right, hl.2 q trivial z trivial] at h1
      rw [MulAut.conj_apply]; linear_combination -h1
    rw [k l hl, k l' hl', one_mul]
  obtain ⟨-, -, -, y4⟩ := (hy p Y O).2 h x hx
  obtain ⟨ho, z, hz, sf⟩ := hx
  obtain rfl : x = fun i => (z i : Y.Q) := funext hz
  have S := surfSys_of_sf sf
  obtain ⟨g1, a, b, S1, w⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.wt_sys p (proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf) O ho
  obtain ⟨y, hy⟩ := OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p Y.Q O g1 h a b _ _ S1 S.2.1
  have hk : ∀ l, IsHom p O l → IsHom p O fun v => l (κ v) := fun l hl =>
    ⟨hl.1.comp hc.continuousOn fun v hv => (hO v).2 hv, fun a ha b hb => by simp only [map_mul]; exact hl.2 _ ((hO a).2 ha) _ ((hO b).2 hb)⟩
  have e : ∀ l l', IsHom p O l → IsHom p O l' → sy (fun i => zC p (l (κ (z i)))) (fun i => zC p (l' (κ (z i)))) = zC p u * sy (fun i => zC p (l (z i))) (fun i => zC p (l' (z i))) := by
    intro l l' hl hl'
    have := hy _ _ (hk l hl) (hk l' hl')
    rw [w κ u hc (fun v => (hO v).2 v.2) H l l' hl hl', mul_left_comm, ← hy l l' hl hl'] at this
    simpa [SecondMomentModules.om, sy] using congrArg (zC p) this
  obtain ⟨π, hπ, he⟩ := ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p S
  have d : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ v ∈ O, l v = ∑ j, zC p (π j v) * l (z j) := by
    intro l hl v hv
    obtain ⟨n, hn⟩ := y4 v hv
    rw [hn l hl]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hn _ (zc_one_zC_comp_of_isHom (hπ j))
    have h2 : ∀ k, π j (z k) = if k = j then 1 else 0 := fun k => by rw [← he j k]; cases k <;> rfl
    simp only [Function.comp, h2] at this
    rw [this]; simp [apply_ite]
  have d1 : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (l ∘ κ ∘ fun i => (z i : Y.Q)) = fun i => ∑ j, zC p (π j (κ (z i))) * l (z j) := fun l hl => funext fun i => d l hl _ ((hO _).2 (z i).2)
  have d2 : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (l ∘ fun i => (z i : Y.Q)) = fun i => ∑ j, zC p (π j (z i)) * l (z j) := fun l hl => funext fun i => d l hl _ (z i).2
  rw [d1 l hl, d1 m hm, d2 l hl, d2 m hm, sy_sum_mul_sum_mul, sy_sum_mul_sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [e _ _ (hπ j) (hπ k)]; ring
end ProPGrothendieck.SurfaceActionWeightCriterion
