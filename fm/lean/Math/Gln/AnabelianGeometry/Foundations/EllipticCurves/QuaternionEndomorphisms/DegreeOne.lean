import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.FunctionFieldGenerators
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_D
open PadicSections.B PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem pu_df_eq_vp_sub_vp (hE2 : E2) (hL : IsFunField K L) {b : K} (hb : IsLegendreParameter b) (u : PtL b L) (Q Q' : HPlace K L) :
    pu b u (df Q Q') = vp b u Q - vp b u Q' := by
  have hP := (hE2 K L b hL hb u).1
  unfold df
  rw [QuotientAddGroup.mk_sub, map_sub, hP Q, hP Q']

omit [IsAlgClosed K] in
theorem df_mem (Q Q' : HPlace K L) : df Q Q' ∈ P0 K L :=
  AddSubgroup.subset_closure ⟨Q, Q', rfl⟩

theorem places_inf {b : K} (hb : IsLegendreParameter b) (U0 : PtL b L) (hv : Function.Bijective (vp b U0)) :
    (Set.univ : Set (HPlace K L)).Infinite := by
  have hi := PadicSections.G.LtL_T2_C.pt_infinite hb
  have : Infinite (HPlace K L) := Infinite.of_surjective _ hv.2
  exact Set.infinite_univ

theorem wd_exists (hE1 : E1) (hE2 : E2) (hL : IsFunField K L) {b : K} (hb : IsLegendreParameter b) (U0 : PtL b L)
    (hv : Function.Bijective (vp b U0)) (δ : AddMonoid.End (Pt b)) (u' : PtL b L)
    (hu' : ∀ x ∈ P0 K L, pu b u' x = δ (pu b U0 x)) :
    ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q) := by
  obtain ⟨Q0, hQ0⟩ := hv.2 0
  refine ⟨u' - ct b (vp b u' Q0), fun Q => ?_⟩
  rw [LtL_E2_A.pointValue_sub b hL hE1 hb, LtL_E2_A.pointValue_constPoint, ← pu_df_eq_vp_sub_vp hE2 hL hb, hu' _ (df_mem Q Q0),
    pu_df_eq_vp_sub_vp hE2 hL hb, hQ0, sub_zero]

theorem wd_unique (hE1 : E1) (hIz : H.PointMapFibreStatement) (hL : IsFunField K L) {b : K} (hb : IsLegendreParameter b) (U0 : PtL b L)
    (hv : Function.Bijective (vp b U0)) (w w' : PtL b L) (h : ∀ Q, vp b w Q = vp b w' Q) : w = w' := by
  have h0 : w - w' = 0 := by
    apply (hIz K L b hL hb (w - w')).1
    have : {Q | vp b (w - w') Q = 0} = Set.univ := by
      ext Q; simp [LtL_E2_A.pointValue_sub b hL hE1 hb, h Q]
    rw [this]; exact places_inf hb U0 hv
  exact sub_eq_zero.mp h0

section W
variable (b : K) (U0 : PtL b L)

def PointOfEndomorphism (δ : AddMonoid.End (Pt b)) : PtL b L :=
  if h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q) then h.choose else 0

variable {b U0}

omit [IsAlgClosed K] in
theorem Wf_spec {δ : AddMonoid.End (Pt b)} (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q)) :
    ∀ Q, vp b (PointOfEndomorphism b U0 δ) Q = δ (vp b U0 Q) := by
  unfold PointOfEndomorphism; rw [dif_pos h]; exact h.choose_spec

variable (hE1 : E1) (hIz : H.PointMapFibreStatement) (hL : IsFunField K L) (hb : IsLegendreParameter b) (hv : Function.Bijective (vp b U0))
include hE1 hIz hL hb hv

theorem Wf_eq {δ : AddMonoid.End (Pt b)} {w : PtL b L} (hw : ∀ Q, vp b w Q = δ (vp b U0 Q)) :
    PointOfEndomorphism b U0 δ = w :=
  wd_unique hE1 hIz hL hb U0 hv _ _ (fun Q => by rw [Wf_spec ⟨w, hw⟩, hw])

theorem Wf_add {δ δ' : AddMonoid.End (Pt b)} (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q))
    (h' : ∃ w : PtL b L, ∀ Q, vp b w Q = δ' (vp b U0 Q)) :
    PointOfEndomorphism b U0 (δ + δ') = PointOfEndomorphism b U0 δ + PointOfEndomorphism b U0 δ' :=
  Wf_eq hE1 hIz hL hb hv (fun Q => by
    rw [LtL_E2_A.pointValue_add b hL hE1 hb, Wf_spec h, Wf_spec h']; rfl)

theorem Wf_sub {δ δ' : AddMonoid.End (Pt b)} (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q))
    (h' : ∃ w : PtL b L, ∀ Q, vp b w Q = δ' (vp b U0 Q)) :
    PointOfEndomorphism b U0 (δ - δ') = PointOfEndomorphism b U0 δ - PointOfEndomorphism b U0 δ' :=
  Wf_eq hE1 hIz hL hb hv (fun Q => by
    rw [LtL_E2_A.pointValue_sub b hL hE1 hb, Wf_spec h, Wf_spec h']; rfl)

theorem Wf_one : PointOfEndomorphism b U0 1 = U0 := Wf_eq hE1 hIz hL hb hv (fun _ => rfl)

theorem Wf_zero : PointOfEndomorphism b U0 0 = 0 := Wf_eq hE1 hIz hL hb hv (fun _ => by rw [LtL_E2_A.pointValue_zero₂]; rfl)

omit [IsAlgClosed K] hE1 hIz hL hb in
theorem nc_wf_of_ne_zero {δ : AddMonoid.End (Pt b)} (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q))
    (hδ : δ ≠ 0) : IsNonconstantPoint b (PointOfEndomorphism b U0 δ) := by
  intro hc
  obtain ⟨P, hP⟩ := hc
  have hc' : ∀ z, δ z = P := by
    intro z
    obtain ⟨Q, rfl⟩ := hv.2 z
    rw [← Wf_spec h Q, ← hP, LtL_E2_A.pointValue_constPoint]
  apply hδ
  have h0 : P = 0 := by rw [← hc' 0, map_zero]
  ext z; rw [hc' z, h0]; rfl

end W

section Dd
variable {b : K} {U0 : PtL b L}
variable (hE1 : E1) (hIz : H.PointMapFibreStatement) (hL : IsFunField K L) (hb : IsLegendreParameter b) (hv : Function.Bijective (vp b U0))
include hE1 hIz hL hb hv

omit hE1 hIz in
theorem degree_pointOfEndomorphism_pos (hPG : H.DegreeParallelogramLaw) {δ : AddMonoid.End (Pt b)} (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q))
    (hδ : δ ≠ 0) : 0 < H.dg b (PointOfEndomorphism b U0 δ) :=
  (hPG K L b hL hb (PointOfEndomorphism b U0 δ) 0).2.1 (nc_wf_of_ne_zero hv h hδ)

theorem dg_wf_parallelogram (hPG : H.DegreeParallelogramLaw) {δ δ' : AddMonoid.End (Pt b)} (h : ∃ w : PtL b L, ∀ Q, vp b w Q = δ (vp b U0 Q))
    (h' : ∃ w : PtL b L, ∀ Q, vp b w Q = δ' (vp b U0 Q)) :
    H.dg b (PointOfEndomorphism b U0 (δ + δ')) + H.dg b (PointOfEndomorphism b U0 (δ - δ')) = 2 * H.dg b (PointOfEndomorphism b U0 δ) + 2 * H.dg b (PointOfEndomorphism b U0 δ') := by
  rw [Wf_add hE1 hIz hL hb hv h h', Wf_sub hE1 hIz hL hb hv h h']
  exact (hPG K L b hL hb _ _).1

theorem degree_pointOfEndomorphism_one (hE3 : E3) (hNc : IsNonconstantPoint b U0) (hPb : ∀ Q, IsPointPullback b U0 (vp b U0 Q) (Finsupp.single Q 1)) :
    H.dg b (PointOfEndomorphism b U0 1) = 1 := by
  rw [Wf_one hE1 hIz hL hb hv]
  obtain ⟨Q0, hQ0⟩ := hv.2 0
  have hP0 : IsPointPullback b U0 0 (Finsupp.single Q0 1) := hQ0 ▸ hPb Q0
  have hu := (hE3 K L b hL hb U0 hNc).1 0
  have he : epsilon (IsPointPullback b U0 0) = Finsupp.single Q0 1 :=
    hu.unique (epsilon_spec ⟨_, hP0⟩) hP0
  unfold H.dg; rw [if_pos hNc, he]
  have h1 : Q0.deg = 1 := (PadicSections.V.CBaseT_base K L hL).2.2.2.2.2.1 Q0
  unfold HDiv.deg; rw [Finsupp.sum_single_index (by simp), h1]; simp

end Dd

end PadicSections.G.LtL_T2_D
