import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mv_sub {H0 : Subgroup (padicInertiaSubgroup p)} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) {P : H0 → Prop}
    (h : ∀ᶠ σ : H0 in 𝓝 (1 : H0), P σ) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → P σ := by
  obtain ⟨U, hU, hUo, hU1⟩ := mem_nhds_iff.1 h
  have hO : IsOpen (Subtype.val '' U : Set (padicInertiaSubgroup p)) := hH0.isOpenMap_subtype_val U hUo
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO ⟨1, hU1, rfl⟩
  refine ⟨N.toSubgroup, N.isOpen', fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨τ, -, rfl⟩ := hN hσ
    exact τ.2
  · obtain ⟨τ, hτ, he⟩ := hN hσ
    have : τ = σ := Subtype.ext he
    subst this
    exact hU hτ

theorem mv_up {H0 H1 : Subgroup (padicInertiaSubgroup p)} (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (h : H1 ≤ H0)
    {P : H0 → Prop} (hP : ∀ᶠ σ : H1 in 𝓝 (1 : H1), P ⟨σ, h σ.2⟩) : ∀ᶠ σ : H0 in 𝓝 (1 : H0), P σ := by
  obtain ⟨U, hU, hUo, hU1⟩ := mem_nhds_iff.1 hP
  have hO : IsOpen (Subtype.val '' U : Set (padicInertiaSubgroup p)) := hH1.isOpenMap_subtype_val U hUo
  refine mem_nhds_iff.2 ⟨Subtype.val ⁻¹' (Subtype.val '' U), fun σ hσ => ?_,
    hO.preimage continuous_subtype_val, ⟨1, hU1, rfl⟩⟩
  obtain ⟨τ, hτ, he⟩ := hσ
  have h2 : (⟨τ, h τ.2⟩ : H0) = σ := Subtype.ext he
  have h3 := hU hτ
  rw [← h2]
  exact h3

theorem mv_ev {H1 H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∀ᶠ σ : H1 in 𝓝 (1 : H1), (σ : padicInertiaSubgroup p) ∈ H :=
  (hH.preimage continuous_subtype_val).mem_nhds H.one_mem

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mv_cyc_conj (a x z : F) : x ∈ Cyc (a⁻¹ * z * a) ↔ a * x * a⁻¹ ∈ Cyc z := by
  constructor
  · intro h
    have h2 := grp_map_mem (MulAut.conj a).toMonoidHom
      (by exact (continuous_const.mul continuous_id).mul continuous_const) h
    have e : (MulAut.conj a).toMonoidHom (a⁻¹ * z * a) = z := by
      show a * (a⁻¹ * z * a) * a⁻¹ = z
      group
    rw [e] at h2
    exact h2
  · intro h
    have h2 := grp_map_mem (MulAut.conj a⁻¹).toMonoidHom
      (by exact (continuous_const.mul continuous_id).mul continuous_const) h
    have e : (MulAut.conj a⁻¹).toMonoidHom (a * x * a⁻¹) = x := by
      show a⁻¹ * (a * x * a⁻¹) * a⁻¹⁻¹ = x
      group
    have e2 : (MulAut.conj a⁻¹).toMonoidHom z = a⁻¹ * z * a := by
      show a⁻¹ * z * a⁻¹⁻¹ = a⁻¹ * z * a
      group
    rw [e, e2] at h2
    exact h2

def conjComapSubgroup₂ (V : Subgroup F) (g : F) : Subgroup F := V.comap (MulAut.conj g).toMonoidHom

theorem mem_conjComapSubgroup (V : Subgroup F) (g x : F) : x ∈ conjComapSubgroup₂ V g ↔ g * x * g⁻¹ ∈ V := Iff.rfl

theorem isOpen_conjComapSubgroup (V : Subgroup F) (hV : IsOpen (V : Set F)) (g : F) :
    IsOpen (conjComapSubgroup₂ V g : Set F) :=
  hV.preimage (f := fun x => g * x * g⁻¹) ((continuous_const.mul continuous_id).mul continuous_const)
end
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
