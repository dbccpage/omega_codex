import Gln.ArtinConjecture.GaloisFields.Topology.SimplicialFans.VertexMapEquivariance
set_option autoImplicit false
open NumberField Matrix Filter Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SimplicialFanClosedCones
open ArtinGalois.Z ArtinGalois.SmallRelativeCycleSubdivision ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {X : Setup K N} {o : Fin (Fintype.card X.ι) ≃ X.ι} {ε : ℝ} {T : Set (Fin (Fintype.card X.ι) → X.Z)}

theorem local_step (hT : InvariantTypedFan X o ε T) (hn : 0 < Fintype.card X.ι) (d0 : Fin (Fintype.card X.ι)) (z : X.Z)
    (hz : z.1 ∈ X.cone) : ∃ U ∈ 𝓝 z.1, ∃ σ ∈ T, InC X σ z ∧ ∀ y ∈ U, phi X T d0 (y, z.2) ∈ Set.range σ := by
  obtain ⟨V, hV, hF⟩ := hT.lf z hz
  obtain ⟨σ0, hσ0, h10, t0, ht0, he0⟩ := hT.cov z hz
  have hz0 : z.1 ≠ 0 := cone_ne_zero X hn hz
  have hmax : t0 (pick d0 t0) ≠ 0 := by
    intro h0
    apply hz0
    have h2 : ∀ j, t0 j = 0 := fun j => le_antisymm (by have := pick_max d0 t0 j; rwa [h0] at this) (ht0 j)
    rw [he0]
    simp [h2]
  let P : (Fin (Fintype.card X.ι) → X.Z) → X.H → Prop := fun σ y =>
    (InC X σ z → ∀ i j, t0 i < t0 j → Lw X o σ y i < Lw X o σ y j) ∧ (¬ InC X σ z → y ∉ ClosedSimplicialCone X σ)
  have hP : ∀ σ ∈ {σ | σ ∈ T ∧ ∃ y ∈ V, InC X σ (y, z.2)}, ∀ᶠ y in 𝓝 z.1, P σ y := by
    rintro σ ⟨hσ, y1, -, h1, -⟩
    by_cases hA : InC X σ z
    · obtain ⟨-, t1, ht1, he1⟩ := id hA
      have H := coeff_eq_and_vertex_eq_of_sum_eq hT hσ hσ0 (q := z.2) h1 h10 ht1 ht0 (he1.symm.trans he0)
      have hL : Lw X o σ z.1 = t0 := by
        rw [he1, Lw_sum_smul_eq_self X o σ (hT.nd σ hσ)]
        exact funext fun i => (H i).1
      have E : ∀ᶠ y in 𝓝 z.1, ∀ i j, t0 i < t0 j → Lw X o σ y i < Lw X o σ y j := by
        refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
        by_cases hij : t0 i < t0 j
        · have c1 := ((continuous_apply i).comp (continuous_Lw X o σ)).tendsto z.1
          have c2 := ((continuous_apply j).comp (continuous_Lw X o σ)).tendsto z.1
          refine (Filter.Tendsto.eventually_lt c1 c2 ?_).mono fun y hy _ => hy
          simp only [Function.comp_apply, hL]
          exact hij
        · exact Filter.Eventually.of_forall fun y h => (hij h).elim
      exact E.mono fun y hy => ⟨fun _ => hy, fun h => (h hA).elim⟩
    · have hnot : z.1 ∉ ClosedSimplicialCone X σ := fun ⟨t, ht, he⟩ => hA ⟨h1, t, ht, he⟩
      exact Filter.mem_of_superset ((Cc_closed X o σ (hT.nd σ hσ)).isOpen_compl.mem_nhds hnot)
        fun y hy => ⟨fun h => (hA h).elim, fun _ => hy⟩
  refine ⟨{y | y ∈ V ∧ y ∈ X.cone ∧ ∀ σ ∈ {σ | σ ∈ T ∧ ∃ y ∈ V, InC X σ (y, z.2)}, P σ y}, ?_, σ0, hσ0,
    ⟨h10, t0, ht0, he0⟩, ?_⟩
  · filter_upwards [hV, (ArtinGaloisProofs.StabilizerFiniteness.cone_open (X := X)).mem_nhds hz, (hF.eventually_all).2 hP] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro y ⟨hyV, hyc, hyP⟩
    obtain ⟨σ1, hσ1, h11, t1, ht1, he1⟩ := hT.cov (y, z.2) hyc
    have hy0 : y ≠ 0 := cone_ne_zero X hn hyc
    rw [phi_eq hT d0 hy0 hσ1 h11 ht1 he1]
    have hP1 := hyP σ1 ⟨hσ1, y, hyV, h11, t1, ht1, he1⟩
    have hA : InC X σ1 z := by
      by_contra hA
      exact hP1.2 hA ⟨t1, ht1, he1⟩
    have hlt := hP1.1 hA
    obtain ⟨-, t2, ht2, he2⟩ := hA
    have H := coeff_eq_and_vertex_eq_of_sum_eq hT hσ1 hσ0 (q := z.2) h11 h10 ht2 ht0 (he2.symm.trans he0)
    have hlt' : ∀ i j, t0 i < t0 j → t1 i < t1 j := by
      have e : Lw X o σ1 y = t1 := by
        rw [show y = (y, z.2).1 from rfl, he1, Lw_sum_smul_eq_self X o σ1 (hT.nd σ1 hσ1)]
      rw [e] at hlt
      exact hlt
    have hi : t0 (pick d0 t1) ≠ 0 := by
      intro h0
      have h3 : ¬ t0 (pick d0 t1) < t0 (pick d0 t0) := fun h =>
        absurd (pick_max d0 t1 (pick d0 t0)) (not_le.2 (hlt' _ _ h))
      apply hmax
      exact le_antisymm ((not_lt.1 h3).trans h0.le) (ht0 _)
    exact ⟨pick d0 t1, ((H _).2 (by rw [(H _).1]; exact hi)).symm⟩

end ArtinGaloisProofs.SimplicialFanClosedCones
