import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.DecompositionGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.CompactGroupSurjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
set_option linter.style.haveILetI false

theorem valuationSubring_mem_iff_conj_action_mem {G KK : Type} [Group G] [Field KK] {af : G →* RingAut KK} {A B : ValuationSubring KK}
    {f z : G} (hf : ∀ u, u ∈ A ↔ af f u ∈ B) (hz : ∀ u, u ∈ A ↔ af z u ∈ A) (w : KK) :
    w ∈ B ↔ af (f * z * f⁻¹) w ∈ B := by
  have e1 : af (f * z * f⁻¹) w = af f (af z (af f⁻¹ w)) := by rw [ringAutAction_mul_apply₂, ringAutAction_mul_apply₂]
  have e2 : af f (af f⁻¹ w) = w := by rw [← ringAutAction_mul_apply₂, mul_inv_cancel, ringAutAction_one_apply]
  rw [e1, ← hf, ← hz, hf, e2]

theorem faithful_tower_eq_curve_group_quotient : Cur_Cut := by
  intro k _ _ _ G _ _ _ _ _ _ g n x KK _ _ af hGT malnormal_quotientKernel
  classical
  obtain ⟨hL, hfa, ⟨M, _, _, _, _, _, j, hFx, hgen⟩, O, hPlc⟩ := hGT
  letI : Algebra M KK := (j : M →+* KK).toAlgebra
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have hO : ∀ z : KK, IsOpen {f : G | af f z = z} := hL.2
  have hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK) := fun z h => (hFx z).1 h
  have hM : ∀ (f : G) (m : M), af f (algebraMap M KK m) = algebraMap M KK m :=
    fun f m => (hFx (j m)).2 ⟨m, rfl⟩ f
  obtain ⟨ι, ρ, hρc, hρs, hb, hc, hd, he⟩ := absoluteGalois_surjective_onto_compact_group hO hF hM (MonoidHom.id G) continuous_id
    (fun f => ⟨f, rfl⟩) (fun f h1 => Subgroup.mem_bot.1 ((hfa f).1 h1))
  have hR : isEquivariantClosureEmbedding af ι ρ := ⟨hb, hc, hd, he⟩
  have hOrb := compact_group_place_orbits k M G KK af j hL hFx
  choose b hbc using fun c => hOrb.2.1 (O c)
  have hS : ∀ V : Place k M, V ∈ Finset.univ.image b ↔ ∃ c : Fin n, b c = V := fun V => by simp
  have h10 : ∀ (V : Place k M) (O' : ValuationSubring (AlgebraicClosure M)) (δ : GaM M),
      V ∉ Finset.univ.image b → CurveSurfaceGroup.Ine V O' δ → ρ δ = 1 := by
    intro V O' δ hV hI
    obtain ⟨hIc, hIs⟩ := hI
    have hcomp : (O'.comap (ι : KK →+* AlgebraicClosure M)).comap (j : M →+* KK) = V.1 :=
      ValuationSubring.ext _ _ fun m => by
        show ι (j m) ∈ O' ↔ m ∈ V.1
        rw [show ι (j m) = algebraMap M (AlgebraicClosure M) m from ι.commutes m, ← hIc]
        rfl
    let Ok : Place k KK := ⟨O'.comap (ι : KK →+* AlgebraicClosure M), fun c => by
      have h1 := V.2.1 c
      rw [← hcomp, ValuationSubring.mem_comap] at h1
      rw [← j.commutes c]
      exact h1, fun ht => V.2.2 (by
        rw [← hcomp, ht]
        exact ValuationSubring.ext _ _ fun x => ⟨fun _ => ValuationSubring.mem_top _,
          fun _ => ValuationSubring.mem_top _⟩)⟩
    have hmv : MapsPlaceTo af (ρ δ) Ok Ok := stab_mv hR hIs
    rcases hPlc.2 Ok with ⟨c, f, hf⟩ | hfree
    · refine absurd ((hS V).2 ⟨c, Subtype.ext ?_⟩) hV
      rw [← hbc c, (hOrb.2.2 (O c) Ok).2 ⟨f, hf⟩]
      exact hcomp
    · exact Subgroup.mem_bot.1 (hfree _ hmv)
  have hbinj : Function.Injective b := by
    intro c c' hcc
    have h1 : (O c).1.comap (j : M →+* KK) = (O c').1.comap (j : M →+* KK) := by rw [hbc, hbc, hcc]
    obtain ⟨f, hf⟩ := (hOrb.2.2 (O c) (O c')).1 h1
    refine (malnormal_quotientKernel.2 c c' f fun z hz => (hPlc.1 c' _).1 ?_).1
    exact valuationSubring_mem_iff_conj_action_mem hf ((hPlc.1 c z).2 (Subgroup.mem_sup_left hz))
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, O, b,
    Finset.univ.image b, ρ, equivFixedFieldOfKer hR, hFx, hPlc, hbc, hgen, hbinj, hS, hρc, hρs,
    fun γ hγ => map_eq_one_of_inertia_trivial_outside _ hρc h10 γ hγ, h10, fun m => Subtype.ext (ι.commutes m),
    fun γ z => equivariantClosureEmbedding_apply_action hR γ z, fun c => ?_⟩
  obtain ⟨O', h1, h2⟩ := exists_valuationSubring_decomposition_image_iff hR (O c).1 (Cyc (x c)) fun f => (hPlc.1 c f).trans (by rw [sup_bot_eq])
  have hcm : O'.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 := ValuationSubring.ext _ _ fun m => by
    show algebraMap M (AlgebraicClosure M) m ∈ O' ↔ m ∈ (b c).1
    rw [← hbc c, ← ι.commutes m, ← h1]
    exact Iff.rfl
  refine ⟨O', hcm, fun f => ⟨fun ⟨γ, hI, hγ⟩ => (h2 f).1 ⟨γ, hI.2, hγ⟩, fun hf => ?_⟩⟩
  obtain ⟨γ, h3, h4⟩ := (h2 f).2 hf
  exact ⟨γ, ⟨hcm, h3⟩, h4⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
