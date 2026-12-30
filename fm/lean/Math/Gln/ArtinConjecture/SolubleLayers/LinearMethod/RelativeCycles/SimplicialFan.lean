import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.SimplicialFanComponent
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.SimplicialFans.Main
import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.Main
import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.ProperActionOnRays
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c c' : ℝ} {A : Type} [AddCommGroup A]

open ArtinGaloisProofs.OrderedFanCone in
theorem exists_vertex (std : X.Std) (o) {ε : ℝ} (pos : 0 < ε) : ∃ (T : Set (Simplex₂ X)) (v : X.Z → X.Z), Tri X o T ∧ (∀ ρ ∈ T, ArtinGalois.LoewnerFineOrderedFan.Fine X ε ρ) ∧
    (∀ g z, v (X.vertexAction₂ g z) = X.vertexAction₂ g (v z)) ∧
    ∀ z : X.Z, z.1 ∈ X.cone → ∃ ρ ∈ T, z.1 ∈ closure (X.openSimplexCone ρ) ∧ X.tag ρ = z.2 ∧ ∀ᶠ y in 𝓝 z.1, v (y, z.2) ∈ Set.range ρ := by
  have ε0 := lt_min pos one_pos
  have ε1 := min_le_right ε 1
  have n0 : 0 < Fintype.card X.ι := let ⟨σ, h⟩ := phi_nonempty X; Fintype.card_pos_iff.2 ⟨⟨σ, h⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩⟩
  choose S v good iS iv using fun q => SimplicialFanComponent.exists_good ArtinSoluble.X.SimplicialFan.FanExP_holds n0 (Module.finrank_eq_card_basis (bo X o) |>.trans (Fintype.card_fin _))
    (cone_openConeOfTuple X) (act_raysProper X ArtinGalois.OpenConeFanExistence.stabRaysProper_holds std q) (cov_adm X q (δ := min ε 1 / 4) (by positivity) (by linarith)) fun g fin => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      refine Subtype.ext (X.neat g a ?_ ((Subgroup.subtype _).isOfFinOrder fin))
      rw [mul_assoc]; exact QuotientGroup.eq.1 ((mem_stab X _ _).1 g.2).symm
  obtain ⟨γ, hγ⟩ : ∃ γ : _ ⧸ X.U → GL (Fin N) K, ∀ g q, iK K N (γ (iK K N g • q)) • iK K N g • q = iK K N (γ q) • q :=
    @SimplicialFanComponent.exists_reps _ _ _ (MulAction.compHom _ (iK K N))
  have st (g q) : γ (iK K N g • q) * g * (γ q)⁻¹ ∈ stab X (iK K N (γ q) • q) := by
    rw [mem_stab, map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, hγ]
  have back (g x) : X.act g⁻¹ (X.act g x) = x := (coneActionLinearEquiv X g).symm_apply_apply x
  have bx {δ g x y} (h : X.act g y ∈ box X δ x) : y ∈ box X δ (X.act g⁻¹ x) := h.imp fun s ⟨s0, a, b⟩ => by
    have sub (x y) : X.act g⁻¹ (x - y) = X.act g⁻¹ x - X.act g⁻¹ y := (coneActionLinearMap X _).map_sub x y
    exact ⟨s0, by simpa only [sub, act_smul, back] using And.intro (act_cone X g⁻¹ _ a) (act_cone X g⁻¹ _ b)⟩
  have ap (g x) : (coneActionLinearEquiv X g).toContinuousLinearEquiv x = X.act g x := rfl
  replace good (q) := (good (iK K N (γ q) • q)).pull (Ω := X.cone) (𝒱 := cov X (min ε 1 / 4)) (coneActionLinearEquiv X (γ q)).toContinuousLinearEquiv
    (fun x => by rw [ap]; exact ⟨fun h => by simpa only [back] using act_cone X (γ q)⁻¹ _ h, act_cone X _ x⟩)
    (by rintro _ ⟨x, h, rfl⟩; exact ⟨_, ⟨_, act_cone X (γ q)⁻¹ x h, rfl⟩, fun y k => bx (by rwa [Set.mem_preimage, ap] at k)⟩)
  have tag (s : Fin (Fintype.card X.ι) → _) (q) : X.tag (ArtinGalois.FineOrderedFan.lift X s q) = q := dif_pos n0
  refine ⟨{σ | ∃ q s, X.act (γ q) ∘ s ∈ S (iK K N (γ q) • q) ∧ σ = ArtinGalois.FineOrderedFan.lift X s q},
    fun z => (X.act (γ z.2)⁻¹ (v (iK K N (γ z.2) • z.2) (X.act (γ z.2) z.1)), z.2), ⟨?_, ?_, ?_, ?_⟩, ?_, fun g z => ?_, fun z hz => ?_⟩
  · rintro g _ ⟨q, s, h, rfl⟩
    refine ⟨iK K N g • q, X.act g ∘ s, ?_, rfl⟩
    simpa only [hγ, Function.comp_def, stabilizerActionHom_apply, act_mul, back] using iS _ ⟨_, st g q⟩ _ h
  · rintro _ ⟨q, s, h, rfl⟩
    exact ⟨q, List.forall_mem_ofFn_iff.2 fun i => ⟨(good q).mem s h i, rfl⟩⟩
  · rintro _ ⟨q, s, h, rfl⟩
    have li := (good q).ind s h
    rw [orient_lift]
    exact sign_ne _ (((bo X o).is_basis_iff_det).1 ⟨li, li.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis (bo X o)).symm⟩).ne_zero
  · rintro _ ⟨q, s, h, rfl⟩ _ ⟨q', s', h', rfl⟩ e ne
    rw [tag, tag] at e
    subst e
    rw [(good q).disj s h s' h' ne]
  · rintro _ ⟨q, s, h, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, k⟩ := (good q).fine s h
    exact ⟨(good q).mem s h, fun _ _ => rfl, fun i j => near_mono X (min_le_left ..) ((good q).mem s h i) (near_of_box X ε0 ε1 rfl hx (k i) (k j))⟩
  · have := iv _ ⟨_, st g z.2⟩ (X.act (γ z.2) z.1)
    simp only [stabilizerActionHom_apply, act_mul, back] at this
    simp only [Setup.vertexAction₂, hγ, this, back]
  · obtain ⟨s, h, cl, ev⟩ := (good z.2).near _ hz
    exact ⟨_, ⟨z.2, s, h, rfl⟩, cl, tag .., ev.mono fun y ⟨i, e⟩ => ⟨i, Prod.ext e rfl⟩⟩

end ArtinSoluble.L.FE
