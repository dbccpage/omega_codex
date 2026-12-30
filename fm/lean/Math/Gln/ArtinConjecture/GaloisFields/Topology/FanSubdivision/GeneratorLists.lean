import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Subordination

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lo (E : Type) : LinearOrder E := WellOrderingRel.isWellOrder.linearOrder

def rel (E : Type) : E → E → Prop := (lo E).le

instance (E : Type) : IsTrans E (rel E) := ⟨fun a b c => (lo E).le_trans a b c⟩
instance (E : Type) : Std.Antisymm (rel E) := ⟨fun a b => (lo E).le_antisymm a b⟩
instance (E : Type) : Std.Total (rel E) := ⟨fun a b => (lo E).le_total a b⟩

section

def sortedGenerators (ρ : Finset E) : List E := ρ.sort (rel E)

theorem nodup_srt (ρ : Finset E) : (sortedGenerators ρ).Nodup := Finset.sort_nodup _ _

theorem toFinset_srt [DecidableEq E] (ρ : Finset E) : (sortedGenerators ρ).toFinset = ρ := Finset.sort_toFinset _ _

theorem map_toFinset [DecidableEq E] (l : List E) (e : E → E) : (l.map e).toFinset = l.toFinset.image e := by
  ext v
  simp

theorem eq_sort_toFinset_of_pairwise {g : List E} (hp : g.Pairwise (rel E)) (hn : g.Nodup) : g = sortedGenerators g.toFinset :=
  List.Perm.eq_of_pairwise' hp (Finset.pairwise_sort _ _)
    (List.perm_of_nodup_nodup_toFinset_eq hn (nodup_srt _) (toFinset_srt _).symm)

def GeneratorLists (𝒦 : Set (Finset E)) : Set (List E) := sortedGenerators '' 𝒦

variable {Ω : Set E} {𝒦 : Set (Finset E)}

theorem sFan_Lst_of_setFan (hK : SetFan Ω 𝒦) : IsSimplicialFan Ω (GeneratorLists 𝒦) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨fun e => ?_, Fintype.linearIndependent_iff.2 fun c hc i => ?_, fun v hv => ?_⟩
    · have := congrArg List.toFinset e
      rw [toFinset_srt] at this
      exact (hK.ne ρ hρ).ne_empty (by simpa using this)
    · have hnd := nodup_srt ρ
      have hext := (List.nodup_iff_injective_get.1 hnd).extend_apply c 0
      have h0 := hK.li ρ hρ (Function.extend (sortedGenerators ρ).get c 0) ?_ ((sortedGenerators ρ).get i)
        (by rw [← Finset.mem_sort (rel E)]; exact List.get_mem _ i)
      · rwa [hext] at h0
      · calc ∑ v ∈ ρ, Function.extend (sortedGenerators ρ).get c 0 v • v
              = ∑ v ∈ (sortedGenerators ρ).toFinset, Function.extend (sortedGenerators ρ).get c 0 v • v := by rw [toFinset_srt]
            _ = 0 := ?_
        rw [sum_toFinset _ hnd, ← hc]
        exact Finset.sum_congr rfl fun j _ => by rw [(List.nodup_iff_injective_get.1 hnd).extend_apply]
    · exact hK.sub ρ hρ v ((Finset.mem_sort (rel E)).1 hv)
  · rintro _ ⟨ρ, hρ, rfl⟩ h2 k hk
    have hnd := nodup_srt ρ
    set a := (sortedGenerators ρ).get ⟨k, hk⟩
    have e1 : (sortedGenerators ρ).eraseIdx k = (sortedGenerators ρ).erase a := (hnd.erase_get ⟨k, hk⟩).symm
    have e2 : ((sortedGenerators ρ).erase a).toFinset = ρ.erase a := by
      ext v
      rw [List.mem_toFinset, hnd.mem_erase_iff, Finset.mem_erase, ← List.mem_toFinset, toFinset_srt]
    have hsub : ((sortedGenerators ρ).eraseIdx k).Sublist (sortedGenerators ρ) := List.eraseIdx_sublist _ _
    refine ⟨ρ.erase a, hK.down ρ hρ _ (Finset.erase_subset _ _) ?_, ?_⟩
    · rw [← e2, List.toFinset_nonempty_iff, ← e1]
      intro e
      have := congrArg List.length e
      rw [List.length_eraseIdx_of_lt hk, List.length_nil] at this
      omega
    · rw [← e2, ← e1]
      exact (eq_sort_toFinset_of_pairwise ((Finset.pairwise_sort _ _).sublist hsub) (hnd.sublist hsub)).symm
  · intro x hx
    obtain ⟨ρ, ⟨hρ, hxρ⟩, hu⟩ := hK.cover x hx
    refine ⟨sortedGenerators ρ, ⟨⟨ρ, hρ, rfl⟩, ?_⟩, ?_⟩
    · rw [openConeOf_iff _ (nodup_srt ρ), toFinset_srt]
      exact hxρ
    · rintro _ ⟨⟨ρ', hρ', rfl⟩, hx'⟩
      rw [openConeOf_iff _ (nodup_srt ρ'), toFinset_srt] at hx'
      rw [hu ρ' ⟨hρ', hx'⟩]
  · intro x hx
    obtain ⟨N, hN, hfin⟩ := hK.locfin x hx
    refine ⟨N, hN, (hfin.image sortedGenerators).subset ?_⟩
    rintro _ ⟨⟨ρ, hρ, rfl⟩, y, hy, hyN⟩
    refine ⟨ρ, ⟨hρ, y, hyN, ?_⟩, rfl⟩
    rw [coneOf_iff _ (nodup_srt ρ), toFinset_srt] at hy
    exact hy

theorem inv_Lst_of_invariant {G : Type} [Group G] (act : G →* (E ≃L[ℝ] E))
    (hI : ∀ γ, ∀ A ∈ 𝒦, A.image (act γ) ∈ 𝒦)
    (hR : ∀ γ, ∀ A ∈ 𝒦, A.image (act γ) = A → ∀ v ∈ A, act γ v = v) : Inv act (GeneratorLists 𝒦) := by
  refine ⟨?_, ?_⟩
  · rintro γ _ ⟨ρ, hρ, rfl⟩
    refine ⟨sortedGenerators (ρ.image (act γ)), ⟨_, hI γ ρ hρ, rfl⟩, ?_⟩
    refine List.perm_of_nodup_nodup_toFinset_eq (nodup_srt _) ((nodup_srt ρ).map (act γ).injective) ?_
    rw [toFinset_srt, map_toFinset, toFinset_srt]
  · rintro γ _ ⟨ρ, hρ, rfl⟩ hp v hv
    have e := List.toFinset_eq_of_perm _ _ hp
    rw [map_toFinset, toFinset_srt] at e
    exact hR γ ρ hρ e v ((Finset.mem_sort (rel E)).1 hv)

theorem cl_of_mem_coneOf_srt {ρ : Finset E} {x : E} (hx : x ∈ coneOf (sortedGenerators ρ)) : MemClosedCone ρ x := by
  rw [coneOf_iff _ (nodup_srt ρ), toFinset_srt] at hx
  exact hx

end

theorem main_fin [FiniteDimensional ℝ E] {Ω : Set E} {𝒜 : Set (Finset E)} {G : Type} [Group G]
    (act : G →* (E ≃L[ℝ] E)) (F : Set (List E)) (𝒱 : Set (Set E)) (hΩ : OpenCone Ω)
    (hA : SetFan Ω 𝒜) (hI : ∀ γ, ∀ A ∈ 𝒜, A.image (act γ) ∈ 𝒜)
    (hR : ∀ γ, ∀ A ∈ 𝒜, A.image (act γ) = A → ∀ v ∈ A, act γ v = v)
    (hF : ∀ H ∈ 𝒜, ∃ h ∈ F, ∀ x, MemClosedCone H x → x ∈ coneOf h) (hV : AdmCover act Ω 𝒱) :
    ∃ F' : Set (List E), IsSimplicialFan Ω F' ∧ Inv act F' ∧ FanSubordinate F' 𝒱 ∧
      ∀ g ∈ F', ∃ h ∈ F, coneOf g ⊆ coneOf h := by
  have hn := nv_act_eq act 𝒱 hI
  have hL := lim_setFan hΩ hA (nv act 𝒱 𝒜)
  refine ⟨GeneratorLists (Lim 𝒜 (nv act 𝒱 𝒜)), sFan_Lst_of_setFan hL,
    inv_Lst_of_invariant act (fun γ ρ hρ => lim_image act (nv act 𝒱 𝒜) hΩ hA hI hn γ hρ)
      (fun γ ρ hρ he => lim_regular act (nv act 𝒱 𝒜) hΩ hA hI hR γ hρ he), ?_, ?_⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨V, hV0, hVy⟩ := lim_subord act hΩ hA hI hV hρ
    exact ⟨V, hV0, fun x hx => hVy x (cl_of_mem_coneOf_srt hx.1) hx.2⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨m, hull, -⟩ := (stage hΩ hA (nv act 𝒱 𝒜) (MaxOverSimplex (nv act 𝒱 𝒜) (cr 𝒜 ρ))).2 ρ hρ
    obtain ⟨h, hh, hc⟩ := hF _ m
    exact ⟨h, hh, fun x hx => hc x (cl_trans (fun v hv => hull_cl (hull v hv)) (cl_of_mem_coneOf_srt hx))⟩

theorem main [FiniteDimensional ℝ E] {Ω : Set E} {G : Type} [Group G] (act : G →* (E ≃L[ℝ] E))
    (F : Set (List E)) (𝒱 : Set (Set E)) (hΩ : OpenCone Ω) (hF : IsSimplicialFan Ω F) (iF : Inv act F)
    (hV : AdmCover act Ω 𝒱) :
    ∃ F' : Set (List E), IsSimplicialFan Ω F' ∧ Inv act F' ∧ FanSubordinate F' 𝒱 ∧
      ∀ g ∈ F', ∃ h ∈ F, coneOf g ⊆ coneOf h := by
  refine main_fin act F 𝒱 hΩ (setFan_of hF) (inv_image iF) (inv_regular hF iF) ?_ hV
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, hh, fun x hx => (coneOf_iff h (nodup_of_gens hF hh) x).2 hx⟩

end ArtinGaloisProofs.FanDerivedSubdivision
