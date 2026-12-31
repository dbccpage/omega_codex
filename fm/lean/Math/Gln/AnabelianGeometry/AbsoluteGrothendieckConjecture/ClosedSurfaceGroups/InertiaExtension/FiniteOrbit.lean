import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.Conjugation

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem conjNormal_mem_ZG (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ) (γ : E) {d : π.ker} (hd : d ∈ GaloisEigenclassElements p ρ) :
    MulAut.conjNormal γ d ∈ GaloisEigenclassElements p ρ := by
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  intro V hV hdV
  let cγ : MulAut π.ker := MulAut.conjNormal γ
  have hcγ : Continuous cγ := continuous_conjNormal_ker p π γ
  let V' : Subgroup π.ker := V.comap cγ.toMonoidHom
  have hV' : IsOpen (V' : Set π.ker) := hV.preimage hcγ
  have hmem : ∀ v, v ∈ V' ↔ cγ v ∈ V := fun v => Iff.rfl
  obtain ⟨H, hHo, -, hK, hU⟩ := hd V' hV' hdV
  let cj := inertiaConj p (π γ)
  let f := sectionConjDefect p π s hs γ
  have hkey : ∀ σ v, ρ σ (cγ v) = cγ (f σ * ρ (cj σ) v * (f σ)⁻¹) := df_key p π s hs ρ hρ γ
  let T : Set (InertiaOfOpenSubgroup p Γ) := {σ | ((cj σ : InertiaOfOpenSubgroup p Γ) : padicInertiaSubgroup p) ∈ H ∧ f σ ∈ V'}
  have hT : IsOpen T :=
    (hHo.preimage (continuous_subtype_val.comp (continuous_inertiaConj p (π γ)))).inter
      (hV'.preimage (continuous_sectionConjDefect p π s hsc hs γ))
  have hT1 : (1 : InertiaOfOpenSubgroup p Γ) ∈ T := by
    refine ⟨?_, ?_⟩
    · show ((inertiaConj p (π γ) 1 : InertiaOfOpenSubgroup p Γ) : padicInertiaSubgroup p) ∈ H
      rw [inertiaConj_one]; exact H.one_mem
    · show sectionConjDefect p π s hs γ 1 ∈ V'
      rw [sectionConjDefect_one]; exact V'.one_mem
  have hTo : IsOpen ((Subtype.val : InertiaOfOpenSubgroup p Γ → padicInertiaSubgroup p) '' T) :=
    (isOpen_inertiaOfOpenSubgroup p hΓ).isOpenMap_subtype_val T hT
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hTo
    ⟨1, hT1, rfl⟩
  have hNT : ∀ σ : InertiaOfOpenSubgroup p Γ, (σ : padicInertiaSubgroup p) ∈ (N : Subgroup (padicInertiaSubgroup p)) → σ ∈ T := by
    intro σ hσ
    obtain ⟨σ0, h0, e⟩ := hN hσ
    rwa [Subtype.ext e] at h0
  refine ⟨(N : Subgroup (padicInertiaSubgroup p)), N.isOpen', ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨σ0, -, e⟩ := hN hσ
    rw [← e]; exact σ0.2
  · intro σ hσ u
    obtain ⟨h1, h2⟩ := hNT σ hσ
    obtain ⟨v, rfl⟩ : ∃ v, cγ v = u := ⟨cγ⁻¹ u, by simp⟩
    rw [hkey, ← hmem, ← hmem, Subgroup.mul_mem_cancel_right _ (V'.inv_mem h2),
      Subgroup.mul_mem_cancel_left _ h2]
    exact hK (cj σ) h1 v
  · intro σ hσ
    obtain ⟨h1, h2⟩ := hNT σ hσ
    obtain ⟨u, hu⟩ := hU (cj σ) h1
    refine ⟨u, fun lam hlam => ?_⟩
    have hl' : IsHom p V' (fun z => lam (cγ z)) := by
      refine ⟨hlam.1.comp hcγ.continuousOn (fun z hz => hz), fun x hx y hy => ?_⟩
      show lam (cγ (x * y)) = _
      rw [map_mul]; exact hlam.2 _ hx _ hy
    have h3 : ρ (cj σ) d ∈ V' := (hK (cj σ) h1 d).2 hdV
    show lam (ρ σ (cγ d)) = u * lam (cγ d)
    rw [hkey]
    exact (isHom_apply_conj_of_mem₂ p hl' h2 h3).trans (hu _ hl')

theorem maxCyc_conjNormal (π : E →* Γ) (γ : E) {c : π.ker} (hc : MaxCyc c) :
    MaxCyc (MulAut.conjNormal γ c : π.ker) := by
  have h := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.maxCyc_map_of_continuous_inverse ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker)
    ((MulAut.conjNormal γ⁻¹ : MulAut π.ker) : π.ker →* π.ker) (continuous_conjNormal_ker p π γ)
    (continuous_conjNormal_ker p π γ⁻¹) (fun y => by
      apply Subtype.ext; simp) (fun y => by
      apply Subtype.ext; simp) hc
  exact h

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
theorem cusp_cc {k : ℕ} {c : Fin k → F} {z : F} (hz : MaxCyc z) (h : z ∈ Cusp c) :
    ∃ i, ConjCyc (c i) z := by
  obtain ⟨i, t, ht⟩ := h
  exact ⟨i, t, le_antisymm (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.cyc_le_cyc_of_mem ht) (hz.2 _ (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.cyc_le_cyc_of_mem ht))⟩
end

theorem finite_conjCyc_orbit_of_maximal (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ) {k : ℕ} (z : Fin k → π.ker)
    (hZ : GaloisEigenclassElements p ρ ⊆ Cusp z ∪ {1}) {c : π.ker} (hc : MaxCyc c) (hcZ : c ∈ GaloisEigenclassElements p ρ) :
    ∃ S : Finset π.ker, ∀ (γ : E) (c' : π.ker), (c' : E) = γ * c * γ⁻¹ → ∃ w ∈ S, ConjCyc w c' := by
  classical
  refine ⟨Finset.univ.image z, fun γ c' hc' => ?_⟩
  have e : c' = MulAut.conjNormal γ c := Subtype.ext (by rw [hc', MulAut.conjNormal_apply])
  have h1 : c' ∈ GaloisEigenclassElements p ρ := e ▸ conjNormal_mem_ZG p π hΓ ρ hO γ hcZ
  have h2 : MaxCyc c' := e ▸ maxCyc_conjNormal p π γ hc
  rcases hZ h1 with h3 | h3
  · obtain ⟨i, hi⟩ := cusp_cc h2 h3
    exact ⟨z i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  · exact absurd h3 h2.1

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
