import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.NormalClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.FormCharacterModPower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.QuotientWeights

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem surfaceSystem_image_cappedQuotient {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x)
    (π : F →* E) (hπ : Continuous π) (hs : Function.Surjective π)
    (hq : Topology.IsQuotientMap π) (hg : 2 ≤ g) (hkill : ∀ c, π (x c) = 1)
    (hker : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t0 : F →* P,
      IsLocallyConstant t0 → (∀ c, t0 (x c) = 1) → ∀ z, π z = 1 → t0 z = 1) :
    SurfSys p ⊤ g (fun i => ⟨π (α i), Subgroup.mem_top _⟩)
      (fun i => ⟨π (β i), Subgroup.mem_top _⟩) := by
  refine ⟨hg, ?_, ?_⟩
  · apply (⊤ : Subgroup E).subtype_injective
    rw [map_list_prod, List.map_ofFn, map_one]
    have h1 := quo_rel_map π α β x
    rw [hM.2.2.1, map_one] at h1
    simp only [rel, hkill] at h1
    simpa [Function.comp_def] using h1.symm
  · intro P _ _ hP a' b' hr
    have hr0 : rel a' b' (fun _ : Fin n => (1 : P)) = 1 := by
      simp [rel, hr]
    obtain ⟨t0, ⟨h00, h0a, h0b, h0x⟩, h0u⟩ := hM.2.2.2 P hP a' b' _ hr0
    have hk : π.ker ≤ t0.ker := fun z hz => hker P hP t0 h00 h0x z hz
    let t : E →* P := π.liftOfRightInverse (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨t0, hk⟩
    have htπ : ∀ z, t (π z) = t0 z := fun z =>
      MonoidHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv hs) ⟨t0, hk⟩ z
    have htl : IsLocallyConstant t := by
      intro s
      rw [← hq.isOpen_preimage]
      have : π ⁻¹' (t ⁻¹' s) = t0 ⁻¹' s := by
        ext z
        simp only [Set.mem_preimage, htπ]
      rw [this]
      exact h00 s
    refine ⟨t.comp (⊤ : Subgroup E).subtype, ⟨htl.comp_continuous continuous_subtype_val,
      fun j => htπ (α j) ▸ h0a j, fun j => htπ (β j) ▸ h0b j⟩, ?_⟩
    rintro t1 ⟨h10, h1a, h1b⟩
    let s1 : F →* P := t1.comp (π.codRestrict ⊤ fun _ => Subgroup.mem_top _)
    have hs1 : IsLocallyConstant s1 := by
      exact h10.comp_continuous (hπ.subtype_mk _)
    have h1 : s1 = t0 := by
      apply h0u
      refine ⟨hs1, h1a, h1b, fun c => ?_⟩
      have : (⟨π (x c), Subgroup.mem_top _⟩ : (⊤ : Subgroup E)) = 1 := Subtype.ext (hkill c)
      show t1 ⟨π (x c), _⟩ = 1
      rw [this, map_one]
    ext y
    obtain ⟨z, hz⟩ := hs y.1
    have hy : y = ⟨π z, Subgroup.mem_top _⟩ := Subtype.ext hz.symm
    subst hy
    show t1 ⟨π z, _⟩ = t (π z)
    rw [htπ, ← h1]
    rfl

end

theorem cappedQuotientExists_by_filling_cusps : AbsoluteGrothendieck.UniformWeights.CappedQuotientExists p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hg
  have hA := hyp.1.2.2.2.2.1
  have hM := hyp.2.2
  let S : Set (Fin n) := Set.univ
  let π : F →* F ⧸ quo_N x S := QuotientGroup.mk' (quo_N x S)
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hq : Topology.IsQuotientMap π := QuotientGroup.isQuotientMap_mk _
  have he : ∀ σ z, π (ρ σ z) = quo_rho ρ hA x hM S σ (π z) :=
    fun σ z => (quo_rho_mk ρ hA x hM S σ z).symm
  have hkill : ∀ c, π (x c) = 1 := by
    intro b
    exact (QuotientGroup.eq_one_iff _).2 ((quo_N_mem x S _).2 fun W _ _ hW => hW b (Set.mem_univ b))
  have hker : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t0 : F →* P,
      IsLocallyConstant t0 → (∀ c, t0 (x c) = 1) → ∀ z, π z = 1 → t0 z = 1 := by
    intro P _ _ _ t0 h00 h0x z hz
    have hz' : z ∈ quo_N x S := (QuotientGroup.eq_one_iff z).1 hz
    exact (quo_N_mem x S z).1 hz' t0.ker (h00 {1}) inferInstance fun b _ => h0x b
  have hSurf := surfaceSystem_image_cappedQuotient hyp.2.1 π hπ hs hq hg hkill hker
  refine ⟨F ⧸ quo_N x S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, quo_rho ρ hA x hM S, π, _, _, ⟨hπ, hs, he, fun z => ?_⟩,
    ⟨hyp.1.1, hyp.1.2.1, proP_of_continuous_surjective π hπ hs hyp.1.2.2.1, ⟨g, _, _, hSurf⟩, quo_rho_act ρ hA x hM S,
      (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.g1q_main (p := p) H0 F ρ _ _ π hπ hs he hyp.1).1⟩, hSurf, ?_⟩
  · rw [← quo_N_eq x]
    exact QuotientGroup.eq_one_iff z
  · intro σ l l' hl hl'
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    exact h2_mod hyp.2.1 hM (quo_rho ρ hA x hM S) π hπ hkill he σ hl hl' k

end
end AbsoluteGrothendieck.UniformWeights.CapQ
