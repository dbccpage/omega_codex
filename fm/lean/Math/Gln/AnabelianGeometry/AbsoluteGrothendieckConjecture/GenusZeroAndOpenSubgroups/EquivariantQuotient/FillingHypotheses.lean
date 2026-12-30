import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]

omit [IsTopologicalGroup F] [CompactSpace F] [IsTopologicalGroup E] [T2Space E] in
theorem proP_of_continuous_surjective (π : F →* E) (hπ : Continuous π) (hs : Function.Surjective π) (h : ProP p F) :
    ProP p E := by
  intro N hN hNn
  obtain ⟨k, hk⟩ := h (N.comap π) (hN.preimage hπ) (hNn.comap π)
  exact ⟨k, by rw [← hk, Subgroup.index_comap_of_surjective N hs]⟩

theorem quo_mark (π : F →* E) (hπ : Continuous π) (hs : Function.Surjective π) {g n m : ℕ}
    (α β : Fin g → F) (x : Fin n → F) (J : Fin m → Fin n) (hJ : StrictMono J) (hm : 1 ≤ m)
    (hgm : 3 ≤ 2 * g + m) (hM : MarkSys p α β x) (hkill : ∀ b, b ∉ Set.range J → π (x b) = 1)
    (hker : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t0 : F →* P,
      IsLocallyConstant t0 → (∀ b, b ∉ Set.range J → t0 (x b) = 1) → ∀ z, π z = 1 → t0 z = 1) :
    MarkSys p (fun j => π (α j)) (fun j => π (β j)) (fun a => π (x (J a))) := by
  classical
  obtain ⟨_, _, hrel, huniv⟩ := hM
  have hq : Topology.IsQuotientMap π := hπ.isClosedMap.isQuotientMap hπ hs
  refine ⟨hm, hgm, ?_, ?_⟩
  · have h1 := quo_rel_map π α β x
    rw [hrel, map_one, quo_rel_fill _ _ (fun c => π (x c)) J hJ hkill] at h1
    exact h1.symm
  · intro P _ _ hP a b ξ hr
    let ξ0 : Fin n → P := fun c => if h : ∃ i, J i = c then ξ h.choose else 1
    have hξ0J : ∀ i, ξ0 (J i) = ξ i := by
      intro i
      have h : ∃ i', J i' = J i := ⟨i, rfl⟩
      show (if h : ∃ i', J i' = J i then ξ h.choose else 1) = ξ i
      rw [dif_pos h, hJ.injective h.choose_spec]
    have hξ01 : ∀ c, c ∉ Set.range J → ξ0 c = 1 := fun c hc => dif_neg hc
    have hr0 : rel a b ξ0 = 1 := by
      rw [quo_rel_fill a b ξ0 J hJ hξ01]
      simp only [hξ0J]
      exact hr
    obtain ⟨t0, ⟨h00, h0a, h0b, h0x⟩, h0u⟩ := huniv P hP a b ξ0 hr0
    have hk : π.ker ≤ t0.ker := fun z hz => hker P hP t0 h00
      (fun c hc => by rw [h0x, hξ01 c hc]) z hz
    let t : E →* P := π.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨t0, hk⟩
    have htπ : ∀ z, t (π z) = t0 z := fun z =>
      MonoidHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv hs) ⟨t0, hk⟩ z
    refine ⟨t, ⟨?_, fun j => by rw [htπ, h0a], fun j => by rw [htπ, h0b],
      fun c => by rw [htπ, h0x, hξ0J]⟩, ?_⟩
    · intro s
      rw [← hq.isOpen_preimage]
      have : π ⁻¹' (t ⁻¹' s) = t0 ⁻¹' s := by
        ext z
        simp only [Set.mem_preimage, htπ]
      rw [this]
      exact h00 s
    · rintro t1 ⟨h10, h1a, h1b, h1x⟩
      have h1 : t1.comp π = t0 := by
        apply h0u
        refine ⟨h10.comp_continuous hπ, h1a, h1b, fun c => ?_⟩
        by_cases hc : c ∈ Set.range J
        · obtain ⟨i, rfl⟩ := hc
          rw [hξ0J]
          exact h1x i
        · rw [hξ01 c hc]
          show t1 (π (x c)) = 1
          rw [hkill c hc, map_one]
      ext y
      obtain ⟨z, rfl⟩ := hs y
      rw [htπ, ← h1]
      rfl

variable {H0 : Subgroup (padicInertiaSubgroup p)}

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space E] in
theorem quo_marked (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E) (hπ : Continuous π)
    (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z)) {n m : ℕ} (x : Fin n → F) (J : Fin m → Fin n)
    (h : Marked p ρ x) : Marked p ρ' (fun a => π (x (J a))) := by
  intro a
  obtain ⟨e, hec, he1, heσ⟩ := h (J a)
  refine ⟨π.comp e, hπ.comp hec, by rw [MonoidHom.comp_apply, he1], fun σ => ?_⟩
  obtain ⟨t, ht⟩ := heσ σ
  refine ⟨π t, ?_⟩
  rw [← he, ht, map_mul, map_mul, map_inv]
  rfl

theorem quo_transfer (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E)
    (hπ : Continuous π) (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    {g n m : ℕ} (α β : Fin g → F) (x : Fin n → F) (J : Fin m → Fin n) (hJ : StrictMono J)
    (hm : 1 ≤ m) (hgm : 3 ≤ 2 * g + m) (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hG1 : openSubgroupHomologyHodgeTate p H0 E ρ')
    (hAct : isJointlyContinuousAction p H0 E ρ') (hkill : ∀ b, b ∉ Set.range J → π (x b) = 1)
    (hker : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t0 : F →* P,
      IsLocallyConstant t0 → (∀ b, b ∉ Set.range J → t0 (x b) = 1) → ∀ z, π z = 1 → t0 z = 1) :
    MarkedGaloisHypotheses p H0 E ρ' (fun j => π (α j)) (fun j => π (β j)) (fun a => π (x (J a))) := by
  have hM := quo_mark π hπ hs α β x J hJ hm hgm hyp.2.1 hkill hker
  have hF : IsFreeProP p (⊤ : Subgroup E) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact quo_free _ _ _ hM
  exact ⟨⟨hyp.1.1, hyp.1.2.1, proP_of_continuous_surjective π hπ hs hyp.1.2.2.1, hF, hAct, hG1⟩, hM,
    quo_marked ρ ρ' π hπ he x J hyp.2.2⟩

end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
