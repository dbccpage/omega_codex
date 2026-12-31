import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink SiegelEffective SiegelEffective.U MvPolynomial

theorem fr3 (exo : AndrePinkZannierTheory.ExistsOptimalSubvariety) (n1 : SiegelZilberPink.F.N1) : AndrePinkZannierTheory.PinkAtFrames := by
  intro g h Γ s M ω ω' V fr hV few hω hVsub S hS
  have N := n1 (Pt g) (siegel g) (forms Γ) fr.noeth
  have hVs : V ⊆ siegel g := by
    obtain ⟨T0, -, hT0⟩ := hV
    intro x hx
    rw [hT0] at hx
    exact hx.1
  have hS0 : F.Sound0 (siegel g) (forms Γ) (SpecialAt Γ s) :=
    ⟨fun S' hS' => fr.sound.1 S' ((fr.sound.2.1 S').1 hS').1, fr.sound.2.2.1⟩
  set 𝒲 : Set (Set (Pt g)) := {W | OptimalAt Γ s V W ∧ W ≠ V} with h𝒲
  have hsubset : 𝒲 ⊆ {W | OptimalAt Γ s V W} := fun W hW => hW.1
  have hfin : 𝒲.Finite := few.1.subset hsubset
  have hcard : 𝒲.ncard ≤ ω := (Set.ncard_le_ncard hsubset few.1).trans few.2.1
  have key : ∀ T, SpecialAt Γ s T → dim (forms Γ) V + dim (forms Γ) T < dim (forms Γ) S →
      ∀ τ ∈ V ∩ T, ∃ W ∈ 𝒲, τ ∈ W := by
    intro T hT hdim τ hτ
    obtain ⟨hweak, hτo, hdim0, hmin⟩ := fr.pts τ (hVs hτ.1)
    have hTsub : Subvariety (forms Γ) T := fr.sound.1 T ((fr.sound.2.1 T).1 hT).1
    have horbV : orb Γ {τ} ⊆ V := hmin V hV hτ.1
    have horbT : orb Γ {τ} ⊆ T := hmin T hTsub.1 hτ.2
    obtain ⟨W, hWopt, horbW, hdef⟩ := (exo (Pt g) (siegel g) (forms Γ) (SpecialAt Γ s) fr.noeth hS0
      (orb Γ {τ}) (fr.sound.1 _ hweak)).2.2.2 V horbV
    refine ⟨W, ⟨hWopt, ?_⟩, horbW hτo⟩
    intro hWV
    rw [hWV] at hdef
    have h1 : F.defect (siegel g) (forms Γ) (SpecialAt Γ s) (orb Γ {τ}) ≤ (dim (forms Γ) T : ℤ) := by
      have hle : sInf {n | ∃ S', SpecialAt Γ s S' ∧ orb Γ {τ} ⊆ S' ∧ dim (forms Γ) S' = n} ≤ dim (forms Γ) T :=
        Nat.sInf_le ⟨T, hT, horbT, rfl⟩
      show ((sInf {n | ∃ S', SpecialAt Γ s S' ∧ orb Γ {τ} ⊆ S' ∧ dim (forms Γ) S' = n} : ℕ) : ℤ) -
        (dim (forms Γ) (orb Γ {τ}) : ℤ) ≤ dim (forms Γ) T
      rw [hdim0]
      omega
    have h2 : (dim (forms Γ) S : ℤ) - dim (forms Γ) V ≤ F.defect (siegel g) (forms Γ) (SpecialAt Γ s) V := by
      have hne : {n | ∃ S', SpecialAt Γ s S' ∧ V ⊆ S' ∧ dim (forms Γ) S' = n}.Nonempty :=
        ⟨_, S, hS.1.1, hS.1.2, rfl⟩
      obtain ⟨S', hS', hVS', hd⟩ := Nat.sInf_mem hne
      have hSS' : S ⊆ S' := hS.2 ⟨hS', hVS'⟩
      have hmono : dim (forms Γ) S ≤ dim (forms Γ) S' := N.2.2.2.1 S S' hSS'
      show (dim (forms Γ) S : ℤ) - dim (forms Γ) V ≤
        ((sInf {n | ∃ S', SpecialAt Γ s S' ∧ V ⊆ S' ∧ dim (forms Γ) S' = n} : ℕ) : ℤ) - (dim (forms Γ) V : ℤ)
      omega
    omega
  have hcl : ∀ Y ∈ 𝒲, F.Closed (siegel g) (forms Γ) Y := fun Y hY => hY.1.1.1
  obtain ⟨τ₀, hτ₀V, hτ₀⟩ : ∃ τ₀ ∈ V, ∀ W ∈ 𝒲, τ₀ ∉ W := by
    by_contra hno
    push_neg at hno
    have hcov : V ⊆ ⋃₀ 𝒲 := fun x hx => by
      obtain ⟨W, hW, hxW⟩ := hno x hx
      exact ⟨W, hW, hxW⟩
    obtain ⟨Y, hY, hVY⟩ := (N.2.2.1 𝒲 hfin hcl).2 V hVsub hcov
    exact hY.2 (Set.Subset.antisymm hY.1.2.1 hVY)
  have hpick : ∀ W : Set (Pt g), ∃ (P : MvPolynomial (LevelCharacteristic g M) ℂ) (k : ℕ), W ∈ 𝒲 → k ≤ ω ∧ P.IsHomogeneous k ∧
      eval (thetaNull₂ M τ₀) P ≠ 0 ∧ ∀ τ ∈ W, eval (thetaNull₂ M τ) P = 0 := by
    intro W
    by_cases hW : W ∈ 𝒲
    · obtain ⟨𝒢, h𝒢, hW𝒢⟩ := few.2.2 W hW.1
      have hn : τ₀ ∉ W := hτ₀ W hW
      rw [hW𝒢] at hn
      have hex : ∃ P ∈ 𝒢, eval (thetaNull₂ M τ₀) P ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hn ⟨hVs hτ₀V, hc⟩
      obtain ⟨P, hP, hP0⟩ := hex
      obtain ⟨⟨k, hk, hhom⟩, -⟩ := h𝒢 P hP
      refine ⟨P, k, fun _ => ⟨hk, hhom, hP0, fun τ hτ => ?_⟩⟩
      rw [hW𝒢] at hτ
      exact hτ.2 P hP
    · exact ⟨0, 0, fun hW' => absurd hW' hW⟩
  choose Pf kf hPf using hpick
  refine ⟨∏ W ∈ hfin.toFinset, Pf W, ⟨⟨∑ W ∈ hfin.toFinset, kf W, ?_, ?_⟩, fun _ => Set.mem_univ _⟩,
    ⟨τ₀, hτ₀V, ?_⟩, ?_⟩
  · calc ∑ W ∈ hfin.toFinset, kf W ≤ hfin.toFinset.card • ω :=
          Finset.sum_le_card_nsmul _ _ _ (fun W hW => (hPf W (hfin.mem_toFinset.1 hW)).1)
      _ = 𝒲.ncard * ω := by rw [smul_eq_mul, Set.ncard_eq_toFinset_card 𝒲 hfin]
      _ ≤ ω * ω := Nat.mul_le_mul_right _ hcard
      _ = ω ^ 2 := (sq ω).symm
      _ ≤ ω' := hω
  · exact IsHomogeneous.prod _ _ _ (fun W hW => (hPf W (hfin.mem_toFinset.1 hW)).2.1)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 (fun W hW => (hPf W (hfin.mem_toFinset.1 hW)).2.2.1)
  · intro T hT hdim τ hτ
    obtain ⟨W, hW, hτW⟩ := key T hT hdim τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hW) ((hPf W hW).2.2.2 τ hτW)

end AndrePinkZannierTheory.P
