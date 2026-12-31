import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory
open SiegelZilberPink SiegelEffective SiegelEffective.U

theorem P.fr2 (hISL : AndrePinkZannierTheory.IsolatedPointOptimal) (hN1 : SiegelZilberPink.F.N1) : AndrePinkZannierTheory.IsolatedPointsBound := by
  classical
  intro g h Γ s M ω ω' V hF hV hFew hω
  obtain ⟨hfin, hcard, -⟩ := hFew
  have hVX : V ⊆ siegel g := by
    obtain ⟨T, -, hT⟩ := hV
    rw [hT]
    exact fun x hx => hx.1
  set S := hfin.toFinset.filter (fun W => ∃ τ, τ ∈ V ∧ W = orb Γ {τ}) with hS
  let c : S → Pt g := fun W => Classical.choose (Finset.mem_filter.1 W.2).2
  have hc : ∀ W : S, c W ∈ V ∧ (W : Set (Pt g)) = orb Γ {c W} := fun W =>
    Classical.choose_spec (Finset.mem_filter.1 W.2).2
  refine ⟨S.attach.image c, ?_, ?_, ?_, ?_⟩
  · calc (S.attach.image c).card ≤ S.attach.card := Finset.card_image_le
      _ = S.card := Finset.card_attach
      _ ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {W | OptimalAt Γ s V W}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ ω := hcard
      _ ≤ ω ^ 2 := by
        first
          | exact Nat.le_self_pow two_ne_zero ω
          | (rcases ω with _ | n
             · simp
             · nlinarith)
      _ ≤ ω' := hω
  · intro τ hτ
    obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hτ)
    exact (hc W).1
  · intro τ hτo hiso
    have hopt := hISL g h Γ s V hF hV τ hτo hiso
    have hmem : orb Γ {τ} ∈ S := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hopt, τ, hiso.1, rfl⟩
    have e := (hc ⟨_, hmem⟩).2
    change orb Γ {τ} = _ at e
    have h1 : τ ∈ orb Γ {c ⟨_, hmem⟩} := by
      rw [← e]
      exact (hF.pts τ (hVX hiso.1)).2.1
    obtain ⟨γ, hγ, x, hx, he⟩ := h1
    rw [Set.mem_singleton_iff] at hx
    refine ⟨γ, hγ, x, ?_, he⟩
    rw [hx]
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_attach _ _, rfl⟩)
  · intro hsub hd hns τ hτ
    obtain ⟨hτV, hτo⟩ := hτ
    refine ⟨hτV, fun S' hw hτS hSV => ?_⟩
    obtain ⟨-, -, -, -, hN⟩ := hN1 (Pt g) (siegel g) (forms Γ) hF.noeth
    have hS'sub : Subvariety (forms Γ) S' := hF.sound.1 S' hw
    have hS'sp : SpecialAt Γ s S' := (hF.sound.2.1 S').2 ⟨hw, τ, hτS, hτo⟩
    have hS'V : S' ⊂ V := by
      rcases hSV.eq_or_ssubset with e | e
      · exact absurd (e ▸ hS'sp) hns
      · exact e
    have hd0 : dim (forms Γ) S' = 0 := by
      have hlt := (hN S' hS'sub).2 V hsub hS'V
      change dim (forms Γ) S' < dim (forms Γ) V at hlt
      omega
    obtain ⟨hw1, -, hd1, hmin⟩ := hF.pts τ (hVX hτV)
    have h1 : orb Γ {τ} ⊆ S' := hmin S' hS'sub.1 hτS
    rcases h1.eq_or_ssubset with e | e
    · exact e.symm
    · have hlt := (hN _ (hF.sound.1 _ hw1)).2 S' hS'sub e
      change dim (forms Γ) (orb Γ {τ}) < dim (forms Γ) S' at hlt
      omega

end AndrePinkZannierTheory
