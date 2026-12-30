import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.SubquotientCrystalline
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix
open PadicHodge

theorem ArtinGalois.AutomorphyLiftingGlobalData.slopesAdditiveOfSlopesUnique_holds : ArtinGalois.AutomorphyLiftingGlobalData.SlopesAdditiveOfSlopesUnique := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.SlopesAdditiveOfSlopesUnique ArtinGalois.AutomorphyLiftingGlobalData.SlopesExt
  intro hSU hWD p k n _ H U U₁ U₂ X hc hblk
  let V : LRep p (k + n) := fun g => X * U g * X⁻¹
  have hV : ∀ g ∈ H, ∃ c, (V g).val = ArtinGaloisProofs.SlopesInExtensions.bd (U₁ g).val c 0 (U₂ g).val := fun g hg => hblk g hg
  have ho : IsOpen (H : Set (Γ p)) := hc.1.1
  have hres := (PadicHodge.local_admissibility_laws p).res (k + n) H H U V X 1 ho (fun g hg => by simpa using hg)
    (fun g _ => by simp [V])
  have hcV : Crys H V := hres.1 hc
  obtain ⟨hc1, hc2⟩ := ArtinGaloisProofs.SlopesInExtensions.sub_crys hV hcV
  refine ⟨hc1, hc2, fun s₁ s₂ hs₁ hs₂ => ?_, fun γ M₁ M₂ h1 h2 => ?_⟩
  · obtain ⟨r₁, N₁, w₁, e₁⟩ := hs₁
    obtain ⟨r₂, N₂, w₂, e₂⟩ := hs₂
    obtain ⟨r, hr⟩ := hWD p (k + n) H H V hcV.1 le_rfl hcV
    have hSV : ArtinGalois.Data.Slopes H V (s₁ + s₂) := ⟨r, 0, hr, fun γ hγ f hf hd => by
      rw [e₁ γ hγ f hf hd, e₂ γ hγ f hf hd, ArtinGaloisProofs.SlopesInExtensions.charpoly_ext hV hr w₁ w₂ hγ hd,
        Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
        Multiset.map_add]⟩
    exact (hSU p (k + n) H V).2.2.2 U X⁻¹ _ (fun g _ => by simp [V, mul_assoc]) hSV
  · have htU := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ H U ((PadicHodge.local_admissibility_laws p).cris_dR _ H U hc)
    have ht1 := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ H U₁ ((PadicHodge.local_admissibility_laws p).cris_dR _ H U₁ hc1)
    have ht2 := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ H U₂ ((PadicHodge.local_admissibility_laws p).cris_dR _ H U₂ hc2)
    obtain ⟨htV, hiff⟩ := hres.2.2.2.1 htU
    obtain ⟨M, hMc, hM⟩ := htV.2 γ
    obtain ⟨M₁', c1, h1'⟩ := ht1.2 γ
    obtain ⟨M₂', c2, h2'⟩ := ht2.2 γ
    have e1 : M₁ = M₁' := Multiset.ext.2 fun i => (h1 i).trans (h1' i).symm
    have e2 : M₂ = M₂' := Multiset.ext.2 fun i => (h2 i).trans (h2' i).symm
    have hle : M ≤ M₁ + M₂ := Multiset.le_iff_count.2 fun i => by
      rw [Multiset.count_add, hM i, h1 i, h2 i]
      exact ArtinGaloisProofs.SlopesInExtensions.ht_le ho hV γ i
    have heq : M = M₁ + M₂ := Multiset.eq_of_le_of_card_le hle (by
      rw [Multiset.card_add, e1, e2, c1, c2, hMc])
    have := (hiff γ (M₁ + M₂)).2 (heq ▸ hM)
    rw [mul_one] at this
    exact this
