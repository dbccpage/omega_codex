import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.RelationComposition
set_option autoImplicit false
open ArtinGalois.Fam (NatHyperfilter₂)
namespace ArtinGaloisProofs.rks_rho

theorem exists_choice {B : ArtinGalois.Fam.Base} {D₀ D D' : ArtinGalois.Fam.Datum B} {h : D₀.F ≤ D.F} {h' : D₀.F ≤ D'.F}
    {ρ : Fin D.r → Fin D₀.r} {ρ' : Fin D'.r → Fin D₀.r}
    (hs : ∀ᶠ n in NatHyperfilter₂, HRn D₀ D h ρ n ∧ HRn D₀ D' h' ρ' n) :
    ∃ f : ℕ → Fin D'.r → Fin D.r, ∀ n i', HRn D₀ D h ρ n ∧ HRn D₀ D' h' ρ' n →
      ρ (f n i') = ρ' i' ∧ ArtinGalois.Fam.PlaceLiesAbove (D'.q i' n) (D.q (f n i') n) := by
  obtain ⟨n₀, hn₀⟩ := hs.exists
  have hex : ∀ n i', ∃ i, HRn D₀ D h ρ n ∧ HRn D₀ D' h' ρ' n →
      ρ i = ρ' i' ∧ ArtinGalois.Fam.PlaceLiesAbove (D'.q i' n) (D.q i n) := by
    intro n i'
    by_cases hn : HRn D₀ D h ρ n ∧ HRn D₀ D' h' ρ' n
    · obtain ⟨i, hi⟩ := choose_n hn.1 hn.2 i'
      exact ⟨i, fun _ => hi⟩
    · obtain ⟨i, -⟩ := choose_n hn₀.1 hn₀.2 i'
      exact ⟨i, fun hm => absurd hm hn⟩
  choose f hf using hex
  exact ⟨f, hf⟩

end ArtinGaloisProofs.rks_rho

theorem ArtinGaloisProofs.rk_sk.rhoEx_holds : ArtinGaloisProofs.rk_sk.RhoEx := by
  unfold ArtinGaloisProofs.rk_sk.RhoEx
  intro B Δ D₀ D D' h h' hF ρ ρ' _ _ _ H1 H2
  rw [ArtinGaloisProofs.rks_rho.hr_iff_eventually] at H1 H2
  have hs := H1.and H2
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.rks_rho.exists_choice hs
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.rks_rho.exists_eventually_eq_const_ultrafilter f
  refine ⟨c, ?_⟩
  rw [ArtinGaloisProofs.rks_rho.hr_iff_eventually]
  filter_upwards [hs, hc] with n hn hcn
  rw [← hcn]
  exact ArtinGaloisProofs.rks_rho.step hF hn.1 hn.2 (fun i' => hf n i' hn)
