import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx

theorem Step3J_holds : Step3J := by
  intro hbasic hexact hses p N K R W _ _ _ _ _ _ X 𝒮 ι h θ hv hh h0
  obtain ⟨hlast, hY⟩ := hbasic p N K R W X 𝒮 ι h hv hh
  have step : ∀ i : ℕ, i ≤ N - 1 → ∀ σ ⊆ Finset.Ioo i N, AbsentSys (Y X 𝒮 σ i) h θ := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi σ hσ
      obtain ⟨m1, m2, hinj, hsurj, hker⟩ :=
        hexact p N K R W X 𝒮 σ (i + 1) hv (by omega) (by omega) hσ
      simp only [Nat.add_sub_cancel] at m1 m2 hinj hsurj hker
      refine hses R (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → W) _ _ _ ι h θ (hY _ _).1 (hY _ _).1 (hY _ _).1
        m1 m2 (hY _ _).2 (hY _ _).2 (hY _ _).2 hinj hsurj hker (ih (by omega) _ ?_) (ih (by omega) _ ?_)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp only [Finset.mem_Ioo]; omega
        · have h' := Finset.mem_Ioo.mp (hσ hx)
          simp only [Finset.mem_Ioo]; omega
      · intro x hx
        have h' := Finset.mem_Ioo.mp (hσ hx)
        simp only [Finset.mem_Ioo]; omega
  rw [← hlast]
  exact step (N - 1) le_rfl ∅ (Finset.empty_subset _)

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
