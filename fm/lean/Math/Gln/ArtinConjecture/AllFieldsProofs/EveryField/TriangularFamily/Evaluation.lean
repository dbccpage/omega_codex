import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightedGradedCompletion
open ArtinAllFields.EF ArtinSoluble.CA IsLocalRing MvPowerSeries
variable {Q B κ : Type} [CommRing Q] [IsCNL Q] [CommRing B] [Algebra Q B] [IsCNL B] [IsLocalHom (algebraMap Q B)] [Finite κ]

theorem isLocalHom_comp_equiv {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] [Algebra Q A₁] [Algebra Q A₂]
    (f : A₂ →ₐ[Q] B) (e : A₁ ≃ₐ[Q] A₂) [IsLocalHom f] : IsLocalHom (f.comp e.toAlgHom) :=
  ⟨fun x hx => by
    have h1 : IsUnit (e x) := IsLocalHom.map_nonunit (f := f) _ hx
    simpa using h1.map e.symm⟩

theorem exists_ev (a : κ → B) (ha : ∀ j, a j ∈ maximalIdeal B) :
    ∃ f : MvPowerSeries κ Q →ₐ[Q] B, IsLocalHom f ∧ ∀ j, f (X j) = a j := by
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := Q) (σ := κ)
  have : AnalyticLocalRing Q B := AnalyticLocalRing.of_isCNL
  have hl : IsLocalHom (Ser.ev Q a) := (Ser.isLocalHom_iff _).2 fun i => by rw [Ser.ev_X ha]; exact ha i
  refine ⟨(Ser.ev Q a).comp e.symm.toAlgHom, isLocalHom_comp_equiv _ _, fun j => ?_⟩
  have hj : e.symm (X j) = Ser.X Q j := by rw [← he j]; simp
  simp [hj, Ser.ev_X ha]

theorem ev_ext (f g : MvPowerSeries κ Q →ₐ[Q] B) [IsLocalHom f] (h : ∀ j, f (X j) = g (X j)) : f = g := by
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := Q) (σ := κ)
  have : AnalyticLocalRing Q B := AnalyticLocalRing.of_isCNL
  have := isLocalHom_comp_equiv f e
  have k := Ser.hom_ext (f.comp e.toAlgHom) (g.comp e.toAlgHom) fun i => by simp [he, h]
  ext x
  simpa using congrArg (fun φ : Ser Q κ →ₐ[Q] B => φ (e.symm x)) k

theorem ev_local_of_X (f : MvPowerSeries κ Q →ₐ[Q] B) (hf : ∀ j, f (X j) ∈ maximalIdeal B) : IsLocalHom f := by
  obtain ⟨g, hg, hgX⟩ := exists_ev (Q := Q) (B := B) (fun j => f (X j)) hf
  rwa [ev_ext g f fun j => by rw [hgX]] at hg

end ArtinAllFieldsProofs.WeightedGradedCompletion
