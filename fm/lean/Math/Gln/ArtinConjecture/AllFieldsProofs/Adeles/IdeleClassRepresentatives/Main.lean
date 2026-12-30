import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleClassRepresentatives.UnitBasis
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

theorem ArtinAllFieldsProofs.Z.X.headData_holds : ArtinAllFieldsProofs.Z.X.HeadData := by
  unfold ArtinAllFieldsProofs.Z.X.HeadData
  intro p _ ι E _ _ ιE hStd K _ _ _ S hS
  obtain ⟨σ, hσ⟩ : ∃ σ : K →+* ℂ, σ.comp (algebraMap E K) = ιE := by
    letI : Algebra E ℂ := ιE.toAlgebra
    have : FiniteDimensional E K := FiniteDimensional.right ℚ E K
    exact ⟨(IsAlgClosed.lift : K →ₐ[E] ℂ).toRingHom, (IsAlgClosed.lift : K →ₐ[E] ℂ).comp_algebraMap⟩
  obtain ⟨w₀, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  have hw₀ : w₀ ∈ S := hS.P_sub ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩, hw⟩
  obtain ⟨γ, ⟨m, hm, hγ⟩, hγ1, ht⟩ := ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.torsion_bound w₀
  refine ⟨ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.uW w₀ γ, ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.uA w₀ γ,
    ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.isOpenIn_congruenceSubgroup w₀ hm hγ, ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.mem_congruenceSubgroup_iff w₀ γ,
    fun w h => ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.uW_eq_KO_of_ne w₀ γ (fun e => h (e ▸ hw₀)), ?_⟩
  have := ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.finite_quot w₀ hm hγ
  have := Fintype.ofFinite (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ ((ArtinGalois.Z.iK K 1).range ⊔ ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.uA w₀ γ))
  choose r hr1 hr2 using fun q : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ ((ArtinGalois.Z.iK K 1).range ⊔ ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.uA w₀ γ) =>
    ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.exists_rep w₀ hS.finite hm hγ hγ1 q.out
  have hr : ∀ q, (QuotientGroup.mk (r q) : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ _) = q := fun q => (hr2 q).trans q.out_eq
  refine ⟨Finset.univ.image r, fun a ha => ?_, ⟨fun a _ => Set.mem_univ _, ?_, ?_⟩, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
    exact hr1 q
  · intro a ha b hb h
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hb
    have : q = q' := by simpa [hr] using h
    rw [this]
  · exact fun q _ => ⟨r q, Finset.mem_image_of_mem r (Finset.mem_univ q), hr q⟩
  obtain ⟨n, u, hn, h1, h2, h3⟩ := ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.exists_basis w₀ hm hγ ht
  refine ⟨n, u, ?_, h1, h2, h3⟩
  have : IsTotallyComplex E := hStd.imag
  have : IsTotallyComplex K := isTotallyComplex_of_algebra E K
  rw [hn]
  simp only [ArtinSoluble.L.Op.top, Units.rank, one_mul]
  have h := IsTotallyComplex.finrank (K := K)
  have h' := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h'' := IsTotallyComplex.nrRealPlaces_eq_zero K
  have hpos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  omega
