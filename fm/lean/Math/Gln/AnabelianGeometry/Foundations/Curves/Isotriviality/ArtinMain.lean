import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentStatements
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.ArtinDegreeBound

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem commutingGaloisDescent_holds : CommutingGaloisDescent := by
  intro k F E _ _ _ _ _ _ _ _ hk hFF hFE J σ Q hQ hJ hσc hσJ hcomm
  set ι := algebraMap F E with hι
  have hkι : ∀ c : k, algebraMap k E c = ι (algebraMap k F c) := fun c =>
    IsScalarTower.algebraMap_apply k F E c
  have hadj : IntermediateField.adjoin F (J : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : Subfield.closure (Set.range (algebraMap k E) ∪ (J : Set E)) ≤
        (IntermediateField.adjoin F (J : Set E)).toSubfield := by
      rw [Subfield.closure_le]
      rintro w (⟨c, rfl⟩ | hw)
      · rw [hkι]
        exact (IntermediateField.adjoin F (J : Set E)).algebraMap_mem _
      · exact IntermediateField.subset_adjoin F _ hw
    rw [hJ] at hle
    exact hle (Subfield.mem_top z)
  have hfd : FiniteDimensional F E := by
    have : FiniteDimensional F (IntermediateField.adjoin F (J : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    rw [hadj] at this
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  let E₁ : Subfield E := RingHom.eqLocusField (σ : E →+* E) (RingHom.id E)
  have hE₁ : ∀ z, z ∈ E₁ ↔ σ z = z := fun z => Iff.rfl
  let V' : Set F := {a | ι a ∈ E₁}
  let F₁ : Subfield E := Subfield.closure (Set.range (algebraMap k E) ∪ ι '' V')
  have hst : ∀ (γ : E ≃ₐ[F] E) (z : E), z ∈ E₁ → γ • z ∈ E₁ := by
    intro γ z hz
    rw [hE₁] at hz ⊢
    rw [AlgEquiv.smul_def, hcomm, hz]
  have hF₁ : ∀ z ∈ E₁, (∀ γ : E ≃ₐ[F] E, γ • z = z) → z ∈ F₁ := by
    intro z hz hfix
    obtain ⟨a, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) z).2
      (fun f => by simpa [AlgEquiv.smul_def] using hfix f)
    exact Subfield.subset_closure (Or.inr ⟨a, hz, rfl⟩)
  have htop : ∀ K : Subfield E, F₁ ≤ K → E₁ ≤ K → K = ⊤ := by
    intro K h1 h2
    rw [eq_top_iff, ← hJ, Subfield.closure_le]
    rintro w (hw | hw)
    · exact h1 (Subfield.subset_closure (Or.inl hw))
    · exact h2 ((hE₁ w).2 (hσJ w hw))
  obtain ⟨hfd₁, hbound⟩ := finrank_le_card_of_fixed₂ (E ≃ₐ[F] E) E₁ F₁ hst hF₁ htop
  have hcard : Fintype.card (E ≃ₐ[F] E) = Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank F E
  have hF₁L : F₁ ≤ ι.fieldRange := by
    rw [Subfield.closure_le]
    rintro w (⟨c, rfl⟩ | ⟨a, -, rfl⟩)
    · exact ⟨algebraMap k F c, (hkι c).symm⟩
    · exact ⟨a, rfl⟩
  let F₂ : IntermediateField F₁ E := ι.fieldRange.toIntermediateField (fun x => hF₁L x.2)
  have hfd₂ : FiniteDimensional F₂ E := Module.Finite.of_restrictScalars_finite F₁ F₂ E
  have hinj : Function.Injective (fun γ : E ≃ₐ[F] E => (⟨γ.toRingHom, fun x => by
      obtain ⟨a, ha⟩ := x.2
      change γ (x : E) = (x : E)
      rw [← ha]
      exact γ.commutes a⟩ : E →ₐ[F₂] E)) := by
    intro γ δ h
    ext z
    exact congrArg (fun φ : E →ₐ[F₂] E => φ z) h
  have h1 : Nat.card (E ≃ₐ[F] E) ≤ Nat.card (E →ₐ[F₂] E) := Nat.card_le_card_of_injective _ hinj
  have h2 : Nat.card (E →ₐ[F₂] E) ≤ Module.finrank F₂ E := card_algHom_le_finrank F₂ E E
  have h3 := Module.finrank_mul_finrank F₁ F₂ E
  have h4 : 0 < Module.finrank F₂ E := Module.finrank_pos
  have h5 : 0 < Module.finrank F₁ F₂ := Module.finrank_pos
  rw [Nat.card_eq_fintype_card] at h1
  have h6 : Module.finrank F₁ F₂ = 1 := by nlinarith
  have hbot : F₂ = ⊥ := IntermediateField.finrank_eq_one_iff.1 h6
  have hLF₁ : ∀ a : F, ι a ∈ F₁ := by
    intro a
    have : ι a ∈ F₂ := ⟨a, rfl⟩
    rw [hbot, IntermediateField.mem_bot] at this
    obtain ⟨c, hc⟩ := this
    rw [← hc]
    exact c.2
  have hgen : Subfield.closure (Set.range (algebraMap k F) ∪ V') = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have hle : F₁ ≤ Subfield.map ι (Subfield.closure (Set.range (algebraMap k F) ∪ V')) := by
      rw [Subfield.closure_le]
      rintro w (⟨c, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨algebraMap k F c, Subfield.subset_closure (Or.inl ⟨c, rfl⟩), (hkι c).symm⟩
      · exact ⟨v, Subfield.subset_closure (Or.inr hv), rfl⟩
    obtain ⟨b, hb, hba⟩ := hle (hLF₁ a)
    rwa [ι.injective hba] at hb
  obtain ⟨S, hS⟩ := hFF.1
  have hmem : ∀ s ∈ S, s ∈ IntermediateField.adjoin k V' := by
    intro s _
    have h7 : (IntermediateField.adjoin k V').toSubfield = ⊤ := by
      rw [IntermediateField.adjoin_toSubfield]
      exact hgen
    have h := Subfield.mem_top s
    rw [← h7] at h
    exact h
  choose T hTV hT using fun s (hs : s ∈ S) => IntermediateField.exists_finset_of_mem_adjoin (hmem s hs)
  let J' : Finset F := S.attach.biUnion (fun s => T s.1 s.2)
  have hJ'V : ∀ y ∈ J', ι y ∈ E₁ := by
    intro y hy
    obtain ⟨s, -, hys⟩ := Finset.mem_biUnion.1 hy
    exact hTV s.1 s.2 hys
  have hJ'gen : Subfield.closure (Set.range (algebraMap k F) ∪ (J' : Set F)) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubfield]
    have h8 : IntermediateField.adjoin k (J' : Set F) = ⊤ := by
      rw [eq_top_iff, ← hS, IntermediateField.adjoin_le_iff]
      intro s hs
      refine IntermediateField.adjoin.mono k _ _ ?_ (hT s hs)
      intro y hy
      exact Finset.mem_biUnion.2 ⟨⟨s, hs⟩, Finset.mem_attach _ _, hy⟩
    rw [h8]
    rfl
  obtain ⟨τ, hτ⟩ := exists_ringAut_lift_frobenius hk ι σ J' Q hQ hJ'gen (fun y hy => (hE₁ _).1 (hJ'V y hy))
    (fun c => by rw [← hkι, hσc, hkι])
  refine ⟨J', τ, hJ'gen, fun c => ι.injective (by rw [hτ, ← hkι, hσc, hkι]),
    fun y hy => ι.injective (by rw [hτ]; exact (hE₁ _).1 (hJ'V y hy))⟩

end PadicSections.G.Mv
