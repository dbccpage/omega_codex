import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismRestriction.AgreementOnGenerators

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.B

theorem aut_fixes_closure_generators {K₁ k T : Type} [Field K₁] [Field k] [Field T] [Algebra K₁ k] [Algebra k T]
    (Z : IntermediateField k T) (S : Set Z) (d : k ≃ₐ[K₁] k) (s : ConstantPreservingAut₃ k Z)
    (h2 : ∀ c : k, s.σ (algebraMap k Z c) = algebraMap k Z (d c)) (hS : ∀ x ∈ S, s.σ x = x) :
    ∀ x ∈ Subfield.closure (Set.range (ZarhinThetaJacobians.cK (K := K₁) (k := k) : K₁ → Z) ∪ S), s.σ x = x := by
  have hle : Subfield.closure (Set.range (ZarhinThetaJacobians.cK (K := K₁) (k := k) : K₁ → Z) ∪ S) ≤
      s.σ.toRingHom.eqLocusField (RingHom.id Z) := by
    rw [Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | hx)
    · show s.σ (algebraMap k Z (algebraMap K₁ k c)) = algebraMap k Z (algebraMap K₁ k c)
      rw [h2, d.commutes]
    · exact hS x hx
  intro x hx
  exact hle hx

theorem fieldOfDefinition_of_aut_extension {K₁ k T : Type} [Field K₁] [Field k] [Field T] [Algebra K₁ k] [Algebra k T]
    (Z : IntermediateField k T) (S : Finset Z)
    (hS : Subfield.closure (Set.range (algebraMap k Z) ∪ (S : Set Z)) = ⊤)
    (hl : ∀ d : k ≃ₐ[K₁] k, ∃ r : T ≃+* T, (∀ c : k, r (algebraMap k T c) = algebraMap k T (d c)) ∧
      ∀ x ∈ (S : Set Z), r (x : T) = x) :
    ZarhinThetaJacobians.Kf (k := k) K₁ (Subfield.closure (Set.range (ZarhinThetaJacobians.cK (K := K₁) (k := k) : K₁ → Z) ∪ (S : Set Z))) := by
  refine ⟨⟨fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩), S, rfl⟩, ?_, ?_⟩
  · apply top_unique
    rw [← hS]
    apply Subfield.closure_mono
    apply Set.union_subset_union_right
    intro x hx
    exact Subfield.subset_closure (Or.inr hx)
  · intro d
    obtain ⟨r, hr, hrS⟩ := hl d
    obtain ⟨s, hs1, hs2⟩ := exists_kAut_restricting_of_fixes_generators Z (S : Set Z) hS r d.toRingEquiv (fun c => hr c) hrS
    refine ⟨s, aut_fixes_closure_generators Z (S : Set Z) d s hs2 ?_, hs2⟩
    intro x hx
    apply Subtype.ext
    rw [hs1]
    exact hrS x hx

theorem automorphism_restriction_of_generators {K₁ k T : Type} [Field K₁] [Field k] [Field T] [Algebra K₁ k] [Algebra k T]
    (Z : IntermediateField k T) (S : Finset Z)
    (hS : Subfield.closure (Set.range (algebraMap k Z) ∪ (S : Set Z)) = ⊤) (σ : k ≃ₐ[K₁] k) (s : ConstantPreservingAut₃ k Z)
    (hs : ZarhinThetaJacobians.FixesSubfieldActsOnConstants (Subfield.closure (Set.range (ZarhinThetaJacobians.cK (K := K₁) (k := k) : K₁ → Z) ∪ (S : Set Z))) σ s)
    (r : T ≃+* T) (hr : ∀ c : k, r (algebraMap k T c) = algebraMap k T (σ c))
    (hrS : ∀ x ∈ (S : Set Z), r (x : T) = x) : ∀ z : Z, ((s.σ z : Z) : T) = r z := by
  intro z
  refine ringHom_eq_of_eq_on_generators Z (S : Set Z) hS (Z.val.toRingHom.comp s.σ.toRingHom)
    (r.toRingHom.comp Z.val.toRingHom) (fun c => ?_) (fun x hx => ?_) z
  · show ((s.σ (algebraMap k Z c) : Z) : T) = r (algebraMap k T c)
    rw [hs.2 c, hr]; rfl
  · show ((s.σ x : Z) : T) = r (x : T)
    rw [hs.1 x (Subfield.subset_closure (Or.inr hx)), hrS x hx]

theorem towerPairFourthStep_of : TowerPairFourthStep := by
  classical
  intro p l _ _ K _ _ k _ _ _ _ _ 𝒯 hOK Z Z' hZ hZ' J J'
  obtain ⟨S, hS⟩ := exists_finset_closure_eq_top Z hZ.1
  obtain ⟨S', hS'⟩ := exists_finset_closure_eq_top Z' hZ'.1
  choose Jy hJy using hOK.2.2.1
  let Y : Finset 𝒯.T' := J' ∪ S'.image Subtype.val
  let JJ : Finset 𝒯.T := J ∪ S.image Subtype.val ∪ Y.biUnion Jy
  obtain ⟨K₁, hK₁, h5⟩ := (hOK.1.2 JJ).2.2.2.2
  have hc := hOK.1.1
  have hc' := hOK.2.1.1
  have key : ∀ σ : k ≃ₐ[K₁] k, ∃ g : 𝒯.Pg, (∀ c : k, 𝒯.d g c = σ c) ∧ (∀ x ∈ J, 𝒯.ρ g x = x) ∧
      (∀ x ∈ (S : Set Z), 𝒯.ρ g (x : 𝒯.T) = x) ∧ (∀ y ∈ J', 𝒯.ρ' g y = y) ∧
      ∀ y ∈ (S' : Set Z'), 𝒯.ρ' g (y : 𝒯.T') = y := by
    intro σ
    obtain ⟨g, hg, hgJ⟩ := h5 (σ.restrictScalars K) (fun c hc => σ.commutes ⟨c, hc⟩)
    have hY : ∀ y ∈ Y, 𝒯.ρ' g y = y := by
      intro y hy
      apply hJy y g
      intro x hx
      apply hgJ
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, hx⟩)
    refine ⟨g, fun c => by rw [hg]; rfl, fun x hx => hgJ x (by simp [JJ, hx]), fun x hx => ?_,
      fun y hy => hY y (Finset.mem_union_left _ hy), fun y hy => hY y ?_⟩
    · apply hgJ
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  refine ⟨K₁, hK₁, Subfield.closure (Set.range (ZarhinThetaJacobians.cK (K := K₁) (k := k) : K₁ → Z) ∪ (S : Set Z)),
    Subfield.closure (Set.range (ZarhinThetaJacobians.cK (K := K₁) (k := k) : K₁ → Z') ∪ (S' : Set Z')), ?_, ?_, ?_⟩
  · exact fieldOfDefinition_of_aut_extension Z S hS fun d => by
      obtain ⟨g, hg, -, hgS, -, -⟩ := key d
      exact ⟨𝒯.ρ g, fun c => by rw [hc, hg], hgS⟩
  · exact fieldOfDefinition_of_aut_extension Z' S' hS' fun d => by
      obtain ⟨g, hg, -, -, -, hgS'⟩ := key d
      exact ⟨𝒯.ρ' g, fun c => by rw [hc', hg], hgS'⟩
  · intro σ s s' hs hs'
    obtain ⟨g, hg, hJ, hgS, hJ', hgS'⟩ := key σ
    exact ⟨g, automorphism_restriction_of_generators Z S hS σ s hs (𝒯.ρ g) (fun c => by rw [hc, hg]) hgS,
      automorphism_restriction_of_generators Z' S' hS' σ s' hs' (𝒯.ρ' g) (fun c => by rw [hc', hg]) hgS', hJ, hJ'⟩

end PadicSections.G.Mv
