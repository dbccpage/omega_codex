import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.Cv
open Polynomial
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G]

theorem uniq_cont [Finite G] {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (hS : Setup ρ x D)
    {B : Set ℂ} {s s' : ℂ → (R →ₐ[ℂ] ℂ)} {u0 : ℂ} (hB : IsPreconnected B) (hD : ∀ u ∈ B, u ∉ D)
    (hs : ∀ u ∈ B, s u x = u) (hs' : ∀ u ∈ B, s' u x = u)
    (cs : ∀ f : R, ContinuousOn (fun u => s u f) B) (cs' : ∀ f : R, ContinuousOn (fun u => s' u f) B)
    (h0 : u0 ∈ B) (he : s u0 = s' u0) : ∀ u ∈ B, s u = s' u := by
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.1 hB
  have hcl : ∀ g : G, IsClosed {u : B | ∀ f : R, s' u f = s u (ρ g f)} := by
    intro g
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_eq (cs' f).domRestrict (cs (ρ g f)).domRestrict
  have hrel : ∀ u : B, ∃! g : G, Rel ρ g (s u) (s' u) := fun u =>
    hS.trans _ _ (by rw [hs u u.2, hs' u u.2]) (by rw [hs u u.2]; exact hD u u.2)
  have hcompl : {u : B | ∀ f : R, s' u f = s u (ρ 1 f)}ᶜ =
      ⋃ g : {g : G // g ≠ 1}, {u : B | ∀ f : R, s' u f = s u (ρ g.1 f)} := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hu
      obtain ⟨g, hg, -⟩ := hrel u
      refine ⟨⟨g, ?_⟩, hg⟩
      rintro rfl
      exact hu hg
    · rintro ⟨⟨g, hg1⟩, hg⟩ h1
      exact hg1 ((hrel u).unique hg h1)
  have hclo : IsClopen {u : B | ∀ f : R, s' u f = s u (ρ 1 f)} := by
    refine ⟨hcl 1, ?_⟩
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun g => hcl g.1
  have hne : ({u : B | ∀ f : R, s' u f = s u (ρ 1 f)} : Set B).Nonempty :=
    ⟨⟨u0, h0⟩, fun f => by simp [he]⟩
  have huniv := hclo.eq_univ hne
  intro u hu
  have hmem : (⟨u, hu⟩ : B) ∈ {u : B | ∀ f : R, s' u f = s u (ρ 1 f)} := by rw [huniv]; trivial
  ext f
  have := hmem f
  simp only [map_one, AlgEquiv.one_apply] at this
  exact this.symm

theorem section_unique_on_preconnected : Uniq_Cut := by
  intro R _ _ G _ _ ρ x D hS B s s' u0 hB hD hs hs' h0 he
  exact uniq_cont hS hB hD hs.1 hs'.1 (fun f => (hs.2 f).continuousOn) (fun f => (hs'.2 f).continuousOn) h0 he

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.Cv
