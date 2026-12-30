import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]

theorem goodRed_res_eq_zero_iff_of_ring_eq {Fb1 Fb2 : Type} [Field Fb1] [Field Fb2] [Algebra (IsLocalRing.ResidueField O) Fb1]
    [Algebra (IsLocalRing.ResidueField O) Fb2] (G1 : GoodRed E O F Fb1) (G2 : GoodRed E O F Fb2)
    (hA : G1.A = G2.A) (a : F) (h1 : a ∈ G1.A) (h2 : a ∈ G2.A) :
    G1.res ⟨a, h1⟩ = 0 ↔ G2.res ⟨a, h2⟩ = 0 := by
  rw [G1.res_eq_zero, G2.res_eq_zero]
  by_cases ha : a = 0
  · simp [ha]
  have hmem : ∀ x, x ∈ G1.A ↔ x ∈ G2.A := fun x => by rw [hA]
  rw [valuation_lt_one_iff_inv_notMem₄ _ _ ha, valuation_lt_one_iff_inv_notMem₄ _ _ ha, hmem]

theorem exists_algEquiv_red_eq_of_ring_eq {Fb1 Fb2 : Type} [Field Fb1] [Field Fb2]
    [Algebra (IsLocalRing.ResidueField O) Fb1] [Algebra (IsLocalRing.ResidueField O) Fb2]
    (G1 : GoodRed E O F Fb1) (G2 : GoodRed E O F Fb2) (hA : G1.A = G2.A) :
    ∃ θ : Fb1 ≃ₐ[IsLocalRing.ResidueField O] Fb2, ∀ a ∈ G1.A, θ (G1.red a) = G2.red a := by
  have hmem : ∀ x, x ∈ G1.A ↔ x ∈ G2.A := fun x => by rw [hA]
  let f2 : G1.A →+* Fb2 := G2.res.comp (ValuationSubring.inclusion _ _ hA.le)
  have hf2 : Function.Surjective f2 := by
    intro x
    obtain ⟨b, hb⟩ := G2.res_surj x
    exact ⟨⟨b.1, (hmem _).2 b.2⟩, hb⟩
  have hker : RingHom.ker G1.res = RingHom.ker f2 := by
    ext a
    rw [RingHom.mem_ker, RingHom.mem_ker, goodRed_res_eq_zero_iff_of_ring_eq G1 G2 hA a.1 a.2 ((hmem _).1 a.2)]
    rfl
  let θ0 : Fb1 ≃+* Fb2 :=
    ((RingHom.quotientKerEquivOfSurjective G1.res_surj).symm.trans (Ideal.quotEquivOfEq hker)).trans
      (RingHom.quotientKerEquivOfSurjective hf2)
  have hθ0 : ∀ a : G1.A, θ0 (G1.res a) = f2 a := by
    intro a
    have : (RingHom.quotientKerEquivOfSurjective G1.res_surj).symm (G1.res a) =
        Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [θ0, RingEquiv.trans_apply, this, Ideal.quotEquivOfEq_mk]
    rfl
  have hcomm : ∀ r : IsLocalRing.ResidueField O,
      θ0 (algebraMap _ Fb1 r) = algebraMap _ Fb2 r := by
    intro r
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    have h1 := G1.res_const c c.2
    have h2 := G2.res_const c c.2
    rw [show (⟨(c : E), c.2⟩ : O) = c from rfl] at h1 h2
    rw [← h1, hθ0, ← h2]
    rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := θ0) hcomm, fun a ha => ?_⟩
  rw [Defs_red_mem G1 ha, Defs_red_mem G2 ((hmem _).1 ha)]
  exact hθ0 ⟨a, ha⟩


def PlaceComapAlgEquiv₂ {k Fb1 Fb2 : Type} [Field k] [Field Fb1] [Field Fb2] [Algebra k Fb1]
    [Algebra k Fb2] (θ : Fb1 ≃ₐ[k] Fb2) (W : HPlace k Fb2) : HPlace k Fb1 :=
  ⟨W.1.comap (θ : Fb1 →+* Fb2), fun c => by
      rw [ValuationSubring.mem_comap]
      change θ (algebraMap k Fb1 c) ∈ W.1
      rw [θ.commutes]; exact W.2.1 c,
    fun h => W.2.2 (eq_top_iff.2 fun y _ => by
      have : θ.symm y ∈ W.1.comap (θ : Fb1 →+* Fb2) := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      change θ (θ.symm y) ∈ W.1 at this
      rwa [AlgEquiv.apply_symm_apply] at this)⟩

theorem redAt_iff_redAt_placeComapAlgEquiv {Fb1 Fb2 : Type} [Field Fb1] [Field Fb2]
    [Algebra (IsLocalRing.ResidueField O) Fb1] [Algebra (IsLocalRing.ResidueField O) Fb2]
    (G1 : GoodRed E O F Fb1) (G2 : GoodRed E O F Fb2) (hA : G1.A = G2.A)
    (θ : Fb1 ≃ₐ[IsLocalRing.ResidueField O] Fb2) (hθ : ∀ a ∈ G1.A, θ (G1.red a) = G2.red a)
    (P : HPlace E F) (W : HPlace (IsLocalRing.ResidueField O) Fb2) :
    G2.RedAt P W ↔ G1.RedAt P (PlaceComapAlgEquiv₂ θ W) := by
  have hmem : ∀ x, x ∈ G1.A ↔ x ∈ G2.A := fun x => by rw [hA]
  constructor
  · rintro ⟨f, hf, hreg, hW⟩
    refine ⟨f, (hmem f).2 hf, hreg, fun h => hW ?_⟩
    change θ (G1.red f) ∈ W.1 at h
    rwa [hθ f ((hmem f).2 hf)] at h
  · rintro ⟨f, hf, hreg, hW⟩
    refine ⟨f, (hmem f).1 hf, hreg, fun h => hW ?_⟩
    change θ (G1.red f) ∈ W.1
    rwa [hθ f hf]

theorem residue_algEquiv_algebraMap_of_red_compat {Fb Fb1 Fb2 : Type} [Field Fb] [Field Fb1] [Field Fb2]
    [Algebra (IsLocalRing.ResidueField O) Fb] [Algebra Fb Fb1] [Algebra Fb Fb2]
    [Algebra (IsLocalRing.ResidueField O) Fb1] [Algebra (IsLocalRing.ResidueField O) Fb2]
    {F' : Type} [Field F'] [Algebra E F'] [Algebra F F']
    (G : GoodRed E O F Fb) (G1 : GoodRed E O F' Fb1) (G2 : GoodRed E O F' Fb2)
    (θ : Fb1 ≃ₐ[IsLocalRing.ResidueField O] Fb2) (hθ : ∀ a ∈ G1.A, θ (G1.red a) = G2.red a)
    (hc1 : G1.A.comap (algebraMap F F') = G.A)
    (hr1 : ∀ a : F, a ∈ G.A → G1.red (algebraMap F F' a) = algebraMap Fb Fb1 (G.red a))
    (hr2 : ∀ a : F, a ∈ G.A → G2.red (algebraMap F F' a) = algebraMap Fb Fb2 (G.red a))
    (b : Fb) : θ (algebraMap Fb Fb1 b) = algebraMap Fb Fb2 b := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := G.res_surj b
  have ha1 : algebraMap F F' a ∈ G1.A := by
    rw [← hc1] at ha; exact ha
  rw [← Defs_red_mem G ha, ← hr1 a ha, hθ _ ha1, hr2 a ha]


theorem redSet_eq_placesOverSet_of_algEquiv {Fb Fb1 Fb2 : Type} [Field Fb] [Field Fb1] [Field Fb2]
    [Algebra (IsLocalRing.ResidueField O) Fb] [Algebra Fb Fb1] [Algebra Fb Fb2]
    [Algebra (IsLocalRing.ResidueField O) Fb1] [Algebra (IsLocalRing.ResidueField O) Fb2]
    {F' : Type} [Field F'] [Algebra E F'] {S : Set (HPlace E F)} {T : Set (HPlace E F')}
    (R : GoodReductionWithPlaces E O F Fb S) (R1 : GoodReductionWithPlaces E O F' Fb1 T) (R2 : GoodReductionWithPlaces E O F' Fb2 T)
    (hA : R1.Gr.A = R2.Gr.A) (θ : Fb1 ≃ₐ[IsLocalRing.ResidueField O] Fb2)
    (hθ : ∀ a ∈ R1.Gr.A, θ (R1.Gr.red a) = R2.Gr.red a)
    (halg : ∀ b : Fb, θ (algebraMap Fb Fb1 b) = algebraMap Fb Fb2 b)
    (h1 : R1.redSet = PlacesOverSet R.redSet) : R2.redSet = PlacesOverSet R.redSet := by
  have hring : (θ : Fb1 →+* Fb2).comp (algebraMap Fb Fb1) = algebraMap Fb Fb2 :=
    RingHom.ext halg
  ext W2
  have e1 : W2 ∈ R2.redSet ↔ PlaceComapAlgEquiv₂ θ W2 ∈ R1.redSet := by
    simp only [GoodReductionWithPlaces.redSet, Set.mem_ofPred_eq]
    exact exists_congr fun P => and_congr_right fun _ =>
      redAt_iff_redAt_placeComapAlgEquiv R1.Gr R2.Gr hA θ hθ P W2
  rw [e1, h1]
  simp only [PlacesOverSet, Set.mem_ofPred_eq]
  refine exists_congr fun W => and_congr_right fun _ => ?_
  change (W2.1.comap (θ : Fb1 →+* Fb2)).comap (algebraMap Fb Fb1) = W.1 ↔ _
  rw [ValuationSubring.comap_comap, hring]

end G
end PadicSections
