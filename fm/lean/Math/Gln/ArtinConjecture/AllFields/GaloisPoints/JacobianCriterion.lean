import Gln.ArtinConjecture.AllFields.GaloisPoints.DimensionByDerivations
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.JacobianCriterion.Jacobian
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {I : Ideal R} {d : ℕ} {z : Point R}

theorem IsCut.sup (s : Finset R) (h : IsCut p I (d + s.card)) : IsCut p (I ⊔ .span s) d := by
  classical
  obtain ⟨a, π, t, hπ, ht, hle⟩ := h
  choose g hg using hπ
  refine ⟨a, π, t ∪ s.image g, fun r => ⟨g r, hg r⟩, ?_, ?_⟩
  · have e : Ideal.map π (Ideal.span (s.image g : Set _)) = Ideal.span (s : Set R) := by
      rw [Ideal.map_span, Finset.coe_image, ← Set.image_comp]
      congr 1
      exact (Set.image_congr fun r _ => hg r).trans (Set.image_id _)
    rw [Finset.coe_union, Ideal.span_union, ← ht, ← e]
    conv_lhs => rw [← Ideal.map_comap_of_surjective π (fun r => ⟨g r, hg r⟩) I, ← Ideal.map_sup]
    rw [Ideal.comap_map_of_surjective π (fun r => ⟨g r, hg r⟩)]
    exact sup_eq_left.2 ((Ideal.comap_mono bot_le).trans le_sup_left)
  · have := Finset.card_union_le t (s.image g)
    have := Finset.card_image_le (s := s) (f := g)
    omega

variable (h : IsCut p I d) (hI : I ≤ z.ker) (hp : (p : R) ∈ z.ker)
include h hI hp
theorem IsCut.le_tangentDim : d ≤ z.tangentDim I := by
  obtain ⟨a, π, n, s, hπ, hk, hle⟩ := ArtinAllFieldsProofs.YSmooth.cut_data h
  exact ArtinAllFieldsProofs.YSmooth.le_tangentDim hπ hk hI hp hle

variable (hs : z.tangentDim I ≤ d)
include hs
theorem IsCut.exists_lift {B : Type} [CommRing B] (hB : IsNilpotent (p : B)) {N : Ideal B} (hN : IsNilpotent N)
    (f : R →+* B ⧸ N) (h0 : I ≤ RingHom.ker f) (hu : ∀ a ∉ z.ker, IsUnit (f a)) :
    ∃ g : R →+* B, I ≤ RingHom.ker g ∧ (Ideal.Quotient.mk N).comp g = f := by
  obtain ⟨a, π, n, s, hπ, hk, hle⟩ := ArtinAllFieldsProofs.YSmooth.cut_data h
  obtain ⟨σ, hσ⟩ := ArtinAllFieldsProofs.YSmooth.exists_unit_minor hπ hk hI hp hle hs
  exact ArtinAllFieldsProofs.YSmooth.exists_lift hπ hk hσ hB hN f h0 hu
theorem IsCut.span_fields : Der z.f I ≤ .span z.k
    ((fun ξ a => Ideal.Quotient.lift I z.f hI (ξ a)) '' (Der (Ideal.Quotient.mk I) I : Set (R → R ⧸ I))) := by
  obtain ⟨a, π, n, s, hπ, hk, hle⟩ := ArtinAllFieldsProofs.YSmooth.cut_data h
  obtain ⟨σ, hσ⟩ := ArtinAllFieldsProofs.YSmooth.exists_unit_minor hπ hk hI hp hle hs
  exact ArtinAllFieldsProofs.YSmooth.span_fields hπ hk hI hp hσ
theorem IsCut.regular : IsRegularLocalRing
    (Localization.AtPrime z.ker ⧸ (I ⊔ .span {(p : R)}).map (algebraMap R (Localization.AtPrime z.ker))) := by
  obtain ⟨a, π, n, s, hπ, hk, hle⟩ := ArtinAllFieldsProofs.YSmooth.cut_data h
  obtain ⟨σ, hσ⟩ := ArtinAllFieldsProofs.YSmooth.exists_unit_minor hπ hk hI hp hle hs
  exact ArtinAllFieldsProofs.YSmooth.regular hπ hk hI hp hσ

end ArtinAllFields.Gal
