import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section P
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_value_of_deg_one (V : HPlace k F) (hd : V.deg = 1) {a : F} (ha : a ∈ V.1) : ∃ c : k, Val V a c := by
  set p := (V.max).comap V.ring.subtype
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hnz : (Submodule.Quotient.mk (⟨1, h1⟩ : V.ring) : V.ring ⧸ p) ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    show ¬ V.1.valuation 1 < 1
    rw [map_one]; exact lt_irrefl _
  have hd' : Module.finrank k (V.ring ⧸ p) = 1 := hd
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).mp hd' (Submodule.Quotient.mk (⟨a, ha⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have : V.1.valuation (c • (1 : F) - a) < 1 := hc
  rw [Algebra.smul_def, mul_one, ← Valuation.map_neg, neg_sub] at this
  exact this

end P

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem not_over_of_not_isPlaceInDisc (X : ModelInDiscsAtInfinity M τ C) (Q : HPlace Ω F) (hQ : ¬ IsPlaceInDisc X Q) (j : Fin (r + 1)) : ¬ M.PlaceReducesTo₂ Q (X.w j) := by
  intro h
  obtain ⟨c, hc, rfl⟩ := exists_eq_discPlace_of_over X j Q h
  exact hQ ⟨j, c, hc, rfl⟩

theorem expansion_mem_A_iff_regular_off_discs (X : ModelInDiscsAtInfinity M τ C) (a : F) : X.ex a ∈ C.A ↔ ∀ Q, ¬ IsPlaceInDisc X Q → a ∈ Q.1 := by
  rw [(X.xp.2.2 a).1]
  constructor
  · intro h Q hQ
    by_contra hn
    obtain ⟨j, hj⟩ := h Q hn
    exact not_over_of_not_isPlaceInDisc X Q hQ j hj
  · intro h P hP
    by_contra hn
    push Not at hn
    have : ¬ IsPlaceInDisc X P := by
      rintro ⟨j, z, hz, rfl⟩
      exact hn j (((X.pt j z hz).1 _).1 rfl).1
    exact hP (h P this)

theorem isPlaceInDisc_centre_zero (X : ModelInDiscsAtInfinity M τ C) : IsPlaceInDisc X (X.Q 0 0) := ⟨0, 0, by simp, rfl⟩

end PadicSections.G.LocalCurveModels.Q.DeL
