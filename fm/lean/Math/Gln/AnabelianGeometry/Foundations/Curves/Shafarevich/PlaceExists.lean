import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions

namespace PadicSections.G.PlaceOfTranscendental
open _root_.PadicSections.B

theorem nonempty_place_of_transcendental {k M : Type} [Field k] [Field M] [Algebra k M] {s : M} (hs : Transcendental k s) :
    Nonempty (HPlace k M) := by
  classical
  let R : Subring M := (Algebra.adjoin k ({s} : Set M)).toSubring
  have hsR : s ∈ R := Algebra.subset_adjoin rfl
  let I : Ideal R := Ideal.span {⟨s, hsR⟩}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 h1
    have hqm : (q : M) ∈ Algebra.adjoin k ({s} : Set M) := q.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hqm
    obtain ⟨p, hp⟩ := hqm
    have hqs : (q : M) * s = 1 := by
      have := congrArg Subtype.val hq
      simpa using this
    apply hs
    refine ⟨p * Polynomial.X - 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun r => Polynomial.coeff r 0) h0
      simp at this
    · simp only [map_sub, map_mul, Polynomial.aeval_X, map_one]
      have hp' : Polynomial.aeval s p = (q : M) := hp
      rw [hp', hqs, sub_self]
  obtain ⟨V, hRV, hnu⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨⟨V, fun c => hRV (Subalgebra.algebraMap_mem _ c), ?_⟩⟩
  intro hV
  have hsn : s ∈ V.nonunits := hnu ⟨⟨s, hsR⟩, Ideal.subset_span rfl, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  have hinv : s⁻¹ ∈ V := hV ▸ ValuationSubring.mem_top s⁻¹
  rw [ValuationSubring.mem_nonunits_iff] at hsn
  have h2 : V.valuation s⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 hinv
  rw [map_inv₀] at h2
  have h3 : (1 : _) ≤ V.valuation s := by
    have hne : V.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2
  exact absurd hsn (not_lt.2 h3)

end PadicSections.G.PlaceOfTranscendental
