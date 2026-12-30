import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

open Classical

namespace PadicSections.G.AlgebraicOfFixed

open PadicSections.G.ThetaVarieties IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem pow_mem_of_fix (p : ℕ) [CharP K p] (hp : p.Prime)
    (hC4 : ∀ (L : IntermediateField K Ω) (a : Ω),
      (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) → IsSeparable L a → a ∈ L)
    (L : IntermediateField K Ω) (a : Ω) (ha : IsAlgebraic L a)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) : ∃ n : ℕ, a ^ p ^ n ∈ L := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hirr : Irreducible (minpoly L a) := minpoly.irreducible ha.isIntegral
  obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible p hirr hp.ne_zero
  refine ⟨n, hC4 L _ (fun σ hσ => by rw [map_pow, hfix σ hσ]) ?_⟩
  have h0 : Polynomial.aeval (a ^ p ^ n) g = 0 := by
    have := minpoly.aeval L a
    rw [← hgf, Polynomial.expand_aeval] at this
    exact this
  exact hg.of_dvd (minpoly.dvd L _ h0)


theorem alg_of_fix {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    [IsAlgClosed Ω]
    (hC2 : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L ∧
      ∀ a : Ω, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) → a ∈ L)
    (E : IntermediateField k Ω) (hE : (⊤ : IntermediateField k E).FG) (a : Ω)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ E, σ c = c) → σ a = a) :
    IsAlgebraic (E.restrictScalars K) a := by
  obtain ⟨S, hS⟩ := hE
  set s : Set Ω := E.val '' (S : Set E) with hs_def
  have hs : s.Finite := (Finset.finite_toSet S).image _
  have hsE : s ⊆ E := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hF : Algebra.trdeg K (adjoin K s) < Cardinal.aleph0 := by
    have : Algebra.EssFiniteType K (adjoin K s) :=
      (IntermediateField.essFiniteType_iff).2 (fg_adjoin_of_finite hs)
    exact trdeg_lt_aleph0 K (adjoin K s)
  obtain ⟨L, hL, hFL, halg⟩ := PadicSections.G.TranscendenceDegreeOfClosure.part_c (adjoin K s) (adjoin K s) hF hF
  have hk := (hC2 L hL).1
  let Lk : IntermediateField k Ω := Subfield.toIntermediateField L.toSubfield (fun c => by
    apply hk
    exact ⟨c, rfl⟩)
  have hsL : s ⊆ Lk := fun x hx =>
    (le_sup_left : adjoin K s ≤ adjoin K s ⊔ adjoin K s).trans hFL (subset_adjoin K s hx)
  have hEL : ∀ e ∈ E, e ∈ L := by
    intro e he
    have h1 : (⟨e, he⟩ : E) ∈ adjoin k (S : Set E) := by rw [hS]; trivial
    have h2 : e ∈ (adjoin k (S : Set E)).map E.val := (mem_map _).2 ⟨_, h1, rfl⟩
    rw [adjoin_map] at h2
    exact (adjoin_le_iff.2 hsL) h2
  have ha : a ∈ L := (hC2 L hL).2 a (fun σ hσ => hfix σ (fun c hc => hσ c (hEL c hc)))
  have hFE : adjoin K s ⊔ adjoin K s ≤ E.restrictScalars K := by
    rw [sup_idem]
    exact adjoin_le_iff.2 hsE
  exact PadicSections.G.TranscendenceDegreeOfClosure.alg_mono hFE (halg a ha)

end PadicSections.G.AlgebraicOfFixed
