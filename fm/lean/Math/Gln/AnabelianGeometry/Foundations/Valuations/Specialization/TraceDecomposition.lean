import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.PolynomialCongruence
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.PurelyInseparableInvariants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SpecializationOpenStabilizer
open GenericValuationFilter LocalSystemEquidistribution
theorem stab_open {K M : Type} [Field K] [Field M] [Algebra K M] [Algebra.IsAlgebraic K M] (x : M) : IsOpen {g : M ≃ₐ[K] M | g x = x} :=
  stabilizer_isOpen_of_isIntegral x
theorem nrm {C M : Type} [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Field M] (ι : C →+* M) (hι : Function.Injective ι) (p q : C)
    (h : ∀ V : ValuationSubring M, (∀ t, ι t ∈ V) → ι p / ι q ∈ V) : ∃ t, ι t = ι p / ι q := by
  letI := ι.toAlgebra
  have h1 : IsIntegral ι.range (ι p / ι q) := int_of _ _ fun V hV => h V fun c => hV ⟨c, rfl⟩
  have h2 : IsIntegral C (ι p / ι q) := by
    obtain ⟨P, hP, hy⟩ := h1
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := ι.rangeRestrict) (Polynomial.map_surjective _ ι.rangeRestrict_surjective P) hP
    exact ⟨Q, hQm, by rw [← hQ, Polynomial.eval₂_map] at hy; exact hy⟩
  let f : FractionRing C →ₐ[C] M := IsFractionRing.liftAlgHom (g := Algebra.ofId C M) hι
  have e : f (algebraMap C _ p / algebraMap C _ q) = ι p / ι q := by rw [map_div₀, f.commutes, f.commutes]; rfl
  rw [← e, isIntegral_algHom_iff f f.injective] at h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact ⟨t, by rw [← e, ← ht, f.commutes]; rfl⟩
theorem tr0 {F M Ω : Type} [Field F] [Field M] [Field Ω] [Algebra F M] [Algebra.IsAlgebraic F M] [CompactSpace (M ≃ₐ[F] M)] (e : Ω →+* M)
    (hst : ∀ (g : M ≃ₐ[F] M) c, ∃ c', g (e c) = e c') (s : Finset (Ω)) : ∃ (n : ℕ) (α la : Fin n → Ω) (κ : Type) (_ : Fintype κ) (σ : κ → (M ≃ₐ[F] M)), ∀ v : M,
    (∀ g : (M ≃ₐ[F] M), (∀ c ∈ s, g (e c) = e c) → g v = v) → v = ∑ i, e (α i) * ∑ q, σ q (e (la i) * v) ∧
      ∀ i (g : (M ≃ₐ[F] M)), g (∑ q, σ q (e (la i) * v)) = ∑ q, σ q (e (la i) * v) := by
  letI := e.toAlgebra
  let H : Subgroup ((M ≃ₐ[F] M)) := ⨅ c ∈ s, MulAction.stabilizer ((M ≃ₐ[F] M)) (e c)
  have hH : ∀ g, g ∈ H ↔ ∀ c ∈ s, g (e c) = e c := fun g => by simp [H, Subgroup.mem_iInf]
  have ho : IsOpen (H : Set ((M ≃ₐ[F] M))) := by
    have : (H : Set ((M ≃ₐ[F] M))) = ⋂ c ∈ s, {g | g (e c) = e c} := by ext g; simp [hH]
    rw [this]; exact isOpen_biInter_finset fun c _ => stab_open _
  have := H.quotient_finite_of_isOpen ho
  letI := Fintype.ofFinite ((M ≃ₐ[F] M) ⧸ H)
  obtain ⟨n, α, la, h⟩ := SpecializationDescent.desc (Ω := Ω) (M := M) H hst fun g hg => by
    rw [hH] at hg; push Not at hg
    obtain ⟨c, hc, hg⟩ := hg
    exact ⟨c, fun h hh => (hH h).1 hh c hc, hg⟩
  refine ⟨n, α, la, (M ≃ₐ[F] M) ⧸ H, inferInstance, fun q => q.out, fun v hv => ?_⟩
  have := h v fun g hg => hv g ((hH g).1 hg)
  simp only [AlgEquiv.smul_def, RingHom.algebraMap_toAlgebra] at this
  exact this
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
theorem inj : Function.Injective (algebraMap A (FractionFieldClosure A)) := by
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) (FractionFieldClosure A)]
  exact (algebraMap (FractionRing A) (FractionFieldClosure A)).injective.comp (IsFractionRing.injective A _)
theorem galois_apply_algebraMap (g : FractionFieldGaloisGroup B) (y : B) : g (algebraMap B (FractionFieldClosure B) y) = algebraMap B (FractionFieldClosure B) y := by
  rw [IsScalarTower.algebraMap_apply B (FractionRing B) (FractionFieldClosure B)]; exact g.commutes _
theorem isAlgebraic_fractionField_closure : Algebra.IsAlgebraic A (FractionFieldClosure A) := by
  have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  exact Algebra.IsAlgebraic.trans A (FractionRing A) (FractionFieldClosure A)
theorem ab_mem {O : ValuationSubring (FractionFieldClosure A)} (h : ∀ x : A, algebraMap A (FractionFieldClosure A) x ∈ O) {y : FractionFieldClosure A} (hy : IsIntegral A y) : y ∈ O := by
  obtain ⟨P, hP, e⟩ := hy
  refine ValConjDet.mem_of_int O.toSubring O le_rfl ⟨P.map ((algebraMap A (FractionFieldClosure A)).codRestrict O.toSubring h), hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]; exact e
theorem centred_of_centred_mul {a a' : A} {O : ValuationSubring (FractionFieldClosure A)} (h : IsValuationCenteredAtZeroLocus (a * a') O) : IsValuationCenteredAtZeroLocus a O ∧ IsValuationCenteredAtZeroLocus a' O := by
  have h1 := (O.valuation_le_one_iff _).2 (h.1 a)
  have h2 := (O.valuation_le_one_iff _).2 (h.1 a')
  have h3 := h.2
  rw [map_mul, map_mul] at h3
  exact ⟨⟨h.1, le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)⟩, h.1, le_antisymm h2 (h3 ▸ mul_le_of_le_one_left' h1)⟩
theorem exists_ne_zero_mem_of_centred (c : FractionFieldClosure A) : ∃ a : A, a ≠ 0 ∧ ∀ O, IsValuationCenteredAtZeroLocus a O → c ∈ O := by
  obtain ⟨d, hd, h⟩ := (isAlgebraic_fractionField_closure.1 c).exists_integral_multiple
  refine ⟨d, hd, fun O hO => ?_⟩
  have := (O.valuation_le_one_iff _).2 (ab_mem hO.1 h)
  rwa [Algebra.smul_def, map_mul, hO.2, one_mul, O.valuation_le_one_iff] at this
theorem exists_ne_zero_centred_of_eventually {p : ValuationSubring (FractionFieldClosure A) → Prop} (h : ∀ᶠ O in gen (FractionFieldClosure A), p O) : ∃ a : A, a ≠ 0 ∧ ∀ O, IsValuationCenteredAtZeroLocus a O → p O := by
  obtain ⟨C, h0, h⟩ := h
  suffices ∃ a : A, a ≠ 0 ∧ ∀ O, IsValuationCenteredAtZeroLocus a O → ∀ c ∈ C, c ∈ O ∧ c⁻¹ ∈ O by
    obtain ⟨a, ha, h'⟩ := this
    refine ⟨a, ha, fun O hO => h O fun c hc => (SpecializationValuationComparison.eq_iff _ _).2 ⟨(h' O hO c hc).1, ?_⟩⟩
    rw [SpecializationValuationComparison.lt_iff]; rintro (rfl | h); exacts [h0 hc, h (h' O hO c hc).2]
  clear h h0
  induction C using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert c C _ ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨d, hd, h1⟩ := exists_ne_zero_mem_of_centred c
    obtain ⟨d', hd', h2⟩ := exists_ne_zero_mem_of_centred c⁻¹
    refine ⟨a * (d * d'), by simp [*], fun O hO => (Finset.forall_mem_insert _ _ _).2 ⟨⟨h1 O (centred_of_centred_mul (centred_of_centred_mul hO).2).1, h2 O (centred_of_centred_mul (centred_of_centred_mul hO).2).2⟩, h O (centred_of_centred_mul hO).1⟩⟩
variable (e : FractionFieldClosure A →+* FractionFieldClosure B) (he : ∀ (g : FractionFieldGaloisGroup B) (x : A), g (e (algebraMap A _ x)) = e (algebraMap A _ x))
include he
theorem galois_fixes_fractionRing_image (g : FractionFieldGaloisGroup B) (k : FractionRing A) : g (e (algebraMap _ _ k)) = e (algebraMap _ _ k) := by
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := A) k
  simp only [map_div₀, ← IsScalarTower.algebraMap_apply, he]
theorem stable (g : FractionFieldGaloisGroup B) (c : FractionFieldClosure A) : ∃ c', g (e c) = e c' := by
  obtain ⟨c', h⟩ := const_of e (g (e c)) fun V hV => by
    have h1 : ∀ k : FractionRing A, algebraMap _ (FractionFieldClosure A) k ∈ (V.comap ((g : FractionFieldClosure B →+* FractionFieldClosure B).comp e)) := fun k => by
      change g (e _) ∈ V; rw [galois_fixes_fractionRing_image e he]; exact hV _
    obtain ⟨P, hP, e'⟩ := Algebra.IsIntegral.isIntegral (R := FractionRing A) c
    refine ValConjDet.mem_of_int _ (V.comap ((g : FractionFieldClosure B →+* FractionFieldClosure B).comp e)) le_rfl ⟨P.map ((algebraMap _ (FractionFieldClosure A)).codRestrict _ h1), hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact e'
  exact ⟨c', h.symm⟩
theorem tr (s : Finset (FractionFieldClosure A)) : ∃ (n : ℕ) (α la : Fin n → FractionFieldClosure A) (κ : Type) (_ : Fintype κ) (σ : κ → FractionFieldGaloisGroup B), ∀ v : FractionFieldClosure B,
    (∀ g : FractionFieldGaloisGroup B, (∀ c ∈ s, g (e c) = e c) → g v = v) → v = ∑ i, e (α i) * ∑ q, σ q (e (la i) * v) ∧
      ∀ i (g : FractionFieldGaloisGroup B), g (∑ q, σ q (e (la i) * v)) = ∑ q, σ q (e (la i) * v) := by
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  exact tr0 e (stable e he) s
end PadicSections.G.FunctionFieldLanglands.SpecializationOpenStabilizer
