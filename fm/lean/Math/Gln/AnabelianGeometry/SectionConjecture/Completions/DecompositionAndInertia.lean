import Gln.AnabelianGeometry.SectionConjecture.Completions.DenseSubfields
import Gln.AnabelianGeometry.SectionConjecture.Completions.FinitePlaces
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.ConjugateValuationRings

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.CompletionDecomposition
open NumberField IsDedekindDomain
open scoped Valued

variable {K : Type} [Field K] [NumberField K]

theorem eq_atPrime (v : HeightOneSpectrum (𝓞 K)) (V : ValuationSubring K) (h : ∀ r : 𝓞 K, algebraMap _ K r ∈ V)
    (h' : ∀ r : 𝓞 K, algebraMap _ K r ∈ V.nonunits ↔ r ∈ v.asIdeal) : v.valuationSubringAtPrime K = V := by
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ ?_
  · rintro x ⟨a, s, hs, rfl⟩
    refine mul_mem (h a) ?_
    by_contra hn
    exact hs ((h' s).1 ((ValuationSubring.mem_nonunits_iff_or _).2 (.inr hn)))
  · rintro rfl
    obtain ⟨r, hr, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    rcases (ValuationSubring.mem_nonunits_iff_or _).1 ((h' r).2 hr) with h1 | h1
    · exact h0 (by simpa using h1)
    · exact h1 trivial

theorem exists_centre {E : Type} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] (O : ValuationSubring E) (hO : O ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 K), v.valuationSubringAtPrime K = O.comap (algebraMap K E) := by
  set V := O.comap (algebraMap K E)
  have h (r : 𝓞 K) : algebraMap _ K r ∈ V := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((RingOfIntegers.isIntegral_coe r).tower_top (A := V))
    exact hy ▸ y.2
  let φ : 𝓞 K →+* V := (algebraMap _ K).codRestrict V h
  have h' (r : 𝓞 K) : algebraMap _ K r ∈ V.nonunits ↔ r ∈ (IsLocalRing.maximalIdeal V).comap φ :=
    ValuationSubring.coe_mem_nonunits_iff (a := φ r)
  refine ⟨⟨(IsLocalRing.maximalIdeal V).comap φ, inferInstance, fun h0 => hO ?_⟩, eq_atPrime _ V h h'⟩
  have hV (x : K) : algebraMap K E x ∈ O := by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    change _ ∈ V
    rw [div_eq_mul_inv]
    refine mul_mem (h a) ?_
    by_contra hn
    have := (h' s).1 ((ValuationSubring.mem_nonunits_iff_or _).2 (.inr hn))
    rw [h0] at this
    exact nonZeroDivisors.ne_zero hs this
  let _ : Algebra K O := ((algebraMap K E).codRestrict O hV).toAlgebra
  have : IsScalarTower K O E := .of_algebraMap_eq fun _ => rfl
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := K) x).tower_top (A := O))
  exact hy ▸ y.2

theorem res (v : HeightOneSpectrum (𝓞 K)) (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) : ∃ res, IsRes j res := by
  let _ := spectralNorm.normedField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
  let _ := spectralNorm.normedAlgebra (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))
  obtain ⟨r, hr⟩ := exists_res (k := v.adicCompletion K) j
  exact ⟨r, hr, fun σ τ h => res_injective (v.denseRange_algebraMap K) (fun τ x => (spectralNorm_eq_of_equiv τ x).symm) j σ τ
    fun a => by rw [← hr, ← hr, h]⟩

theorem inertia (O : ValuationSubring (AlgebraicClosure K)) (hO : O ≠ ⊤) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (O' : ValuationSubring _),
      Arch O' ∧ O'.comap j.toRingHom = O ∧ ∀ σ : Gal K, Inertial O σ → ∃ τ : Gal (v.adicCompletion K), Inertial O' τ ∧ ∀ a, j (σ a) = τ (j a) := by
  obtain ⟨v, hv⟩ := exists_centre (K := K) O hO
  let Ω := AlgebraicClosure (v.adicCompletion K)
  let _ := spectralNorm.normedField (v.adicCompletion K) Ω
  let _ := spectralNorm.normedAlgebra (v.adicCompletion K) Ω
  have : IsUltrametricDist Ω := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have hn (x : K) : ‖algebraMap K Ω x‖ = ‖FinitePlace.embedding v x‖ := by
    rw [IsScalarTower.algebraMap_apply K (v.adicCompletion K) Ω]
    exact spectralNorm_extends _
  have hv' := eq_atPrime v ((ball Ω).comap (algebraMap K Ω)) (fun r => mem_ball.2 ((hn _).trans_le (FinitePlace.norm_le_one K v r)))
    fun r => by rw [mem_nonunits_comap, mem_nonunits_ball, hn, FinitePlace.norm_lt_one_iff_mem]
  let j₀ : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_conj (F := K) (w := O) (w' := (ball Ω).comap j₀.toRingHom) fun a => by
    change a ∈ O.comap _ ↔ j₀ _ ∈ ball Ω
    rw [← hv, hv', j₀.commutes]; rfl
  have hj : (ball Ω).comap (j₀.comp g.toAlgHom).toRingHom = O := ValuationSubring.ext _ _ hg
  obtain ⟨r, hr, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨v, j₀.comp g.toAlgHom, ball Ω, arch_ball, hj, fun σ hσ => ?_⟩
  exact exists_inertial (v.denseRange_algebraMap K) (fun τ x => (spectralNorm_eq_of_equiv τ x).symm) (algebraMap _ K r) (by simpa using h0)
    ((hn _).trans_lt ((FinitePlace.norm_lt_one_iff_mem K v r).2 hr)) _ σ (hj ▸ hσ)

end SectionsAndComplements.FunctionField₂.CompletionDecomposition

theorem SectionsAndComplements.FunctionField₂.completion_decomposition_inertia : SectionsAndComplements.FunctionField₂.D where
  padic := CompletionDecomposition.padic
  res _ _ _ := CompletionDecomposition.res
  inertia _ _ _ := CompletionDecomposition.inertia
  finite K _ _ H A hH _ := CompletionDecomposition.finite K H A hH
