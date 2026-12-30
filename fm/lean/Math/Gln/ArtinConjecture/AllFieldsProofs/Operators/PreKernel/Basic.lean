import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ThetaMeasures
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)

theorem isTotallyComplex {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈)
    (K : Type) [Field K] [NumberField K] [Algebra k K] : IsTotallyComplex K := by
  have hc : 0 < InfinitePlace.nrComplexPlaces k :=
    Fintype.card_pos_iff.2 ⟨⟨InfinitePlace.mk Q.σ, InfinitePlace.isComplex_mk_iff.2 Q.imag⟩⟩
  have hn := InfinitePlace.card_add_two_mul_card_eq_rank k
  rw [Q.rank] at hn
  have : IsTotallyComplex k := nrRealPlaces_eq_zero_iff.1 (by omega)
  exact ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun h =>
    InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) (h.comap (algebraMap k K))⟩

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] {𝔰 : Stage Q K F}

theorem Stage.Twist.isNilpotent_p (τ : 𝔰.Twist Λ A) : IsNilpotent (p : A) := by
  have hu : ¬ IsUnit (p : 𝓞 K) := fun h => by
    have h' := h.map (Algebra.norm ℤ)
    rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap, isUnit_pow_iff Module.finrank_pos.ne'] at h'
    exact (Nat.prime_iff_prime_int.1 Fact.out).not_isUnit h'
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) (mt Ideal.span_singleton_eq_top.1 hu)
  have hpm : (p : 𝓞 K) ∈ m := hle (Ideal.mem_span_singleton_self _)
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨m, hm.isPrime, fun e => by simp [e, (Fact.out : p.Prime).ne_zero] at hpm⟩
  obtain ⟨v, -⟩ : w ∈ Set.range 𝔰.X.pl := by
    rw [𝔰.X.range_place]; exact not_not.2 hpm
  obtain ⟨e, he⟩ := (τ.𝔟 v).nil
  have hp : (p : (τ.𝔟 v).Λ₀) ∈ maximalIdeal (τ.𝔟 v).Λ₀ := by
    by_contra hn
    have hu : IsUnit (p : (τ.𝔟 v).Λ₀) := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hn
    exact one_ne_zero ((τ.𝔟 v).pc.out.toIsHausdorff.haus 1 fun n => by simp [Ideal.span_singleton_eq_top.2 hu, SModEq.sub_mem, Ideal.top_pow])
  have hI : (p : ArtinSoluble.Iwasawa (τ.𝔟 v).Λ₀ (τ.𝔟 v).G) ∈ (τ.𝔟 v).E.I (τ.𝔟 v).Λ₀ := Ideal.mem_sup_left <| by
    rw [← map_natCast (algebraMap (τ.𝔟 v).Λ₀ (ArtinSoluble.Iwasawa (τ.𝔟 v).Λ₀ (τ.𝔟 v).G))]; exact Ideal.mem_map_of_mem _ hp
  have h𝕀 : (p : (τ.𝔟 v).E.𝔸 (τ.𝔟 v).Λ₀) ∈ (τ.𝔟 v).E.𝕀 (τ.𝔟 v).Λ₀ := by
    rw [← map_natCast (algebraMap (ArtinSoluble.Iwasawa (τ.𝔟 v).Λ₀ (τ.𝔟 v).G) ((τ.𝔟 v).E.𝔸 (τ.𝔟 v).Λ₀))]
    exact Ideal.mem_map_of_mem _ hI
  exact ⟨e, by simpa using RingHom.mem_ker.1 (he (Ideal.pow_mem_pow h𝕀 e))⟩

end ThetaMeasures
