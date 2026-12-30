import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TowerIntegers
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.CofinitePullback

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGlobalPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.TowerIntegers

section
variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M] [Algebra L M]

theorem smul_map (σ : Gal(M/L)) (a : 𝓞 L) : σ • (algebraMap (𝓞 L) (𝓞 M) a) = algebraMap (𝓞 L) (𝓞 M) a := by
  apply RingOfIntegers.ext
  rw [coe_smul, coe_algebraMap, AlgEquiv.commutes]

theorem root_eq {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (hN : 0 < N) {Z : R} (hZ : IsPrimitiveRoot Z N) {P : Ideal R}
    (hP : P.IsPrime) {s t : R} (h : s ^ N - t ^ N ∈ P) : ∃ j < N, s - Z ^ j * t ∈ P := by
  rw [hZ.pow_sub_pow_eq_prod_sub_mul s t hN, hP.prod_mem_iff] at h
  obtain ⟨μ, hμ, h⟩ := h
  have : NeZero N := ⟨hN.ne'⟩
  rw [Polynomial.mem_nthRootsFinset hN] at hμ
  obtain ⟨j, hj, rfl⟩ := hZ.eq_pow_of_pow_eq_one hμ
  exact ⟨j, hj, h⟩

theorem core (hok : RankinSelbergIntegrals.St_ok0) (hcheb : PrimeOrderCharacters.St_cheb) (hup : NumberFieldPlaces.St_up) (hunr : NumberFieldPlaces.St_unr) (hq3 : NumberFieldPlaces.St_q3) (hgal : Hk.St_gal)
    [IsGalois L M] (N : ℕ) (hN : 0 < N) (ζ : 𝓞 L) (hζ : IsPrimitiveRoot ζ N) (x : 𝓞 L) (y : 𝓞 M) (hy0 : y ≠ 0)
    (hy : y ^ N = algebraMap (𝓞 L) (𝓞 M) x) (hgen : ∀ σ : Gal(M/L), σ • y = y → σ = 1)
    (h : ∀ᶠ w : Pl L in cofinite, ∃ a : 𝓞 L, a ^ N - x ∈ w.asIdeal) : Module.finrank L M = 1 := by
  refine hcheb _ hok L M ?_
  set Z : 𝓞 M := algebraMap (𝓞 L) (𝓞 M) ζ with hZd
  have hZ : IsPrimitiveRoot Z N := hζ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M))
  set α : 𝓞 M := y * ∏ j ∈ (Finset.range N).filter (· ≠ 0), (Z ^ j - 1) with hα
  have hα0 : α ≠ 0 := by
    refine mul_ne_zero hy0 (Finset.prod_ne_zero_iff.2 fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact sub_ne_zero.2 (hZ.pow_ne_one_of_pos_of_lt hj.2 hj.1)
  obtain ⟨T, hT, -⟩ := hq3 M α hα0
  obtain ⟨U, hU⟩ := hunr L M
  have h1 : ∀ᶠ W : Pl M in cofinite, W ∉ T := by
    rw [Filter.eventually_cofinite]; simpa using T.finite_toSet
  have h2 : ∀ᶠ w : Pl L in cofinite, w ∉ U := by
    rw [Filter.eventually_cofinite]; simpa using U.finite_toSet
  filter_upwards [h1, FinitePlacePullback.pull hup (K := M) h2, FinitePlacePullback.pull hup (K := M) h] with W hW1 hW2 hW3
  obtain ⟨a, ha⟩ := hW3
  obtain ⟨-, σ, hσ, hord⟩ := (hgal L M).frob W (hU W hW2)
  have hWp : W.asIdeal.IsPrime := W.isPrime
  have hαW : α ∉ W.asIdeal := fun hh => hW1 ((hT W).2 hh)
  set A : 𝓞 M := algebraMap (𝓞 L) (𝓞 M) a with hA
  have hA1 : A ^ N - y ^ N ∈ W.asIdeal := by
    have : algebraMap (𝓞 L) (𝓞 M) (a ^ N - x) ∈ W.asIdeal := ha
    rwa [map_sub, map_pow, ← hy] at this
  obtain ⟨i, -, hi⟩ := root_eq hN hZ hWp hA1
  have hsy : (σ • y) ^ N - y ^ N ∈ (⊥ : Ideal (𝓞 M)) := by
    rw [← smul_pow', hy, smul_map, sub_self]; exact zero_mem _
  obtain ⟨j, hj, hjy⟩ := root_eq hN hZ Ideal.isPrime_bot hsy
  rw [Ideal.mem_bot, sub_eq_zero] at hjy
  have hσZ : σ • Z = Z := smul_map σ ζ
  set u : 𝓞 M := Z ^ i * y with hu
  have hσu : σ • u = Z ^ j * u := by
    rw [hu, smul_mul', smul_pow', hσZ, hjy]; ring
  have f1 := frob_pow hσ 1 u
  have f2 := frob_pow hσ 1 A
  simp only [pow_one] at f1 f2
  rw [hA, smul_map, ← hA] at f2
  set Q := Nat.card (𝓞 L ⧸ W.asIdeal.under (𝓞 L))
  have f3 : A ^ Q - u ^ Q ∈ W.asIdeal := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow A u Q) hi
  have f4 : Z ^ i * ((Z ^ j - 1) * y) ∈ W.asIdeal := by
    have : Z ^ i * ((Z ^ j - 1) * y) = (σ • u - u ^ Q) - (A - A ^ Q) - (A ^ Q - u ^ Q) + (A - u) := by
      rw [hσu, hu]; ring
    rw [this]
    exact add_mem (sub_mem (sub_mem f1 f2) f3) hi
  have f5 : Z ^ i ∉ W.asIdeal := fun hh => by
    have : (Z ^ i) ^ N ∈ W.asIdeal := Ideal.pow_mem_of_mem _ hh N hN
    rw [← pow_mul, mul_comm, pow_mul, hZ.pow_eq_one, one_pow] at this
    exact hWp.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have f6 := (hWp.mem_or_mem f4).resolve_left f5
  have hj0 : j = 0 := by
    by_contra hne
    apply hαW
    rw [hα, ← Finset.mul_prod_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hne⟩), ← mul_assoc, mul_comm y]
    exact Ideal.mul_mem_right _ _ f6
  have hσ1 : σ = 1 := hgen σ (by rw [hjy, hj0, pow_zero, one_mul])
  rw [hσ1, orderOf_one] at hord
  exact hord.symm
end

end GeneralLinearForms.Proofs₂.LocalGlobalPowers
