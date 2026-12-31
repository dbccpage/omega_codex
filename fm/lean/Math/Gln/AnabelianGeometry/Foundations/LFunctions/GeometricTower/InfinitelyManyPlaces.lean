import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlacesAndRankOne

namespace PadicSections
namespace G
open Polynomial

theorem pgNpPlaces_key {ka Dd : Type} [Field ka] [Field Dd] (φ : ka[X] →+* Dd)
    (hφ : Function.Injective φ) (p : ka[X]) (hp : Irreducible p) :
    ∃ V : ValuationSubring Dd, (φ p)⁻¹ ∉ V ∧
      ∀ q : ka[X], q ∉ Ideal.span {p} → (φ q)⁻¹ ∈ V := by
  classical
  set I : Ideal ka[X] := Ideal.span {p}
  have hp0 : p ≠ 0 := hp.ne_zero
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp0).2 hp.prime
  have hne : ∀ q : ka[X], q ≠ 0 → φ q ≠ 0 := fun q hq h =>
    hq (hφ (h.trans (map_zero φ).symm))
  have hunits : ∀ y : I.primeCompl, IsUnit (φ y) := by
    intro y
    refine isUnit_iff_ne_zero.2 (hne _ ?_)
    intro h
    exact y.2 (h ▸ I.zero_mem)
  let R := Localization.AtPrime I
  let f : R →+* Dd := IsLocalization.lift (M := I.primeCompl) hunits
  have hf : ∀ q : ka[X], f (algebraMap ka[X] R q) = φ q := fun q =>
    IsLocalization.lift_eq hunits q
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, ?_, ?_⟩
  · intro hin
    have hu : IsUnit (f.codRestrict A.toSubring hA (algebraMap ka[X] R p)) := by
      refine IsUnit.of_mul_eq_one (b := ⟨(φ p)⁻¹, hin⟩) ?_
      apply Subtype.ext
      show f (algebraMap ka[X] R p) * (φ p)⁻¹ = 1
      rw [hf]
      exact mul_inv_cancel₀ (hne p hp0)
    have hu' : IsUnit (algebraMap ka[X] R p) := isUnit_of_map_unit _ _ hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff R I p).1 hu' (Ideal.subset_span rfl)
  · intro q hq
    have hu : IsUnit (algebraMap ka[X] R q) := IsLocalization.map_units R (⟨q, hq⟩ : I.primeCompl)
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h1 : φ q * f w = 1 := by
      rw [← hf, ← map_mul, hw, map_one]
    have h2 : f w = (φ q)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [← h2]
    exact hA w

theorem irr_infinite (ka : Type) [Field ka] :
    {p : ka[X] | p.Monic ∧ Irreducible p}.Infinite := by
  classical
  let g : AlgebraicClosure ka → ka[X] := fun a => minpoly ka a
  have hint : ∀ a : AlgebraicClosure ka, IsIntegral ka a := fun a => Algebra.IsIntegral.isIntegral a
  have hsub : Set.range g ⊆ {p : ka[X] | p.Monic ∧ Irreducible p} := by
    rintro _ ⟨a, rfl⟩
    exact ⟨minpoly.monic (hint a), minpoly.irreducible (hint a)⟩
  refine Set.Infinite.mono hsub ?_
  intro hfin
  have hpre : (g ⁻¹' Set.range g).Finite := by
    refine hfin.preimage' ?_
    rintro _ ⟨a, rfl⟩
    refine (Polynomial.rootSet_finite (minpoly ka a) (AlgebraicClosure ka)).subset ?_
    intro b hb
    have hb' : minpoly ka b = minpoly ka a := hb
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (hint a), ?_⟩
    rw [← hb']
    exact minpoly.aeval ka b
  rw [Set.preimage_range] at hpre
  exact Set.infinite_univ hpre

theorem infinitelyManyPlaces_holds : InfinitelyManyPlaces₂ := by
  classical
  intro ka Dd _ _ _ _ hF
  obtain ⟨x, hx, -⟩ := hF.2.1
  let φ : ka[X] →+* Dd := (aeval x : ka[X] →ₐ[ka] Dd).toRingHom
  have hφ : Function.Injective φ := (transcendental_iff_injective).1 hx
  set S := {p : ka[X] | p.Monic ∧ Irreducible p}
  have key : ∀ p ∈ S, ∃ V : ValuationSubring Dd, (φ p)⁻¹ ∉ V ∧
      ∀ q : ka[X], q ∉ Ideal.span {p} → (φ q)⁻¹ ∈ V := fun p hp =>
    pgNpPlaces_key φ hφ p hp.2
  choose! F hF1 hF2 using key
  have hnot : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → q ∉ Ideal.span {p} := by
    intro p hp q hq hpq hmem
    rw [Ideal.mem_span_singleton] at hmem
    exact hpq (eq_of_monic_of_associated hp.1 hq.1 (hp.2.associated_of_dvd hq.2 hmem))
  have hinj : Set.InjOn F S := by
    intro p hp q hq hpq
    by_contra hne
    have := hF2 p hp q (hnot p hp q hq hne)
    rw [hpq] at this
    exact hF1 q hq this
  have himg : F '' S ⊆ {s : ValuationSubring Dd | s ≠ ⊤} := by
    rintro _ ⟨p, hp, rfl⟩ htop
    apply hF1 p hp
    rw [htop]
    exact ValuationSubring.mem_top _
  exact Set.Infinite.mono himg ((Set.infinite_image_iff hinj).2 (irr_infinite ka))

end G
end PadicSections
