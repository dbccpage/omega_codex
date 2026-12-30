import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Steps
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DecompositionGroups
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

open NumberField RamanujanSelberg
open QuaternionForms (WeilGroup)
open QuaternionForms.Weil.Numbers
open GaussianFoundations.Motives (Qbar GalQ)

namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace DecompositionGroups₂
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem norm_eq {t : K →+* PadicAlgCl p} {v : Pl K} (h : PlaceOf t v) : placeAbsNorm₂ v = (p : ℕ) ^ primeDegreeK v := by
  have hp : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := (h _).2 (by simpa using norm_prime_lt (p := p))
  have d := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hp)
  rw [Ideal.absNorm_span_singleton, show ((p : ℕ) : 𝓞 K) = algebraMap ℤ _ (p : ℕ) by simp, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at d
  obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow p.2).1 d
  rw [primeDegreeK, placeAbsNorm₂, e, ArithmeticFunction.cardFactors_apply_prime_pow p.2]

theorem exists_factor (t : K →+* PadicAlgCl p) : ∃ (ν : K →ₐ[ℚ] Qbar) (ι : Qbar →ₐ[ℚ] PadicAlgCl p), ∀ y, ι (ν y) = t y := by
  let ν : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
  let := ν.toRingHom.toAlgebra
  let := t.toAlgebra
  have : Algebra.IsAlgebraic K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let ι : Qbar →ₐ[K] PadicAlgCl p := IsAlgClosed.lift
  exact ⟨ν, ι.toRingHom.toRatAlgHom, fun y => ι.commutes y⟩

theorem exists_lift (ν : K →ₐ[ℚ] Qbar) (σ : K ≃+* K) : ∃ s : GalQ, ∀ y, s (ν y) = ν (σ y) := by
  let := ν.toRingHom.toAlgebra
  exact ⟨σ.toRatAlgEquiv.liftNormal Qbar, fun y => σ.toRatAlgEquiv.liftNormal_commutes Qbar y⟩
end DecompositionGroups₂

theorem s_dec : St_dec := by
  intro K N _ _ _ _ _ p t Q hQ
  have h1 : PlaceOf (t.comp (algebraMap K N)) (Q.under (𝓞 K)) := fun x => hQ _
  refine ⟨h1, DecompositionGroups₂.norm_eq h1, fun σ k => ?_⟩
  obtain ⟨ν, ι, e⟩ := DecompositionGroups₂.exists_factor t
  let μ : 𝓞 N →+* 𝓞 Qbar := RingOfIntegers.mapRingHom ν.toRingHom
  have mem : ∀ y, μ y ∈ place ι ↔ y ∈ Q.asIdeal := fun y => by rw [mem_place, hQ, ← e]; rfl
  have sm : ∀ s : GalQ, (∀ y, s (ν y) = ν (σ y)) → ∀ y : 𝓞 N, s • μ y = μ (σ • y) := fun s hs y => RingOfIntegers.ext (hs y)
  constructor
  · intro h
    obtain ⟨s, hs⟩ := DecompositionGroups₂.exists_lift ν σ.toRingEquiv
    obtain ⟨ψ, on, hψ⟩ := GaussianFoundations.Motives.Arithmetic.exists_pow_hom p.2 (prime_mem ι) k
    obtain ⟨g, hg, hx⟩ := GaussianFoundations.Motives.Arithmetic.exists_comp_eq (H := ν.fieldRange.fixingSubgroup) (InfiniteGalois.fixingSubgroup_isClosed _)
      (φ := (Ideal.Quotient.mk (place ι)).comp (MulSemiringAction.toRingHom _ _ s)) (Ideal.Quotient.mk_surjective.comp (MulAction.surjective s)) on fun x hx => by
        have : (x : Qbar) ∈ ν.fieldRange := by
          rw [← InfiniteGalois.fixedField_fixingSubgroup ν.fieldRange]
          exact fun g => congrArg (algebraMap (𝓞 Qbar) Qbar) (hx g g.2)
        obtain ⟨y, hy⟩ := this
        have i : IsIntegral ℤ y := (isIntegral_algHom_iff (ν.restrictScalars ℤ) ν.injective).1 (by have := x.isIntegral_coe; exact hy ▸ this)
        obtain ⟨z, rfl⟩ : ∃ z, μ z = x := ⟨⟨y, i⟩, RingOfIntegers.ext hy⟩
        rw [hψ]
        refine Ideal.Quotient.eq.2 ?_
        have := (mem _).2 (h z)
        rwa [map_sub, map_pow, ← sm s hs] at this
    obtain ⟨w, d, hw⟩ := (exists_res_iff ι (g := s * g) (j := k)).2 fun x => Ideal.Quotient.eq.1 (by rw [← hψ, ← hx, mul_smul]; rfl)
    refine ⟨(w, 1), d, fun y => ?_⟩
    have := res_apply ι w (ν y)
    rw [hw, AlgEquiv.mul_apply, show g (ν y) = ν y from hg ⟨_, y, rfl⟩, hs, e, e] at this
    exact this
  · rintro ⟨g, d, hg⟩ y
    have := res_smul ι d (μ y)
    rwa [sm _ fun y => ι.injective (show ι _ = ι _ by rw [res_apply, e, e]; exact (hg y).symm), ← map_pow, ← map_sub, mem] at this

end GeneralLinearForms.Twisted
