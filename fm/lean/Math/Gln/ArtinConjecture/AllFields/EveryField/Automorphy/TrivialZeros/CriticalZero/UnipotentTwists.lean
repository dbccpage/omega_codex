import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
open ArtinSoluble ArtinSoluble.CA IsLocalRing MC Iwasawa
variable {p : ℕ} [Fact p.Prime] {R R' G H : Type} [CommRing R] [CommRing R']
section
variable (O : Type) [CommRing O] [IsScal p O]
theorem dvd_p {a : O} (h : a ≠ 0) : ∃ k : ℕ, a ∣ p ^ k := by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact (IsDiscreteValuationRing.associated_pow_irreducible h i).imp fun k e =>
    e.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (i.maximalIdeal_eq.le IsScal.p_mem)) k)

variable (R) [Algebra O R] [IsDomain R] [Module.Finite O R]
theorem integers_flat_isDedekindDomain [IsIntegrallyClosed R] [CharZero R] : Module.Flat O R ∧ IsDedekindDomain R ∧ ∀ a ≠ (0 : R), ∃ k : ℕ, a ∣ p ^ k := by
  have : FaithfulSMul O R := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun a z => by_contra fun h =>
    (dvd_p O h).elim fun k d => by simpa [z, NeZero.ne p] using map_dvd (algebraMap O R) d)
  have : Ring.DimensionLEOne R := .of_isIntegral O R
  have : IsNoetherianRing R := .of_finite O R
  refine ⟨inferInstance, {}, fun a h => ?_⟩
  obtain ⟨r, ne, d⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := O) a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h)
  exact (dvd_p O ne).imp fun k e => d.trans (by simpa using map_dvd (algebraMap O R) e)
end

theorem free_of [IsLocalRing R] [Algebra R R'] [Module.Finite R R'] [Module.IsTorsionFree R R'] (_ : IsDedekindDomain R) : Module.Free R R' := Module.free_of_flat_of_isLocalRing

variable [IsCNL R] [IsCNL R'] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] (f : R →+* R') [IsLocalHom f] (a : R) (θ : 𝔸 R G)

theorem map_alg : 𝕆.map f (algebraMap R _ a) = algebraMap R' _ (f a) := (BoundaryRing₂.mapOf f (.C a)).trans (by rw [PowerSeries.map_C]; rfl)
theorem co_smul (U g k) : co (a • θ) U g k = a * co θ U g k := by rw [Algebra.smul_def]; apply RankInduction₂.Purity₃.CancellationLemmas₂.co_smul
theorem co_nsmul (n : ℕ) (U g k) : co (n • θ) U g k = n * co θ U g k := by rw [← co_smul, Nat.cast_smul_eq_nsmul]
theorem amap_smul_eq : measureRingMap f (a • θ) = f a • measureRingMap f θ := by
  rw [← algebraMap_smul (𝕆 R) a, ← algebraMap_smul (𝕆 R') (f a), Algebra.smul_def, Algebra.smul_def, RingHom.map_mul, measureRingMap, mapCoeff_algebraMap, map_alg]

variable [IsFiniteZpModule p H] [PComplete p R] [PComplete p R'] {η : H →* Rˣ} (π : G →ₜ* H)

theorem small_of (h : ∀ g, f (η g) = 1) (g) : (η g).1 - 1 ∈ maximalIdeal R := fun u => by simpa [h] using u.map f

theorem smul_tw (h : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) : a • tw η (push _ π θ) = tw η (push _ π (a • θ)) := by
  rw [← algebraMap_smul (𝕆 R) a, ← algebraMap_smul (𝕆 R) a θ, map_smul, Algebra.smul_def, Algebra.smul_def, RingHom.map_mul, (Det.tw_spec h).1]

theorem measureMap_twist_push (h : ∀ g, f (η g) = 1) : measureRingMap f (tw η (push _ π θ)) = push _ π (measureRingMap f θ) := by
  have k := Det.tw_spec (small_of f h)
  have : measureRingMap f = (measureRingMap f).comp (tw η) := Det.hom_ext (fun g u => by simpa [measureRingMap] using u.map (aug (𝕆 R') H)) (by simp [k.1]) (by simp [k.2.1, measureRingMap, map_alg, h])
  rw [← RingHom.comp_apply, ← this]; exact (push_mapCoeff ..).symm

open ArtinSoluble.L
variable {N : ℕ} [NeZero N] [Fact (7 ≤ p)] {𝔈 : L.Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {F : L.Loc.Model 𝔈 K} {𝒯 : An.Torus K} {C : Type}
  [Algebra (L.Loc.Z2 p) R] [Algebra (L.Loc.Z2 p) R'] [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  {φ : GL (Fin N) K → R} {x : An.BanachAlgebraPoint p R C}

theorem cont_smul {s b ω Θ F₁} (h : 𝒯.Continues F s b φ ω Θ x F₁) : 𝒯.Continues F s b φ ω (a • Θ) x fun χ => x.baseRingHom₂ a * F₁ χ := by
  have := h.smul h.choose.m (algebraMap (PowerSeries R) _ 1) (algebraMap R _ a)
  have i : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have i' : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  simp only [ev_algebraMap (p := p)] at this
  simpa [An.BanachAlgebraPoint.baseRingHom₂] using this

theorem cont_scale {s b b' ω F₁} {π : G →ₜ* 𝒯.G} {η : 𝒯.G →* Rˣ} (one : ∀ g, f (η g) = 1) (d : R) (le : b ≤ b') {n : ℕ} {θ'} (eq : measureRingMap f ((d * a) • θ) = n • θ')
    (h : 𝒯.Continues F s b φ ω (a • tw η (Iwasawa.push _ π θ)) x F₁) : ∃ F₂, 𝒯.Continues F s b' φ ω (tw η (Iwasawa.push _ π ((d * a) • θ))) x F₂ ∧ (∀ χ, F₁ χ = 0 → F₂ χ = 0) ∧
      ∀ {φ' : GL (Fin N) K → R'} {ω'} (x' : An.BanachAlgebraPoint p R' C) (r : x.A →A[C] x'.A), (∀ b, r (x.ι b) = x'.ι (𝕆.map f b)) →
        𝒯.Continues F s b φ' (ω.map f) (measureRingMap f (a • tw η (Iwasawa.push _ π θ))) x' (r ∘ F₁) → f ω = Units.val ω' → 𝒯.Continues F s b' φ' ω' (n • Iwasawa.push _ π θ') x' (r ∘ F₂) := by
  have e := smul_tw (d * a) θ π (small_of f one)
  rw [mul_smul] at e
  refine ⟨_, e ▸ cont_smul d (h.mono le), fun χ z => mul_eq_zero_of_right _ z, fun {φ' ω'} x' r c h w => ?_⟩
  have := cont_smul (f d) (h.mono le)
  rw [← amap_smul_eq, e, measureMap_twist_push f _ _ one, eq, map_nsmul, show ω.map f = ω' from Units.ext w] at this
  convert this using 2
  exact (map_mul r _ _).trans (congrArg (· * _) ((c _).trans (congrArg x'.ι (map_alg f d))))

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
