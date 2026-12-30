import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open scoped Valued
noncomputable section
namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F

theorem prod_expand {E : Type} [CommRing E] {ι : Type} [DecidableEq ι] (S : Subring E) (s : Finset ι) (r : ι → E)
    (l : E) (hr : ∀ i, r i ∈ S) (hl : l ∈ S) :
    ∃ Q ∈ S, ∏ i ∈ s, (1 + l * r i) = 1 + l * ∑ i ∈ s, r i + l ^ 2 * Q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, S.zero_mem, by simp⟩
  | insert a s ha ih =>
    obtain ⟨Q, hQ, e⟩ := ih
    refine ⟨Q + r a * ∑ i ∈ s, r i + l * Q * r a, ?_, ?_⟩
    · exact S.add_mem (S.add_mem hQ (S.mul_mem (hr a) (S.sum_mem fun i _ => hr i)))
        (S.mul_mem (S.mul_mem hl hQ) (hr a))
    · rw [Finset.prod_insert ha, Finset.sum_insert ha, e]; ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w}

theorem norm_square_aux (hf : Ex c f) (ℓ : ℕ) (hℓ : ℓ ≠ 0) (a : 𝓞 L) : letI := f.toAlgebra;
    ∃ q : FinitePlaceCompletion v, Valued.v q ≤ 1 ∧ Algebra.norm (FinitePlaceCompletion v) (1 + (ℓ : FinitePlaceCompletion w) * algebraMap L (FinitePlaceCompletion w) a) =
      1 + (ℓ : FinitePlaceCompletion v) * Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w) (algebraMap L (FinitePlaceCompletion w) a) + (ℓ : FinitePlaceCompletion v) ^ 2 * q := by
  classical
  let _ := f.toAlgebra
  have := hf.fin
  set y := algebraMap L (FinitePlaceCompletion w) (a : L) with hy_def
  letI : Algebra (FinitePlaceCompletion v) (AlgebraicClosure (FinitePlaceCompletion w)) :=
    ((algebraMap (FinitePlaceCompletion w) (AlgebraicClosure (FinitePlaceCompletion w))).comp f).toAlgebra
  have hy : IsIntegral ℤ y := (RingOfIntegers.isIntegral_coe a).algebraMap
  have hN := Algebra.norm_eq_prod_embeddings (FinitePlaceCompletion v) (AlgebraicClosure (FinitePlaceCompletion w)) (1 + (ℓ : FinitePlaceCompletion w) * y)
  have hT := trace_eq_sum_embeddings (K := FinitePlaceCompletion v) (L := FinitePlaceCompletion w) (E := AlgebraicClosure (FinitePlaceCompletion w)) (x := y)
  obtain ⟨Q, hQ, hE⟩ := prod_expand (integralClosure ℤ (AlgebraicClosure (FinitePlaceCompletion w))).toSubring
    (Finset.univ : Finset (FinitePlaceCompletion w →ₐ[FinitePlaceCompletion v] AlgebraicClosure (FinitePlaceCompletion w)))
    (fun σ => σ y) (ℓ : AlgebraicClosure (FinitePlaceCompletion w))
    (fun σ => IsIntegral.map_of_comp_eq (RingHom.id ℤ) σ.toRingHom (RingHom.ext_int _ _) hy) (isIntegral_natCast ℓ)
  have hℓ' : (ℓ : FinitePlaceCompletion v) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  set q : FinitePlaceCompletion v := (Algebra.norm (FinitePlaceCompletion v) (1 + (ℓ : FinitePlaceCompletion w) * y) - 1 - ℓ * Algebra.trace (FinitePlaceCompletion v) (FinitePlaceCompletion w) y) / (ℓ : FinitePlaceCompletion v) ^ 2
  have hq : algebraMap (FinitePlaceCompletion v) (AlgebraicClosure (FinitePlaceCompletion w)) q = Q := by
    have e1 : ∀ σ : FinitePlaceCompletion w →ₐ[FinitePlaceCompletion v] AlgebraicClosure (FinitePlaceCompletion w), σ (1 + (ℓ : FinitePlaceCompletion w) * y) = 1 + (ℓ : AlgebraicClosure (FinitePlaceCompletion w)) * σ y :=
      fun σ => by rw [map_add, map_one, map_mul, map_natCast]
    have hℓE : (ℓ : AlgebraicClosure (FinitePlaceCompletion w)) ≠ 0 := Nat.cast_ne_zero.2 hℓ
    simp only [q, map_div₀, map_sub, map_one, map_mul, map_pow, map_natCast, hN, hT, e1, hE]
    field_simp
    ring
  refine ⟨q, int_le ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (FinitePlaceCompletion v) (AlgebraicClosure (FinitePlaceCompletion w))).injective).1
    (hq ▸ (hQ : IsIntegral ℤ Q))), ?_⟩
  simp only [q]
  field_simp
  ring

end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F

section transport
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
set_option linter.unusedSectionVars false

def placeUnderRingEquiv (c : K ≃+* L) (u : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := u.asIdeal.comap (RingOfIntegers.mapRingHom c.toRingHom)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have hs : Function.Surjective (RingOfIntegers.mapRingHom c.toRingHom) := fun b =>
      ⟨RingOfIntegers.mapRingHom c.symm.toRingHom b, by ext; simp⟩
    apply u.ne_bot
    rw [← Ideal.map_comap_of_surjective _ hs u.asIdeal, h, Ideal.map_bot]

theorem over_placeUnderRingEquiv (c : K ≃+* L) (u : HeightOneSpectrum (𝓞 L)) : PlaceLiesOverAlong₂ c.toRingHom (placeUnderRingEquiv c u) u := rfl

theorem placeUnderRingEquiv_inj (c : K ≃+* L) {u u' : HeightOneSpectrum (𝓞 L)} (h : placeUnderRingEquiv c u = placeUnderRingEquiv c u') : u = u' := by
  have hs : Function.Surjective (RingOfIntegers.mapRingHom c.toRingHom) := fun b =>
    ⟨RingOfIntegers.mapRingHom c.symm.toRingHom b, by ext; simp⟩
  exact HeightOneSpectrum.ext (Ideal.comap_injective_of_surjective _ hs (congrArg HeightOneSpectrum.asIdeal h))

theorem std_pull (c : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex c.toRingHom f) (hov : PlaceLiesOverAlong₂ c.toRingHom v w)
    (htr : ∀ a : K, Algebra.trace ℚ L (c a) = Algebra.trace ℚ K a)
    {ψ : AddChar (FinitePlaceCompletion w) Circle} (hψ : Std ψ) : Std (ψ.compAddMonoidHom f.toAddMonoidHom) := by
  obtain ⟨e, he, hv⟩ := hf.val hov
  refine ⟨fun y hy => hψ.1 _ ?_, fun a ha => ?_⟩
  · show Valued.v (f y) ≤ 1
    rw [hv]; exact pow_le_one' hy e
  · show ψ (f (algebraMap K _ a)) = eT a
    rw [hf.2]
    show ψ (algebraMap L (FinitePlaceCompletion w) (c a)) = eT a
    rw [hψ.2 (c a) fun u hu => ?_]
    · change Circle.exp _ = Circle.exp _
      rw [htr]
    · obtain ⟨e', he', hv'⟩ := (over_placeUnderRingEquiv c u).val
      rw [show c a = c.toRingHom a from rfl, hv']
      refine pow_le_one' (ha _ fun h => hu ?_) e'
      refine placeUnderRingEquiv_inj c ?_
      rw [h]
      exact HeightOneSpectrum.ext hov.symm
end transport

section nondeg
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem val_int_ne {δ : 𝓞 L} (h : δ ∉ w.asIdeal) : Valued.v (algebraMap L (FinitePlaceCompletion w) δ) = 1 := by
  rw [val_alg, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_eq_one_iff.2 h

theorem val_int_mem {ℓ : ℕ} (h : (ℓ : 𝓞 L) ∈ w.asIdeal) : Valued.v (ℓ : FinitePlaceCompletion w) ≤ exp (-1 : ℤ) := by
  have e : (ℓ : FinitePlaceCompletion w) = algebraMap L (FinitePlaceCompletion w) ((ℓ : 𝓞 L) : L) := by simp
  rw [e, val_alg, HeightOneSpectrum.valuation_of_algebraMap]
  have := (w.intValuation_le_pow_iff_mem (ℓ : 𝓞 L) 1).2 (by rw [pow_one]; exact h)
  simpa using this

end nondeg
end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F
section nondeg2
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem nondeg {ψ : AddChar (FinitePlaceCompletion w) Circle} (hψ : Std ψ) (N : 𝓞 L)
    (hN : (∀ y : FinitePlaceCompletion w, Valued.v y ≤ exp (1 : ℤ) → ψ y = 1) → w.valuation L (N : L) * exp (1 : ℤ) ≤ 1)
    (hNw : N ∉ w.asIdeal) (ℓ : ℕ) (hℓ : (ℓ : 𝓞 L) ∈ w.asIdeal) (hℓ0 : ℓ ≠ 0) (δ : 𝓞 L) (hδ : δ ∉ w.asIdeal) :
    ∃ a : 𝓞 L, ψ (algebraMap L (FinitePlaceCompletion w) ((δ : L) * a) * (ℓ : FinitePlaceCompletion w)⁻¹) ≠ 1 := by
  by_contra hall
  push Not at hall
  obtain ⟨z, hz, hz1⟩ : ∃ z : FinitePlaceCompletion w, Valued.v z ≤ exp (1 : ℤ) ∧ ψ z ≠ 1 := by
    by_contra h
    push Not at h
    have h1 := hN h
    rw [← val_alg, val_int_ne hNw, one_mul, ← exp_zero, exp_le_exp] at h1
    omega
  set d := algebraMap L (FinitePlaceCompletion w) (δ : L) with hd
  have hd1 : Valued.v d = 1 := val_int_ne hδ
  have hd0 : d ≠ 0 := fun e => by rw [e, map_zero] at hd1; exact zero_ne_one hd1
  have hl0 : (ℓ : FinitePlaceCompletion w) ≠ 0 := Nat.cast_ne_zero.2 hℓ0
  have hc : Continuous ψ := cont_of_triv (n := 0) fun y hy => hψ.1 y (by rwa [exp_zero] at hy)
  have hp : IsClosed {x : FinitePlaceCompletion w | ψ (d * x * (ℓ : FinitePlaceCompletion w)⁻¹) = 1} :=
    isClosed_eq (hc.comp ((continuous_const.mul continuous_id).mul continuous_const)) continuous_const
  have hmem := int_dense hp (fun a => by
    show ψ (d * algebraMap L (FinitePlaceCompletion w) a * (ℓ : FinitePlaceCompletion w)⁻¹) = 1
    rw [hd, ← map_mul]; exact hall a) (x := (ℓ : FinitePlaceCompletion w) * z * d⁻¹) (by
      rw [map_mul, map_mul, map_inv₀, hd1, inv_one, mul_one]
      calc Valued.v (ℓ : FinitePlaceCompletion w) * Valued.v z ≤ exp (-1 : ℤ) * exp (1 : ℤ) :=
            mul_le_mul' (val_int_mem hℓ) hz
        _ = 1 := by rw [← exp_add]; simp)
  apply hz1
  have e : d * ((ℓ : FinitePlaceCompletion w) * z * d⁻¹) * (ℓ : FinitePlaceCompletion w)⁻¹ = z := by field_simp
  rw [← e]; exact hmem

end nondeg2
end ArtinGaloisProofs.e_adapt
