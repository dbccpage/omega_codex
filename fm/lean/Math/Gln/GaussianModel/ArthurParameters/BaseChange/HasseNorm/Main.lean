import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Defs
import Gln.GaussianModel.ArthurParameters.BaseChange.HasseNorm.NormIndex

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Module GaussianFoundations.Ideles
open scoped AdeleRing
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

theorem Fields.exists_integer {x : E} (h : algebraMap E _ x ∈ integral E) : ∃ t : 𝓞 E, algebraMap _ E t = x :=
  IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one E x fun v => (v.valuedAdicCompletion_eq_valuation' x).ge.trans ((mem_integers (v := v) (y := ev v (algebraMap E _ x))).2 (h v))

theorem hasse_norm [Algebra E F] [IsGalois E F] (prime : (finrank E F).Prime) (odd : 2 < finrank E F) {x : E} (y : 𝔸[F]ˣ)
    (e : ∏ σ : Gal(F/E), adeleMap (σ : F →+* F) y = algebraMap F _ (algebraMap E F x)) : ∃ z : F, Algebra.norm E z = x := by
  obtain rfl | ne := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  have := Fact.mk prime
  have := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank E F)
  obtain ⟨d, d0, int⟩ := exists_nat_mul_integral y.1
  replace e : ∏ σ : Gal(F/E), adeleMap (σ : F →+* F) (d * y) = adeleMap (algebraMap E F) (algebraMap E _ (d ^ finrank E F * x)) := by
    simp [Finset.prod_mul_distrib, e, ← IsGalois.card_aut_eq_finrank]
  generalize d * y.1 = y at int e
  obtain ⟨t, ht⟩ := Fields.exists_integer ((adeleMap_mem_integral _).1 (e ▸ prod_mem fun _ _ => (adeleMap_mem_integral _).2 int))
  obtain ⟨z, hz⟩ := Fields.norm_of_residues (K := F) (t := t) (by rintro rfl; simp [ne, d0] at ht) fun N N0 => by
    obtain ⟨a, m⟩ := exists_add_integral (-algebraMap F _ (N : F)⁻¹ * y)
    have near : algebraMap F _ (N * a) = y + N * (-algebraMap F _ (N : F)⁻¹ * y + algebraMap F _ a) := by
      have := congrArg (algebraMap F 𝔸[F]) (mul_inv_cancel₀ (Nat.cast_ne_zero.2 N0))
      simp only [map_mul, map_natCast, map_one] at this ⊢
      linear_combination y * this
    generalize _ + algebraMap F 𝔸[F] a = r at m near
    obtain ⟨z, hz⟩ := Fields.exists_integer (near ▸ add_mem int (mul_mem (natCast_mem _ N) m))
    let Y (σ : Gal(F/E)) : integral F := ⟨adeleMap (σ : F →+* F) y, (adeleMap_mem_integral _).2 int⟩
    obtain ⟨c, hc⟩ : (N : integral F) ∣ ∏ σ, (Y σ + N * ⟨adeleMap (σ : F →+* F) r, (adeleMap_mem_integral _).2 m⟩) - ∏ σ, Y σ := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
      simp only [map_prod, map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, add_zero]
    replace hc : adeleMap (algebraMap E F) (algebraMap E _ (Algebra.norm E (N * a) - algebraMap _ E t)) = N * c := by
      rw [map_sub, map_sub, ht, ← e, adeleMap_algebraMap, Algebra.norm_eq_prod_automorphisms, map_prod,
        Finset.prod_congr rfl fun (σ : Gal(F/E)) _ => show algebraMap F _ (σ _) = _ from (adeleMap_algebraMap (σ : F →+* F) _).symm, near]
      simpa [Y] using congrArg Subtype.val hc
    obtain ⟨s, hs⟩ := Fields.exists_integer (x := (N : E)⁻¹ * (Algebra.norm E (N * a) - algebraMap _ E t)) ((adeleMap_mem_integral (f := algebraMap E F)).1 (by
      rw [map_mul, map_mul, hc, adeleMap_algebraMap, ← mul_assoc, ← map_natCast (algebraMap F 𝔸[F]), ← map_mul]; simp [N0]))
    exact ⟨z, s, RingOfIntegers.coe_injective (by rw [map_sub, map_mul, hs, Algebra.algebraMap_intNorm (L := F), hz]; simp [N0])⟩
  obtain ⟨k, hk⟩ := prime.odd_of_ne_two odd.ne'
  refine ⟨algebraMap E F (t / d) * z⁻¹ ^ k, ?_⟩
  rw [map_mul, map_pow, Algebra.norm_inv, hz, Algebra.norm_algebraMap, div_pow]
  nth_rw 1 [hk]
  rw [pow_succ, pow_mul, inv_pow, RingOfIntegers.coe_eq_algebraMap, ht]
  field_simp

end ArthurParameters.Change
