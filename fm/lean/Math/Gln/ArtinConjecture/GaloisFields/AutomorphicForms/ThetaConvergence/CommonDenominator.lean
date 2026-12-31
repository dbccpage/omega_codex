import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
namespace ArtinGaloisProofs.CompactAdeleDenominator
variable {k : Type} [Field k] [NumberField k]

theorem nat_mem (w : RamanujanSelberg.Pl k) (n : ℕ) : (n : w.adicCompletion k) ∈ w.adicCompletionIntegers k :=
  natCast_mem (adicCompletionIntegers k w) n

theorem int_mem (w : RamanujanSelberg.Pl k) (t : 𝓞 k) :
    ((algebraMap (𝓞 k) k t : k) : w.adicCompletion k) ∈ w.adicCompletionIntegers k :=
  coe_algebraMap_mem (𝓞 k) k w t

theorem dvd_nat (b : 𝓞 k) (h : b ≠ 0) : ∃ (n : ℕ) (t : 𝓞 k), 0 < n ∧ (n : 𝓞 k) = b * t := by
  have hm := Ideal.absNorm_mem (Ideal.span {b})
  rw [Ideal.mem_span_singleton'] at hm
  obtain ⟨t, ht⟩ := hm
  refine ⟨_, t, Nat.pos_of_ne_zero ?_, by rw [← ht, mul_comm]⟩
  rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h

theorem den_one (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) :
    ∃ n : ℕ, 0 < n ∧ (n : w.adicCompletion k) * a ∈ w.adicCompletionIntegers k := by
  obtain ⟨b, hb, hab⟩ := adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers w a
  obtain ⟨n, t, hn, hnt⟩ := dvd_nat b (nonZeroDivisors.ne_zero hb)
  refine ⟨n, hn, ?_⟩
  have e : (n : w.adicCompletion k) = algebraMap (𝓞 k) (w.adicCompletion k) t *
      algebraMap (𝓞 k) (w.adicCompletion k) b := by
    rw [← map_mul, mul_comm t b, ← hnt, map_natCast]
  have ht : algebraMap (𝓞 k) (w.adicCompletion k) t ∈ w.adicCompletionIntegers k := int_mem w t
  rw [e, mul_assoc]
  exact mul_mem ht (by rw [mul_comm]; exact hab)

theorem den_pt (x : FiniteAdeleRing (𝓞 k) k) :
    ∃ n : ℕ, 0 < n ∧ ∀ w : RamanujanSelberg.Pl k, (n : w.adicCompletion k) * x w ∈ w.adicCompletionIntegers k := by
  have hS : Set.Finite {w : RamanujanSelberg.Pl k | x w ∉ w.adicCompletionIntegers k} := x.2
  choose f hf0 hf using fun w => den_one w (x w)
  refine ⟨∏ w ∈ hS.toFinset, f w, Finset.prod_pos fun w _ => hf0 w, fun w => ?_⟩
  by_cases hw : x w ∈ w.adicCompletionIntegers k
  · exact mul_mem (nat_mem w _) hw
  · have hmem : w ∈ hS.toFinset := by simpa using hw
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f hmem
    rw [hm, Nat.cast_mul, mul_comm ((f w : ℕ) : w.adicCompletion k), mul_assoc]
    exact mul_mem (nat_mem w m) (hf w)

theorem den_cpt (K : Set (FiniteAdeleRing (𝓞 k) k)) (hK : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ K, ∀ w : RamanujanSelberg.Pl k, (n : w.adicCompletion k) * x w ∈ w.adicCompletionIntegers k := by
  choose f hf0 hf using fun x : FiniteAdeleRing (𝓞 k) k => den_pt x
  have hU : IsOpen {y : FiniteAdeleRing (𝓞 k) k | ∀ w : RamanujanSelberg.Pl k, y w ∈ w.adicCompletionIntegers k} :=
    RestrictedProduct.isOpen_forall_mem (fun w => Valued.isOpen_valuationSubring _)
  let V : FiniteAdeleRing (𝓞 k) k → Set (FiniteAdeleRing (𝓞 k) k) := fun x =>
    (fun y => ((f x : ℕ) : FiniteAdeleRing (𝓞 k) k) * y) ⁻¹'
      {y | ∀ w : RamanujanSelberg.Pl k, y w ∈ w.adicCompletionIntegers k}
  have hV : ∀ x, IsOpen (V x) := fun x => hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV (fun x _ => Set.mem_iUnion.2 ⟨x, fun w => hf x w⟩)
  refine ⟨∏ x ∈ t, f x, Finset.prod_pos fun x _ => hf0 x, fun y hy w => ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f hx
  rw [hm, Nat.cast_mul, mul_comm ((f x : ℕ) : w.adicCompletion k), mul_assoc]
  exact mul_mem (nat_mem w m) (hyx w)
end ArtinGaloisProofs.CompactAdeleDenominator
