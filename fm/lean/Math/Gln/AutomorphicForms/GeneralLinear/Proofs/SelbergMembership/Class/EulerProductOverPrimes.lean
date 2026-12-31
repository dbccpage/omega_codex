import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.RationalPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_cls
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SelbergMembership

lemma card_bind (f n : ℕ) (c : Multiset ℂ) (h : c.card ≤ n) : (c.bind (Polynomial.nthRoots f)).card ≤ n * f := by
  rw [Multiset.card_bind]
  refine (Multiset.sum_le_card_nsmul _ f fun x hx => ?_).trans ?_
  · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    exact Polynomial.card_nthRoots f z
  · rw [Multiset.card_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ h

lemma root_le (f : ℕ) (z y : ℂ) (hz : ‖z‖ ≤ 1) (hy : y ∈ Polynomial.nthRoots f z) : ‖y‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp at hy
  · rw [Polynomial.mem_nthRoots hf] at hy
    rw [← hy, norm_pow] at hz
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hf.ne').1 hz

theorem down (cL : WhittakerExponentBound.St_cL) (fs : RecurrencesAndSeparation.St_fs) (pl : RationalPlaces.RationalPlacesAndJacobiSymbol) (k : Type) [Field k] [NumberField k] (β : Sys k) (F : ℂ → ℂ) (n : ℕ)
    (hc : ∀ v, (β v).card ≤ n) (hz : ∀ v, ∀ z ∈ β v, ‖z‖ ≤ 1) (hE : IsEuler ∅ (fun v => eulerFactorPolynomial (β v)) F) :
    ∃ (D : ℕ) (γ : Nat.Primes → Multiset ℂ), (∀ p, (γ p).card ≤ D) ∧ (∀ p, ∀ z ∈ γ p, ‖z‖ ≤ 1) ∧
      ∀ s : ℂ, 2 < s.re → HasProd (fun p : Nat.Primes => (eulerFactorPolynomial (γ p) ((p : ℂ) ^ (-s)))⁻¹) (F s) := by
  obtain ⟨e, he⟩ := pl
  refine ⟨n * Module.finrank ℚ k, fun p => WhittakerExponentBound.ind k β (e p), fun p => ?_, fun p z h => ?_, fun s hs => ?_⟩
  · obtain ⟨hf, hs⟩ := fs ℚ k (e p)
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hs
    simp only [WhittakerExponentBound.ind]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Multiset.card_sum]
    refine (Finset.sum_le_sum fun w _ => card_bind _ n _ (hc w)).trans ?_
    rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hs
  · obtain ⟨hf, -⟩ := fs ℚ k (e p)
    simp only [WhittakerExponentBound.ind] at h
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Multiset.mem_sum] at h
    obtain ⟨w, -, h⟩ := h
    obtain ⟨y, hy, h⟩ := Multiset.mem_bind.1 h
    exact root_le _ y z (hz w y hy) h
  · have h1 := cL ℚ k ∅ ∅ β (fun _ => 1) s (F s) (fun w => by simp) (by simpa [GammaMultiplicativity.LR, characterBaseChange] using hE s hs)
    let e' : Nat.Primes ≃ {u : Pl ℚ // u ∉ (∅ : Finset (Pl ℚ))} := e.trans (Equiv.subtypeUnivEquiv fun u => Finset.notMem_empty u).symm
    have h2 := e'.hasProd_iff.2 h1
    convert h2 using 4 with p
    simp [e', qs, q, (he p).1]

end GeneralLinearForms.Proofs₂.SelbergMembership_cls
