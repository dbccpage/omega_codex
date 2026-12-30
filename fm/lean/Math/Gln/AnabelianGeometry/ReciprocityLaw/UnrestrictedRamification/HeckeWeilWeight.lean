import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HeckeCharacter
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HeckeInertia
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HeckeNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Family.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Weights

namespace Hecke
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem weilWeight_mul_finrank (hp : p ≠ 2) {δ : GaloisGroup K →ₜ* ℚ_[p]} {b : (K →+* ℂ_[p]) → ℕ}
    (hb : ∀ τ, ∃ ι, ι.comp (algebraMap K _) = τ ∧ HasHodgeTateWeight δ ι (b τ)) {m : ℕ}
    (hm : HasWeilWeight δ m) : m * Module.finrank ℚ K = ∑ τ, 2 * b τ := by
  obtain ⟨u, hu, hδ⟩ := exists_units δ
  obtain ⟨v, σ, hv, hσ, hm⟩ := hm
  have hb' (τ : K →+* ℂ_[p]) : ∃ ι : AlgebraicClosure K →+* PadicAlgCl p,
      (∀ x, algebraMap _ _ (ι (algebraMap K _ x)) = τ x) ∧
        HasHodgeTateWeight δ ((algebraMap _ _).comp ι) (b τ) := by
    obtain ⟨ι, hι, h⟩ := hb τ
    obtain ⟨ι, rfl⟩ := Embedding.exists_factorization ι
    exact ⟨ι, RingHom.congr_fun hι, h⟩
  choose ι hι hweight using hb'
  obtain ⟨n, hn, x, hx, hprod⟩ := exists_frobenius_pow_eq_prod hp hu (b := b)
    (fun τ => ⟨_, ProPGrothendieck.MeasureValuedCocycles.primeOfEmbedding_isMaximal p (ι τ), fun x => by rw [← hι τ, norm_algebraMap']; rfl,
      fun _ => isOfFinOrder_of_mem_inertia hp hδ (hweight τ)⟩) hv hσ
  have hpow : ∏ τ, (ι τ).comp (algebraMap K _) x ^ b τ = algebraMap _ _ (δ σ) ^ n := by
    apply (algebraMap (PadicAlgCl p) ℂ_[p]).injective
    simp only [map_prod, map_pow, RingHom.comp_apply, hι, hδ]
    exact hprod.symm
  obtain ⟨j⟩ := ProPGrothendieck.IR.SingleIrreducibleLayer.nonempty_padicAlgCl_ringEquiv_complex p
  have h := pow_finrank_eq_of_norm_prod j.toRingHom (fun τ => (ι τ).comp (algebraMap K _))
    (fun τ => 2 * b τ) x (r := ((v.asIdeal.absNorm : ℝ) ^ n) ^ m) fun φ => by
      simp only [pow_mul', Finset.prod_pow, hpow, map_pow, norm_pow]
      rw [pow_right_comm, hm, pow_right_comm]
  have hnorm : |(Algebra.norm ℚ (x : K) : ℝ)| = (v.asIdeal.absNorm : ℝ) ^ n := by
    rw [← Nat.cast_pow, ← map_pow, hx, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
    simp
  rw [hnorm, ← pow_mul] at h
  exact Nat.pow_right_injective (Nat.one_lt_pow hn (HeightOneSpectrum.one_lt_absNorm v))
    (by exact_mod_cast h)

end Hecke

theorem heckeWeights : HeckeWeights := by
  classical
  intro L _ _ p _ δ a m hp ha hm
  have hext (τ : L →+* ℂ_[p]) : ∃ ι : AlgebraicClosure L →+* ℂ_[p], ι.comp (algebraMap L _) = τ :=
    letI := τ.toAlgebra
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure L →ₐ[L] ℂ_[p]).comp_algebraMap⟩
  choose s hs using hext
  refine ⟨fun m' hm' => ?_, fun hle ι => ?_⟩
  · have h {n} := Hecke.weilWeight_mul_finrank hp (m := n) fun τ => ⟨s τ, hs τ, ha _⟩
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos ((h hm').trans (h hm).symm)
  · let t (τ) := if ι.comp (algebraMap L _) = τ then ι else s τ
    have h := Hecke.weilWeight_mul_finrank hp (b := fun τ => a (t τ))
      (fun τ => ⟨t τ, by unfold t; split_ifs with e; exacts [e, hs τ], ha _⟩) hm
    simpa [t] using (Finset.sum_eq_sum_iff_of_le fun τ _ => hle (t τ)).1
      (h.symm.trans (by simp [Embeddings.card, mul_comm])) (ι.comp (algebraMap L _))
      (Finset.mem_univ _)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
