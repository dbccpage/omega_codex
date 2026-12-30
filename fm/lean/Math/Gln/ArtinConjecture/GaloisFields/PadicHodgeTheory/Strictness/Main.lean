import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Strictness.TensorVanishing
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus
open scoped TensorProduct

namespace ArtinGaloisProofs.strict

theorem strict_q (hT : ArtinGalois.TorVanishingStrictness.TorVanishingRegularCokernel) (hF : ArtinGalois.TorVanishingStrictness.QFactsC) (q : ℕ) [Fact q.Prime] : ArtinGalois.AnnulusStrictnessInputs.Strict q := by
  unfold ArtinGalois.AnnulusStrictnessInputs.Strict
  intro hp7 hAS R _ _ _ _hX hdiv r k h
  obtain ⟨hinj, z, hz⟩ := hF q hp7
  obtain ⟨hAS1, hAS2⟩ := hAS
  obtain ⟨Φ, -, hker, hXΦ, -⟩ := hAS1 z hz
  have hXk : PolynomialVariableImage q R ^ k ∈ Ideal.span {PolynomialVariableImage q R} ^ k := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) k
  have hqk : (q : R) ^ k ∈ Ideal.span {PolynomialVariableImage q R} ^ k := by
    obtain ⟨e, he⟩ := hdiv
    rw [he, mul_pow]
    exact Ideal.mul_mem_right _ _ hXk
  have h0 := tmul_zero_of R k r hXk (exists_eq_pow_mul_of_mem_span_pow R k r (mem_of_ιQ R r k h))
  have key := hT q (Q q) hinj (tors_Q hAS2) (exists_decomp_of_X_mul hz Φ hker hXΦ) (R ⧸ Ideal.span {PolynomialVariableImage q R} ^ k) k
    (prime_pow_smul_quotient_eq_zero R k hqk) (X_pow_smul_quotient_eq_zero R k hXk) _ h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 key

end ArtinGaloisProofs.strict

theorem ArtinGalois.TorVanishingStrictness.strictJ_holds : ArtinGalois.TorVanishingStrictness.StrictJ := by
  unfold ArtinGalois.TorVanishingStrictness.StrictJ ArtinGalois.PadicHodgeTateDualityStatements.StrictC
  intro hT hF q _
  exact ArtinGaloisProofs.strict.strict_q hT hF q
