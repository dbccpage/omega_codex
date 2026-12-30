import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.PrescribedInertiaDegree
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.InfinitelyManySplitPrimes
set_option autoImplicit false
open NumberField IsDedekindDomain Ideal

theorem ArtinGalois.EL.prescribed_splitting_fields_holds : ArtinGalois.EL.PrescribedLocalFields := by
  refine ⟨fun l f hf => ?_, fun L _ => ArtinGaloisProofs.SplitPrimesGaloisFields.split_inf L⟩
  set J := l.asIdeal.under ℤ with hJdef
  have hJ0 : J ≠ ⊥ := fun h => l.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)
  have hJs : span {((Ideal.absNorm J : ℕ) : ℤ)} = J := Int.ideal_span_absNorm_eq_self J
  set p := Ideal.absNorm J
  have hp0 : (p : ℤ) ≠ 0 := by
    intro h
    rw [h, span_singleton_eq_bot.2 rfl] at hJs
    exact hJ0 hJs.symm
  have hp : p.Prime := by
    have h1 : (span {(p : ℤ)}).IsPrime := by rw [hJs]; infer_instance
    exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime hp0).1 h1)
  haveI := Fact.mk hp
  obtain ⟨C, hC, h1, h2, h3⟩ := ArtinGaloisProofs.SplitPrimesGaloisFields.cyc_core p f hf
  refine ⟨C, hC, h1, h2, fun u hu => ?_⟩
  haveI : u.asIdeal.LiesOver (span {(p : ℤ)}) := by
    constructor
    rw [hJs, hJdef, ← hu]
    exact (Ideal.under_under (A := ℤ) (B := 𝓞 ℚ) u.asIdeal).symm
  obtain ⟨e, f'⟩ := h3 u.asIdeal
  rw [← ArtinGaloisProofs.SplitPrimesGaloisFields.ram_z, ← ArtinGaloisProofs.SplitPrimesGaloisFields.inr_z _ _ u.ne_bot]
  exact ⟨e, f'⟩
