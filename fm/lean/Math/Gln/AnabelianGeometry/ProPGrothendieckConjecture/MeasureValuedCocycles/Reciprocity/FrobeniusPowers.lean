import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise

theorem frobenius_pow_smul_sub_pow_absNorm_pow_mem {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {g : Ω ≃ₐ[K] Ω} {q : Ideal (𝓞 Ω)} (h : IsFrobeniusElementAt g q) (k : ℕ) (z : 𝓞 Ω) :
    g ^ k • z - z ^ Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ k ∈ q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Ideal.Quotient.eq] at ih ⊢
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (h _), map_pow, ih, pow_succ, pow_mul, ← map_pow]

theorem normFrobeniusCompatibility_of : FrobeniusElementProperties → NormFrobeniusCompatibility := by
  intro hF K Ω _ _ _ _ _ E _ A _ m ψ d hd
  refine ⟨fun g q hq hm hg => ?_, fun I hI => idealExtension_eq_of_map_mul (fun q => om d (Ideal.relNorm (𝓞 K) q)) (by simp only [Ideal.relNorm_top, idealExtension_top₂]) (fun I J hI hJ => ?_) hI⟩
  · obtain ⟨φ, hφ⟩ := (hF K Ω).1 q hq
    have hi := ((hF K Ω).2 A m ψ).1 ⟨d, hd⟩ q hq hm
    set v := q.comap (algebraMap (𝓞 K) (𝓞 Ω)) with hv
    set Q := q.comap (algebraMap (𝓞 E) (𝓞 Ω)) with hQ
    have hvm : v.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
    have : Q.LiesOver v := ⟨by ext a; exact Iff.rfl⟩
    obtain ⟨f, hf⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime Q v
    have hN : Ideal.absNorm Q = Ideal.absNorm v ^ f := by rw [← Ideal.absNorm_relNorm (𝓞 K), hf, map_pow]
    have h1 : rs E g * (φ ^ f)⁻¹ ∈ q.inertia (Ω ≃ₐ[K] Ω) := fun z => by
      have := q.sub_mem (hg ((φ ^ f)⁻¹ • z)) (frobenius_pow_smul_sub_pow_absNorm_pow_mem hφ f ((φ ^ f)⁻¹ • z))
      rw [← hQ, ← hv, hN, sub_sub_sub_cancel_right, smul_inv_smul, ← galoisRestrictScalars_smul, ← mul_smul] at this
      exact this
    have h2 := hi h1
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_pow, ← hd φ q hq hm hφ] at h2
    simp only [hf, idealExtension_pow, om_of_isMaximal d hvm]
    exact h2.symm
  · simp only [map_mul]
    exact idealExtension_mul₂ d (mt Ideal.relNorm_eq_bot_iff.1 hI) (mt Ideal.relNorm_eq_bot_iff.1 hJ)
end ProPGrothendieck.MeasureValuedCocycles
