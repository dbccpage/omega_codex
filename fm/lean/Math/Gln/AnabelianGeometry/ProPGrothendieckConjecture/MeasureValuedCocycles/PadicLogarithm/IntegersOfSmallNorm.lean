import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem norm_embedding_ringOfIntegers_le_one₂ (τ : K →+* ℂ_[p]) (z : 𝓞 K) : ‖τ z‖ ≤ 1 := by
  have h : IsIntegral ℤ (τ z) := by convert map_isIntegral_int τ z.isIntegral_coe using 1; exact Subsingleton.elim _ _
  have := (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral h.tower_top
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem padicComplex_norm_prime₇ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

def olI (τ : K →+* ℂ_[p]) (ε : ℝ) (h : 0 < ε) : Ideal (𝓞 K) where
  carrier := {z | ‖τ z‖ < ε}
  zero_mem' := by simpa using h
  add_mem' {a b} ha hb := by
    change ‖τ ((a : K) + b)‖ < ε
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' c z hz := by
    change ‖τ ((c : K) * z)‖ < ε
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_embedding_ringOfIntegers_le_one₂ τ c)).trans_lt hz

theorem Ov_olI_one (τ : K →+* ℂ_[p]) : IsPlaceOfEmbedding₃ τ (olI τ 1 one_pos) := fun _ => Iff.rfl

theorem ideal_of_embedding_unique {τ : K →+* ℂ_[p]} {v w : Ideal (𝓞 K)} (h : IsPlaceOfEmbedding₃ τ v) (h' : IsPlaceOfEmbedding₃ τ w) : v = w := Ideal.ext fun z => (h z).trans (h' z).symm

theorem norm_embedding_eq_one_of_notMem₂ {τ : K →+* ℂ_[p]} {v : Ideal (𝓞 K)} (h : IsPlaceOfEmbedding₃ τ v) {z : 𝓞 K} (hz : z ∉ v) : ‖τ z‖ = 1 := (norm_embedding_ringOfIntegers_le_one₂ τ z).antisymm (not_lt.1 (mt (h z).2 hz))

theorem isMaximal_and_prime_mem_of_embedding {τ : K →+* ℂ_[p]} {v : Ideal (𝓞 K)} (h : IsPlaceOfEmbedding₃ τ v) : v.IsMaximal ∧ (p : 𝓞 K) ∈ v := by
  have hp := (Fact.out : p.Prime)
  have h1 : (p : 𝓞 K) ∈ v := (h _).2 (by
    have : ((p : 𝓞 K) : K) = p := map_natCast (algebraMap (𝓞 K) K) p
    rw [this, map_natCast, padicComplex_norm_prime₇]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have h2 : v.IsPrime := ⟨fun e => by simpa using (h 1).1 (e ▸ Submodule.mem_top), fun {a b} e => by
    by_contra! n
    have : ‖τ ((a : K) * b)‖ < 1 := (h _).1 e
    rw [map_mul, norm_mul, norm_embedding_eq_one_of_notMem₂ h n.1, norm_embedding_eq_one_of_notMem₂ h n.2] at this
    simp at this⟩
  refine ⟨CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) v (Ideal.IsPrime.isMaximal inferInstance fun e => ?_), h1⟩
  have : (p : ℤ) ∈ v.comap (algebraMap ℤ (𝓞 K)) := by simpa [Ideal.mem_comap] using h1
  rw [e] at this
  simpa [hp.ne_zero] using this

theorem norm_eq_one_of_Cp_span (τ : K →+* ℂ_[p]) {x : 𝓞 K} (hx : IsNonzeroCoprimeIdeal p (Ideal.span {x})) : ‖τ x‖ = 1 :=
  norm_embedding_eq_one_of_notMem₂ (Ov_olI_one τ) fun e => (idealCoprime_iff.1 hx).2 _ (isMaximal_and_prime_mem_of_embedding (Ov_olI_one τ)).1 ((Ideal.span_singleton_le_iff_mem _).2 e) (isMaximal_and_prime_mem_of_embedding (Ov_olI_one τ)).2

theorem exists_pow_norm_embedding_lt [NumberField K] {τ : K →+* ℂ_[p]} {v : Ideal (𝓞 K)} (h : IsPlaceOfEmbedding₃ τ v) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ∀ z ∈ v ^ k, ‖τ (z : 𝓞 K)‖ < ε := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (J := olI τ ε hε) (fun z hz => ?_) (IsNoetherian.noetherian v)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ((h z).1 hz)
  refine ⟨n, ?_⟩
  change ‖τ (algebraMap (𝓞 K) K (z ^ n))‖ < ε
  rwa [map_pow, map_pow, norm_pow]
end ProPGrothendieck.MeasureValuedCocycles
