import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.FrobeniusElementStatementKey

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm)
open NumberField IsDedekindDomain Polynomial
noncomputable section
set_option autoImplicit false

section
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K] {Ω : Type} [Field Ω] [Algebra K Ω]
  {ι : Kb k →+* Ω}

def dn_L0 (hι : IsEmbeddingOverBase K ι) : IntermediateField k (Kb k) :=
  Subfield.toIntermediateField ((algebraMap K Ω).fieldRange.comap ι) fun x => ⟨algebraMap k K x, (hι x).symm⟩

theorem dn_mem_L0 (hι : IsEmbeddingOverBase K ι) (z : Kb k) : z ∈ dn_L0 hι ↔ ∃ c : K, algebraMap K Ω c = ι z := Iff.rfl

theorem decompositionGroup_eq_fixingSubgroup (hι : IsEmbeddingOverBase K ι) : EmbeddingDecompositionGroup K ι = (dn_L0 hι).fixingSubgroup := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h z ⟨c, hc⟩
    exact h z c hc.symm
  · intro h z c hc
    exact h z ⟨c, hc.symm⟩
end

theorem dn_le_one {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {K : Type} [Field K]
    [Algebra k K] {w : Valuation K (WithZero (Multiplicative ℤ))} (hw : Imm v K w) (c : K)
    (hc : IsIntegral ℤ c) : w c ≤ 1 := by
  have hint : ∀ n : ℤ, w (Int.castRingHom K n) ≤ 1 := fun n => by
    have h1 : (Int.castRingHom K n) = algebraMap k K ((n : 𝓞 k) : k) := by simp
    rw [h1, hw.1]
    exact v.valuation_le_one (K := k) (n : 𝓞 k)
  let φ : ℤ →+* w.integer := (Int.castRingHom K).codRestrict w.integer hint
  obtain ⟨f, hm, hf⟩ := hc
  have hI : IsIntegral w.integer c := by
    refine ⟨f.map φ, hm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap w.integer K).comp φ = algebraMap ℤ K := RingHom.ext fun n => by simp [φ]
    rw [this]
    exact hf
  exact (Valuation.integer.integers w).mem_of_integral hI

end
end AbsoluteGrothendieck.GenusZeroProLGluing
