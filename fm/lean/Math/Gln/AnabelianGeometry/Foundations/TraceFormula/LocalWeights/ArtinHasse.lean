import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

theorem localWeight_of_artinHasse : DworkTheory.ArtinHasseSplitting → TruncatedExponentialModP := by
  intro h p N _
  obtain ⟨E, ⟨h0, h1⟩, hE⟩ := h p
  have c0 : PowerSeries.coeff 0 E = 1 := by simpa using h0
  have c1 : PowerSeries.coeff 1 E = 1 := by
    have := congrArg (PowerSeries.coeff (0 + 1)) h1
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at this
    have h2 : ¬ ∃ i, 0 = p ^ i := fun ⟨i, hi⟩ => pow_ne_zero i (Fact.out : p.Prime).ne_zero hi.symm
    have h3 : ∃ i, 1 = p ^ i := ⟨0, rfl⟩
    simpa [h0, h2, h3] using this
  refine ⟨∑ n ∈ Finset.range (N + 2), monomial n (PadicInt.toZMod (PowerSeries.coeff n E)), ?_, ?_, ?_⟩
  · simp [coeff_monomial, h0]
  · simp [coeff_monomial, c1]
  intro k R _ _ _ _ _ _ ε x f j t hε hj hf hx hd
  letI : Algebra ℤ_[p] (k ⊗[ZMod p] R) := ((algebraMap (ZMod p) (k ⊗[ZMod p] R)).comp PadicInt.toZMod).toAlgebra
  set E' : (ZMod p)[X] := ∑ n ∈ Finset.range (N + 2), monomial n (PadicInt.toZMod (PowerSeries.coeff n E)) with hE'
  have e1 : ∀ z : k ⊗[ZMod p] R, ∑ n ∈ Finset.range (N + 2), algebraMap ℤ_[p] _ (PowerSeries.coeff n E) * z ^ n = aeval z E' := fun z => by
    rw [hE', map_sum]; simp only [aeval_monomial]; rfl
  have e2 : aeval ((1 : k) ⊗ₜ[ZMod p] ε) E' = (1 : k) ⊗ₜ[ZMod p] aeval ε E' :=
    aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := ZMod p) (A := k)) ε E'
  have := (hE (k ⊗[ZMod p] R) (N + 2)).2 k (Algebra.TensorProduct.includeLeftRingHom.comp WittVector.constantCoeff) x f j t ((1 : k) ⊗ₜ ε)
    (by simp [pow_add, hε]) (by simp only [e1, e2]; simp [hj, Algebra.TensorProduct.one_def]) hf hx hd
    ⟨1, by rw [pow_one, ← map_natCast (algebraMap (ZMod p) _), ZMod.natCast_self, map_zero]⟩
  simp only [e1, e2] at this
  simpa [-map_pow] using this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
