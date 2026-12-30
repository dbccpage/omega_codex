import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.RiemannHypothesisForPairs
import Gln.AutomorphicForms.GeneralLinear.TraceMeans.Statement
import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.SphericalWithoutEigenform
import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TotallyRealAndCM

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedCorollaries_ends
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem main : TraceMeans.RefinedMultiplicityOneStatement → TraceMeans.St_law → SphericalVectors.St_sph → ClassicalMaassForms.SphericalBoundWithoutEigenform → FieldFamilies.FieldFamiliesHold → FieldFamilies.St_QAll → TemperedCorollaries.RiemannHypothesisForPairs → TemperedCorollaries.SphericalComplexParameterBound → ExactTransfers.AllFieldsExactTransfer → TemperedCorollaries.St_Cor := by
  intro rm law sph esph fam qa rhp sphC plA
  have one : ∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, f.Tempered) → C2 k → Corollaries k := by
    intro k _ _ t c2
    have pr : ∀ S : Finset (Pl k), ProductsExactOff S := fun S f g a b ha hb => by
      obtain ⟨Y, -, h, -⟩ := c2 f g
      exact ⟨Y, fun v hv => h v _ _ (ha v hv) (hb v hv)⟩
    have r := fun f : Form k => (t f).2.2.2.1
    refine ⟨pr, rhp k pr r, fun S f g a b ha hb => rm k S f g a b ha hb fun v hv z hz => (Multiset.mem_add.1 hz).elim (r f v _ (ha v hv) z) (r g v _ (hb v hv) z),
      fun S n f a h => law k S (pr S) n f a fun i => ⟨h i, fun v hv => r _ v _ (h i v hv)⟩, fun τ f l hl h z hz => ?_⟩
    have h1 : |z.re| < 1 / 2 := by
      rcases h with ⟨_, h⟩ | ⟨_, h, h'⟩
      · exact (esph sph k τ f l h hl).1 z hz
      · exact sphC k τ f l h h' hl z hz
    obtain ⟨m, hm⟩ := (t f).2.2.2.2.2 τ l hl z hz
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    have h4 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h5 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    rw [show m = 0 by omega] at hm
    simpa using hm
  refine ⟨one, fun h0 hT hS hE k₀ _ _ h k _ _ => ?_⟩
  obtain ⟨-, p2⟩ := plA h0 hT hS hE
  have c := one k (p2 k₀ h k).1 (p2 k₀ h k).2
  refine ⟨c, fun hQ => ?_⟩
  have := (qa _ ((fam h0).1 hE) k (((fam h0).2.2.2 k).2 _ trivial)).2.2.1 hQ
  exact ⟨this, c.2.1 this⟩

end GeneralLinearForms.Proofs₂.TemperedCorollaries_ends
