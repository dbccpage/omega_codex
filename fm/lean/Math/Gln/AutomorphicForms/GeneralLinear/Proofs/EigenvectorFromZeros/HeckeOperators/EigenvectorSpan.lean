import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.FixedVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.TranslateProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.LocalLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters (act_finset_sum act_single)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem partialScalar_zero₂ {A : Type} [CommRing A] (t : Aˣ) : (blockScalarDiagonal 0 t : GL (Fin n) A) = 1 := by
  ext a b
  simp [blockScalarDiagonal, Matrix.one_apply]

theorem hecke_zero (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (φ : G k n → ℂ)
    (hφ : ∀ κ ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g) (g : G k n) : hecke v (blockScalarDiagonal 0 ϖ) φ g = φ g := by
  unfold hecke
  rw [partialScalar_zero₂]
  have ho : MulAction.orbit (KO v n) ((1 : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n) =
      {((1 : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n)} := by
    ext h
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨κ, hκ⟩, rfl⟩
      show (κ • ((1 : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n)) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
      simpa using inv_mem hκ
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [ho, finsum_mem_singleton]
  have h1 : (((1 : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n)).out ∈ KO v n := by
    have h2 : ((((1 : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n)).out : _ ⧸ KO v n) =
        ((1 : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n) := QuotientGroup.out_eq' _
    rw [QuotientGroup.eq] at h2
    simpa using inv_mem h2
  exact hφ _ h1 g

def mu (H : DoubleCosetFiniteUnion) (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) (c : ℂ) : G k n →₀ ℂ :=
  ∑ a ∈ (H k v n t).toFinset, Finsupp.single (finitePlaceEmbedding v a.out) 1 + Finsupp.single 1 (-c)

theorem act_mu (H : DoubleCosetFiniteUnion) (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) (c : ℂ) (F : G k n → ℂ) :
    act (mu H v t c) F = hk H v t F - c • F := by
  funext g
  have e : act (mu H v t c) F g = act (∑ a ∈ (H k v n t).toFinset, Finsupp.single (finitePlaceEmbedding v a.out : G k n) (1 : ℂ)) F g + act (Finsupp.single 1 (-c)) F g := by
    unfold mu act
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
  rw [e, act_finset_sum, act_single, mul_one]
  simp only [act_single, one_mul]
  unfold hk
  rw [Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [rightTranslationMap_apply]
  ring

theorem mu_on (c₀ : St_cmp) (H : DoubleCosetFiniteUnion) (v : Pl k) (t : GL (Fin n) (v.adicCompletion k)) (c : ℂ) : ∀ y ∈ (mu H v t c).support, IsTrivialOffPlaces {v} y := by
  intro y hy
  rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
  · have h1 := Finsupp.support_finsetSum h
    rw [Finset.mem_biUnion] at h1
    obtain ⟨a, _, h1⟩ := h1
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
    exact on_j c₀ v _
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exact on_one _

theorem kill (H : DoubleCosetFiniteUnion) (hcmG : HeckeGeneratorCommutesWithAll) (avK : FixedVectorInSphericalHeckeSpan) (v : Pl k) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {i : ℕ} (hi : i ≤ n) {ψ : G k n → ℂ} (hψ : IsFixedByLocalMaximalCompact v ψ)
    {c : ℂ} (he : hk H v (blockScalarDiagonal i ϖ) ψ = c • ψ) {φ' : G k n → ℂ} (h : φ' ∈ spn {v} ψ) (h' : IsFixedByLocalMaximalCompact v φ') : hk H v (blockScalarDiagonal i ϖ) φ' - c • φ' = 0 := by
  have hs : Submodule.span ℂ {θ | ∃ t, θ = hecke v t ψ} ≤ LinearMap.ker (hk H v (blockScalarDiagonal i ϖ) - c • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hk_eq, (hcmG k n v ϖ i t ψ hϖ hi hψ).2, ← hk_eq H v (blockScalarDiagonal i ϖ), he, ← hk_eq H v t,
      ← hk_eq H v t, map_smul, sub_self]
  exact hs (avK k n v ψ φ' hψ h h')

end GeneralLinearForms.Proofs₂.SphericalHeckeEigenvector
