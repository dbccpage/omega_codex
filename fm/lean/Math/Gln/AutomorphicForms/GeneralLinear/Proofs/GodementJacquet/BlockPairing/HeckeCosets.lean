import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.FirstBlockHecke
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.HeckeOrbits
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.KernelIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem orb_rep {H : Type} [Group H] (K : Subgroup H) (t : H) (h : H ⧸ K) (hh : h ∈ MulAction.orbit K (t : H ⧸ K)) :
    ∃ κ ∈ K, ∃ κ' ∈ K, h.out = κ * t * κ' := by
  obtain ⟨⟨κ, hκ⟩, rfl⟩ := hh
  refine ⟨κ, hκ, (κ * t)⁻¹ * ((⟨κ, hκ⟩ : K) • (t : H ⧸ K)).out, ?_, by group⟩
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  exact (MulAction.Quotient.smul_mk K κ t).symm

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem logNormDet_heckeCoset_out (hC : AdelicGLComponentProperties k m) (hL : IdeleLogNormProperties k) (hb : AdeleComponentProperties k) {v : Pl k} {p : ℕ} (hp : p ≤ m)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (h : GL (Fin m) (v.adicCompletion k) ⧸ KO v m)
    (hh : h ∈ MulAction.orbit (KO v m) ((blockScalarDiagonal p ϖ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)) :
    lnd (finitePlaceEmbedding v h.out : G k m) = -(p : ℝ) * Real.log (q v) := by
  obtain ⟨κ, hκ, κ', hκ', he⟩ := orb_rep _ _ _ hh
  rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed hC hL, he]
  have hv : Valued.v (GeneralLinearGroup.det (κ * blockScalarDiagonal p ϖ * κ')).val = WithZero.exp (-(p : ℤ)) := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL _ hκ,
      GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL _ hκ', GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_dia_uniformizer hp hϖ]
    simp
  rw [((hb.nrm v _).2.1 p).1 hv, Real.log_zpow]
  push_cast; ring

theorem logNormDet_eq_zero_of_mem_maximalCompact (hC : AdelicGLComponentProperties k m) (hL : IdeleLogNormProperties k) (hb : AdeleComponentProperties k) {v : Pl k} (κ : GL (Fin m) (v.adicCompletion k))
    (hκ : κ ∈ KO v m) : lnd (finitePlaceEmbedding v κ : G k m) = 0 := by
  rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed hC hL, ((hb.nrm v _).2.1 0).1 (GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL _ hκ)]
  simp

theorem partialScalar_zero₄ {A : Type} [CommRing A] (t : Aˣ) : (blockScalarDiagonal 0 t : GL (Fin m) A) = 1 := by
  ext a b
  simp [blockScalarDiagonal, Matrix.one_apply]

theorem hecke_zero (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (φ : G k m → ℂ)
    (hφ : ∀ κ ∈ KO v m, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g) (g : G k m) : hecke v (blockScalarDiagonal 0 ϖ) φ g = φ g := by
  unfold hecke
  rw [partialScalar_zero₄]
  have ho : MulAction.orbit (KO v m) ((1 : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m) =
      {((1 : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)} := by
    ext h
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨κ, hκ⟩, rfl⟩
      show (κ • ((1 : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
      simpa using inv_mem hκ
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [ho, finsum_mem_singleton]
  have h1 : (((1 : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).out ∈ KO v m := by
    have h2 : ((((1 : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).out : _ ⧸ KO v m) =
        ((1 : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m) := QuotientGroup.out_eq' _
    rw [QuotientGroup.eq] at h2
    simpa using inv_mem h2
  exact hφ _ h1 g

end
end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
