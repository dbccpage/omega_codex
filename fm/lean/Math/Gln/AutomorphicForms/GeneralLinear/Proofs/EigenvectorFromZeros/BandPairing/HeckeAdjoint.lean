import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.BandIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

structure Gd (v : Pl k) (A : G k m → ℂ) : Prop where
  c : Continuous A
  q : IsInvariantRationalUnipotentFromRow m A
  b : BB A
  K : ∀ x ∈ KO v m, ∀ g, A (g * finitePlaceEmbedding v x) = A g

theorem sum_int (hb : GodementJacquet.BandVolumeFinite) (hl : IdeleLogNormProperties k) (hm : 0 < m) (a b : ℝ) (v : Pl k) (A B : G k m → ℂ) (gA : Gd v A) (gB : Gd v B)
    (s : GL (Fin m) (v.adicCompletion k)) (f : (MulAction.orbit (KO v m) (s : _ ⧸ KO v m)).Finite) :
    bd (fun h => hecke v s A h * B h) a b = ∑ᶠ y ∈ MulAction.orbit (KO v m) (s : _ ⧸ KO v m), BandPairingIntegral a b A B (finitePlaceEmbedding v y.out) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ f]
  simp only [BandPairingIntegral]
  rw [← integral_finsetSum (μ := (qm k m m).restrict (LogDetBand a b)) (f := fun (y : _ ⧸ KO v m) h => A (h * finitePlaceEmbedding v y.out) * B h) _
    fun y _ => integrableOn_translate_mul_logDetBand hb hl hm a b A B gA.c gB.c gA.b gB.b (finitePlaceEmbedding v y.out)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show hecke v s A _ * _ = _
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ f, Finset.sum_mul]

theorem bandPairingIntegral_maximalCompact_biinvariant (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (a b : ℝ) (v : Pl k) (A B : G k m → ℂ) (gA : Gd v A) (gB : Gd v B)
    (hK0 : ∀ x ∈ KO v m, lnd (finitePlaceEmbedding v x : G k m) = 0) (s : GL (Fin m) (v.adicCompletion k)) :
    ∀ x ∈ KO v m, ∀ x' ∈ KO v m, BandPairingIntegral a b A B (finitePlaceEmbedding v (x * s * x')) = BandPairingIntegral a b A B (finitePlaceEmbedding v s) := by
  intro x hx x' hx'
  have h1 : BandPairingIntegral a b A B (finitePlaceEmbedding v (x * s * x')) = BandPairingIntegral a b A B (finitePlaceEmbedding v (x * s)) := by
    refine integral_congr_ae (.of_forall fun g => ?_)
    show A _ * _ = A _ * _
    rw [(finitePlaceEmbedding v).map_mul (x * s), ← mul_assoc, gA.K x' hx']
  rw [h1, (finitePlaceEmbedding v).map_mul, Ib_mul_left_of_invariant hR hT hl a b A B gA.c gB.c gA.q gB.q _ _ (hK0 x hx)
    (fun g => by rw [← map_inv, gB.K _ (inv_mem hx)])]

theorem band_pairing_hecke_adjoint (hb : GodementJacquet.BandVolumeFinite) (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (hm : 0 < m) (a b : ℝ) (v : Pl k)
    (A B : G k m → ℂ) (gA : Gd v A) (gB : Gd v B) (hK0 : ∀ x ∈ KO v m, lnd (finitePlaceEmbedding v x : G k m) = 0)
    (s : GL (Fin m) (v.adicCompletion k)) (f : (MulAction.orbit (KO v m) (s : _ ⧸ KO v m)).Finite)
    (f' : (MulAction.orbit (KO v m) ((s⁻¹ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).Finite)
    (nn : (MulAction.orbit (KO v m) (s : _ ⧸ KO v m)).ncard =
      (MulAction.orbit (KO v m) ((s⁻¹ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).ncard) :
    bd (fun h => hecke v s A h * B h) a b =
      bd (fun h => A h * hecke v s⁻¹ B h) (a + lnd (finitePlaceEmbedding v s : G k m)) (b + lnd (finitePlaceEmbedding v s : G k m)) := by
  have e : (fun h => A h * hecke v s⁻¹ B h) = fun h => hecke v s⁻¹ B h * A h := funext fun h => mul_comm _ _
  rw [e, sum_int hb hl hm a b v A B gA gB s f, sum_int hb hl hm _ _ v B A gB gA s⁻¹ f',
    orbit_sum (KO v m) s (fun y => BandPairingIntegral a b A B (finitePlaceEmbedding v y)) (bandPairingIntegral_maximalCompact_biinvariant hR hT hl a b v A B gA gB hK0 s) f,
    orbit_sum (KO v m) s⁻¹ (fun y => BandPairingIntegral _ _ B A (finitePlaceEmbedding v y)) (bandPairingIntegral_maximalCompact_biinvariant hR hT hl _ _ v B A gB gA hK0 s⁻¹) f', nn,
    Ib_eq_Ib_swap_inv hR hT hl a b A B gA.c gB.c gA.q gB.q, map_inv]

end GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
