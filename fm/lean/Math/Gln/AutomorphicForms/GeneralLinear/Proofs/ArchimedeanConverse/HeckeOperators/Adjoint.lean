import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FourierWhittakerDifference
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.ElementarySymmetricAdjoint

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorAnnihilation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition
open GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint (logDet_map_mul logDet_inv₂ logDet_rational_eq_zero continuous_logDet_of_ideleLogNorm LogDetBand meas_B tr rationalInvariant_mul_right BandPairingIntegral Ib_eq_Ib_swap_inv Ib_mul_left_of_invariant orb_fin bd_c)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem tr_int (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (a b : ℝ) (F : G k m → ℂ) (hF : Measurable F)
    (hQ : IsInvariantRationalUnipotentFromRow m F) (y : G k m) :
    IntegrableOn (fun g => F (g * y)) (LogDetBand a b) (qm k m m) ↔ IntegrableOn F (LogDetBand (a + lnd y) (b + lnd y)) (qm k m m) := by
  set S : Set (G k m) := LogDetBand a b with hSdef
  set S' : Set (G k m) := LogDetBand (a + lnd y) (b + lnd y) with hSdef'
  have hS : MeasurableSet S := meas_B hl a b
  have hS' : MeasurableSet S' := meas_B hl _ _
  have hSy : ∀ g, g * y ∈ S' ↔ g ∈ S := by
    intro g; simp only [hSdef, hSdef', GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint.LogDetBand, Set.mem_ofPred_eq, logDet_map_mul hl, Set.mem_Icc, add_le_add_iff_right]
  have hSγ : ∀ γ g, rat γ * g ∈ S' ↔ g ∈ S' := by
    intro γ g; simp only [hSdef', GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint.LogDetBand, Set.mem_ofPred_eq, logDet_map_mul hl, logDet_rational_eq_zero hl, zero_add]
  have hF0m : Measurable (S'.indicator F) := hF.indicator hS'
  have hQ0 : IsInvariantRationalUnipotentFromRow m (S'.indicator F) := by
    intro γ g hγ
    by_cases hg : g ∈ S'
    · rw [Set.indicator_of_mem ((hSγ γ g).2 hg), Set.indicator_of_mem hg, hQ γ g hγ]
    · rw [Set.indicator_of_notMem (fun h => hg ((hSγ γ g).1 h)), Set.indicator_of_notMem hg]
  have h1 : (fun g => S'.indicator F (g * y)) = S.indicator (fun g => F (g * y)) := by
    funext g; simp only [Set.indicator, hSy]
  rw [← integrable_indicator_iff hS, ← integrable_indicator_iff hS', ← h1]
  exact (hT (G k m) (G k m) (qm k m m) (qm k m m) (fun g => S'.indicator F (g * y)) (S'.indicator F) 1 one_pos
    (hF0m.comp (continuous_mul_const y).measurable) hF0m (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (hR k m m (h ∘ S'.indicator F) (hh.comp hF0m) (fun γ g hγ => by
        simp only [Function.comp, hQ0 γ g hγ])).1 y)).1

structure Gd (v : Pl k) (A : G k m → ℂ) : Prop where
  c : Continuous A
  q : IsInvariantRationalUnipotentFromRow m A
  K : ∀ x ∈ KO v m, ∀ g, A (g * finitePlaceEmbedding v x) = A g

def PI (A B : G k m → ℂ) : Prop := ∀ (a b : ℝ) (y : G k m), IntegrableOn (fun h => A (h * y) * B h) (LogDetBand a b) (qm k m m)

theorem locallyIntegrable_rightTranslate (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) {A : G k m → ℂ} (cA : Continuous A) (qA : IsInvariantRationalUnipotentFromRow m A) (lA : IntegrableOnDetBands A) (y : G k m) :
    IntegrableOnDetBands fun h => A (h * y) := fun a b => (tr_int hR hT hl a b A cA.measurable qA y).2 (lA _ _)

theorem pi1 (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) {A B : G k m → ℂ} (cA : Continuous A) (qA : IsInvariantRationalUnipotentFromRow m A) (lA : IntegrableOnDetBands A)
    (cB : Continuous B) (bB : ∃ C, ∀ h, ‖B h‖ ≤ C) : PI A B := fun a b y => by
  obtain ⟨C, hC⟩ := bB
  exact Integrable.mul_bdd (c := C) (locallyIntegrable_rightTranslate hR hT hl cA qA lA y a b) cB.aestronglyMeasurable (.of_forall hC)

theorem pi2 {A B : G k m → ℂ} (lA : IntegrableOnDetBands A) (cB : Continuous B) (bB : ∃ C, ∀ h, ‖B h‖ ≤ C) : PI B A := fun a b y => by
  obtain ⟨C, hC⟩ := bB
  exact Integrable.bdd_mul (c := C) (lA a b) (cB.comp (continuous_mul_const y)).aestronglyMeasurable (.of_forall fun h => hC _)

theorem sum_int (a b : ℝ) (v : Pl k) (A B : G k m → ℂ) (hI : PI A B)
    (s : GL (Fin m) (v.adicCompletion k)) (f : (MulAction.orbit (KO v m) (s : _ ⧸ KO v m)).Finite) :
    bd (fun h => hecke v s A h * B h) a b = ∑ᶠ y ∈ MulAction.orbit (KO v m) (s : _ ⧸ KO v m), BandPairingIntegral a b A B (finitePlaceEmbedding v y.out) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ f]
  simp only [BandPairingIntegral]
  rw [← integral_finsetSum (μ := (qm k m m).restrict (LogDetBand a b)) (f := fun (y : _ ⧸ KO v m) h => A (h * finitePlaceEmbedding v y.out) * B h) _
    fun y _ => hI a b (finitePlaceEmbedding v y.out)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show hecke v s A _ * _ = _
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ f, Finset.sum_mul]

theorem bandIntegral_doubleCoset_invariant (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (a b : ℝ) (v : Pl k) (A B : G k m → ℂ) (gA : Gd v A) (gB : Gd v B)
    (hK0 : ∀ x ∈ KO v m, lnd (finitePlaceEmbedding v x : G k m) = 0) (s : GL (Fin m) (v.adicCompletion k)) :
    ∀ x ∈ KO v m, ∀ x' ∈ KO v m, BandPairingIntegral a b A B (finitePlaceEmbedding v (x * s * x')) = BandPairingIntegral a b A B (finitePlaceEmbedding v s) := by
  intro x hx x' hx'
  have h1 : BandPairingIntegral a b A B (finitePlaceEmbedding v (x * s * x')) = BandPairingIntegral a b A B (finitePlaceEmbedding v (x * s)) := by
    refine integral_congr_ae (.of_forall fun g => ?_)
    show A _ * _ = A _ * _
    rw [(finitePlaceEmbedding v).map_mul (x * s), ← mul_assoc, gA.K x' hx']
  rw [h1, (finitePlaceEmbedding v).map_mul, Ib_mul_left_of_invariant hR hT hl a b A B gA.c gB.c gA.q gB.q _ _ (hK0 x hx)
    (fun g => by rw [← map_inv, gB.K _ (inv_mem hx)])]

theorem pairing_band_hecke_adjoint (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (a b : ℝ) (v : Pl k)
    (A B : G k m → ℂ) (gA : Gd v A) (gB : Gd v B) (hI : PI A B) (hI' : PI B A) (hK0 : ∀ x ∈ KO v m, lnd (finitePlaceEmbedding v x : G k m) = 0)
    (s : GL (Fin m) (v.adicCompletion k)) (f : (MulAction.orbit (KO v m) (s : _ ⧸ KO v m)).Finite)
    (f' : (MulAction.orbit (KO v m) ((s⁻¹ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).Finite)
    (nn : (MulAction.orbit (KO v m) (s : _ ⧸ KO v m)).ncard =
      (MulAction.orbit (KO v m) ((s⁻¹ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).ncard) :
    bd (fun h => hecke v s A h * B h) a b =
      bd (fun h => A h * hecke v s⁻¹ B h) (a + lnd (finitePlaceEmbedding v s : G k m)) (b + lnd (finitePlaceEmbedding v s : G k m)) := by
  have e : (fun h => A h * hecke v s⁻¹ B h) = fun h => hecke v s⁻¹ B h * A h := funext fun h => mul_comm _ _
  rw [e, sum_int a b v A B hI s f, sum_int _ _ v B A hI' s⁻¹ f',
    orbit_sum (KO v m) s (fun y => BandPairingIntegral a b A B (finitePlaceEmbedding v y)) (bandIntegral_doubleCoset_invariant hR hT hl a b v A B gA gB hK0 s) f,
    orbit_sum (KO v m) s⁻¹ (fun y => BandPairingIntegral _ _ B A (finitePlaceEmbedding v y)) (bandIntegral_doubleCoset_invariant hR hT hl _ _ v B A gB gA hK0 s⁻¹) f', nn,
    Ib_eq_Ib_swap_inv hR hT hl a b A B gA.c gB.c gA.q gB.q, map_inv]

end GeneralLinearForms.Proofs₂.HeckeOperatorAnnihilation
