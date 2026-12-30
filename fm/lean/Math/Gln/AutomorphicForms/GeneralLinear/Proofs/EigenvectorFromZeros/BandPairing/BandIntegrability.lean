import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.InverseOrbitSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem logDet_map_mul (hl : IdeleLogNormProperties k) (a b : G k m) : lnd (a * b) = lnd a + lnd b := by
  unfold lnd; rw [map_mul, hl.mul]

theorem logDet_inv₂ (hl : IdeleLogNormProperties k) (a : G k m) : lnd a⁻¹ = -lnd a := by
  have h := logDet_map_mul hl a⁻¹ a
  have h1 := logDet_map_mul hl (1 : G k m) 1
  rw [inv_mul_cancel] at h
  rw [mul_one] at h1
  linarith

theorem logDet_rational_eq_zero (hl : IdeleLogNormProperties k) (γ : GL (Fin m) k) : lnd (rat γ : G k m) = 0 := by
  unfold lnd
  have e : GeneralLinearGroup.det (rat γ : G k m) =
      Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
    ext1
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map]
    exact (RingHom.map_det (algebraMap k (Ad k)) γ.val).symm
  rw [e, hl.rat]

theorem continuous_logDet_of_ideleLogNorm (hl : IdeleLogNormProperties k) : Continuous (lnd : G k m → ℝ) :=
  hl.cont.comp Matrix.GeneralLinearGroup.continuous_det

def LogDetBand (a b : ℝ) : Set (G k m) := {g | lnd g ∈ Set.Icc a b}

theorem meas_B (hl : IdeleLogNormProperties k) (a b : ℝ) : MeasurableSet (LogDetBand a b : Set (G k m)) :=
  (continuous_logDet_of_ideleLogNorm hl).measurable measurableSet_Icc

theorem tr (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (a b : ℝ) (F : G k m → ℂ) (hF : Measurable F)
    (hQ : IsInvariantRationalUnipotentFromRow m F) (y : G k m) :
    ∫ g in LogDetBand a b, F (g * y) ∂qm k m m = ∫ g in LogDetBand (a + lnd y) (b + lnd y), F g ∂qm k m m := by
  set S : Set (G k m) := LogDetBand a b with hSdef
  set S' : Set (G k m) := LogDetBand (a + lnd y) (b + lnd y) with hSdef'
  have hS : MeasurableSet S := meas_B hl a b
  have hS' : MeasurableSet S' := meas_B hl _ _
  have hSy : ∀ g, g * y ∈ S' ↔ g ∈ S := by
    intro g; simp only [hSdef, hSdef', LogDetBand, Set.mem_ofPred_eq, logDet_map_mul hl, Set.mem_Icc, add_le_add_iff_right]
  have hSγ : ∀ γ g, rat γ * g ∈ S' ↔ g ∈ S' := by
    intro γ g; simp only [hSdef', LogDetBand, Set.mem_ofPred_eq, logDet_map_mul hl, logDet_rational_eq_zero hl, zero_add]
  have hF0m : Measurable (S'.indicator F) := hF.indicator hS'
  have hQ0 : IsInvariantRationalUnipotentFromRow m (S'.indicator F) := by
    intro γ g hγ
    by_cases hg : g ∈ S'
    · rw [Set.indicator_of_mem ((hSγ γ g).2 hg), Set.indicator_of_mem hg, hQ γ g hγ]
    · rw [Set.indicator_of_notMem (fun h => hg ((hSγ γ g).1 h)), Set.indicator_of_notMem hg]
  have h1 : (fun g => S'.indicator F (g * y)) = S.indicator (fun g => F (g * y)) := by
    funext g; simp only [Set.indicator, hSy]
  rw [← integral_indicator hS, ← integral_indicator hS', ← h1]
  have := (hT (G k m) (G k m) (qm k m m) (qm k m m) (fun g => S'.indicator F (g * y)) (S'.indicator F) 1 one_pos
    (hF0m.comp (continuous_mul_const y).measurable) hF0m (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (hR k m m (h ∘ S'.indicator F) (hh.comp hF0m) (fun γ g hγ => by
        simp only [Function.comp, hQ0 γ g hγ])).1 y)).2
  rw [this, Complex.ofReal_one, one_mul]

def BB (A : G k m → ℂ) : Prop := ∀ a b : ℝ, ∃ C, ∀ h, lnd h ∈ Set.Icc a b → ‖A h‖ ≤ C

def BandPairingIntegral (a b : ℝ) (A B : G k m → ℂ) (y : G k m) : ℂ := ∫ h in LogDetBand a b, A (h * y) * B h ∂qm k m m

theorem rationalInvariant_mul_right {A : G k m → ℂ} (hA : IsInvariantRationalUnipotentFromRow m A) (y : G k m) : IsInvariantRationalUnipotentFromRow m fun g => A (g * y) :=
  fun γ g hγ => by show A (_ * _ * _) = A (_ * _); rw [mul_assoc, hA γ _ hγ]

theorem Ib_eq_Ib_swap_inv (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (a b : ℝ) (A B : G k m → ℂ) (cA : Continuous A) (cB : Continuous B)
    (qA : IsInvariantRationalUnipotentFromRow m A) (qB : IsInvariantRationalUnipotentFromRow m B) (y : G k m) : BandPairingIntegral a b A B y = BandPairingIntegral (a + lnd y) (b + lnd y) B A y⁻¹ := by
  have := tr hR hT hl a b (fun g => B (g * y⁻¹) * A g) ((cB.comp (continuous_mul_const _)).mul cA).measurable
    (fun γ g hγ => by simp only [rationalInvariant_mul_right qB y⁻¹ γ g hγ, qA γ g hγ]) y
  rw [BandPairingIntegral, BandPairingIntegral, ← this]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show _ = B (g * y * y⁻¹) * A (g * y)
  rw [mul_inv_cancel_right, mul_comm]

theorem Ib_mul_left_of_invariant (hR : St_right) (hT : St_trans) (hl : IdeleLogNormProperties k) (a b : ℝ) (A B : G k m → ℂ) (cA : Continuous A) (cB : Continuous B)
    (qA : IsInvariantRationalUnipotentFromRow m A) (qB : IsInvariantRationalUnipotentFromRow m B) (x y : G k m) (hx : lnd x = 0) (hB : ∀ g, B (g * x⁻¹) = B g) :
    BandPairingIntegral a b A B (x * y) = BandPairingIntegral a b A B y := by
  have := tr hR hT hl a b (fun g => A (g * y) * B g) ((cA.comp (continuous_mul_const _)).mul cB).measurable
    (fun γ g hγ => by simp only [rationalInvariant_mul_right qA y γ g hγ, qB γ g hγ]) x
  rw [hx, add_zero, add_zero] at this
  rw [BandPairingIntegral, BandPairingIntegral, ← this]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show _ = A (g * x * y) * B (g * x)
  rw [← hB (g * x), mul_inv_cancel_right, mul_assoc]

theorem integrableOn_translate_mul_logDetBand (hb : GodementJacquet.BandVolumeFinite) (hl : IdeleLogNormProperties k) (hm : 0 < m) (a b : ℝ) (A B : G k m → ℂ) (cA : Continuous A) (cB : Continuous B)
    (bA : BB A) (bB : BB B) (y : G k m) : IntegrableOn (fun h => A (h * y) * B h) (LogDetBand a b) (qm k m m) := by
  obtain ⟨C1, h1⟩ := bA (a + lnd y) (b + lnd y)
  obtain ⟨C2, h2⟩ := bB a b
  refine Measure.integrableOn_of_bounded (M := C1 * C2) ((hb k m hm).1 a b).ne
    ((cA.comp (continuous_mul_const _)).mul cB).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (meas_B hl a b)).2 (.of_forall fun h hh => ?_)
  have hh' : lnd h ∈ Set.Icc a b := hh
  rw [norm_mul]
  have e1 := h1 (h * y) (by rw [logDet_map_mul hl]; exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩)
  exact mul_le_mul e1 (h2 h hh') (norm_nonneg _) ((norm_nonneg _).trans e1)

end GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
