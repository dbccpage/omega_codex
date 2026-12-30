import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIdentityPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def IsContinuousBoundedAlong (g : G k (m + 1)) (F : G k (m + 1) → ℂ) : Prop := Continuous F ∧ ∀ b : ℝ, ∃ C, ∀ h : G k m, lnd h ≤ b → ‖F (uh h * g)‖ ≤ C

theorem PB_translate_uh_jFin (hcm : St_cmp) (hln : AllIdeleLogNormProperties) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : Ofs S g) {v : Pl k} (hv : v ∈ S) (x : GL (Fin m) (v.adicCompletion k))
    {F : G k (m + 1) → ℂ} (hF : IsContinuousBoundedAlong g F) : IsContinuousBoundedAlong g fun y => F (y * uh (finitePlaceEmbedding v x)) := by
  refine ⟨hF.1.comp (continuous_id.mul continuous_const), fun b => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 (b + lnd (finitePlaceEmbedding v x : G k m))
  refine ⟨C, fun h hh => ?_⟩
  simp only
  rw [mul_assoc, commute_adelicBlockEmbed_localEmbed hcm hg hv, ← mul_assoc, ← map_mul]
  exact hC _ (by rw [logDet_mul₄ hln]; linarith)

theorem PB_linear_combination {ι : Type} {g : G k (m + 1)} (s : Finset ι) (c : ι → ℂ) (F : ι → G k (m + 1) → ℂ) (h : ∀ x ∈ s, IsContinuousBoundedAlong g (F x)) :
    IsContinuousBoundedAlong g fun y => ∑ x ∈ s, c x * F x y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, fun b => ⟨0, fun h _ => by simp⟩⟩
  | insert i s hi ih =>
    obtain ⟨c1, b1⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨c2, b2⟩ := h i (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hi]
    refine ⟨(continuous_const.mul c2).add c1, fun b => ?_⟩
    obtain ⟨C1, h1⟩ := b1 b
    obtain ⟨C2, h2⟩ := b2 b
    refine ⟨‖c i‖ * C2 + C1, fun y hy => (norm_add_le _ _).trans (add_le_add ?_ (h1 y hy))⟩
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h2 y hy) (norm_nonneg _)

variable [AdeleTopologyProperties k]

theorem measurableSet_logDet_band (hln : AllIdeleLogNormProperties) (a b : ℝ) : MeasurableSet {h : G k m | lnd h ∈ Set.Icc a b} :=
  (isClosed_Icc.preimage (continuous_logDet₃ hln)).measurableSet

theorem integrableOn_band_of_PB (hband : GodementJacquet.BandVolumeFinite) (hln : AllIdeleLogNormProperties) (h0 : 0 < m) {g : G k (m + 1)} {F : G k (m + 1) → ℂ} (hF : IsContinuousBoundedAlong g F) {φ : G k m → ℂ} (hφ : Continuous φ)
    (hb : ∃ C, ∀ h, ‖φ h‖ ≤ C) (a b : ℝ) : IntegrableOn (fun h => F (uh h * g) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m) := by
  obtain ⟨C, hC⟩ := hF.2 b
  obtain ⟨C', hC'⟩ := hb
  refine Measure.integrableOn_of_bounded (M := C * C') ((hband k m h0).1 a b).ne ?_ ?_
  · exact ((hF.1.comp (continuous_adelicBlockEmbed.mul continuous_const)).mul hφ).aestronglyMeasurable
  · refine (ae_restrict_iff' (measurableSet_logDet_band hln a b)).2 (Filter.Eventually.of_forall fun h hh => ?_)
    rw [norm_mul]
    exact mul_le_mul (hC h hh.2) (hC' h) (norm_nonneg _) ((norm_nonneg _).trans (hC h hh.2))

theorem bd_sum {g : G k (m + 1)} {φ : G k m → ℂ} (a b : ℝ) {N : ℕ} (p : Fin N → Prop) [∀ i, Decidable (p i)] (s : Fin N → ℂ) (Tf : Fin N → G k (m + 1) → ℂ)
    (hI : ∀ i, p i → IntegrableOn (fun h => Tf i (uh h * g) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m)) :
    bd (fun h => (∑ i, if p i then s i * Tf i (uh h * g) else 0) * φ h) a b = ∑ i, if p i then s i * bd (fun h => Tf i (uh h * g) * φ h) a b else 0 := by
  unfold bd
  have e : (fun h : G k m => (∑ i, if p i then s i * Tf i (uh h * g) else 0) * φ h) = fun h => ∑ i, if p i then s i * (Tf i (uh h * g) * φ h) else 0 := by
    funext h
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · simp
  rw [e, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [integral_const_mul]
    · simp
  · intro i _
    by_cases h : p i
    · simp only [if_pos h]; exact (hI i h).const_mul _
    · simp only [if_neg h]; exact integrable_zero _ _ _

theorem ind (e : ℕ → (G k (m + 1) → ℂ) → G k (m + 1) → ℂ) (Φ : G k (m + 1) → ℂ) (g : G k (m + 1)) (φ : G k m → ℂ) (t : ℂ) (ε : ℕ → ℂ) (L : ℝ)
    (hI : ∀ i j a b, i ≤ m → IntegrableOn (fun h => e i (hp e m j Φ) (uh h * g) * φ h) {h | lnd h ∈ Set.Icc a b} (qm k m m))
    (hs' : ∀ i j a b, i ≤ m → bd (fun h => e i (hp e m j Φ) (uh h * g) * φ h) a b = t ^ i * ε i * bd (fun h => hp e m j Φ (uh h * g) * φ h) (a + i * L) (b + i * L))
    (j : ℕ) : ∀ a b : ℝ, bd (fun h => hp e m j Φ (uh h * g) * φ h) a b = t ^ j * hs ε m j * bd (fun h => Φ (uh h * g) * φ h) (a + j * L) (b + j * L) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro a b
    rcases j with _ | j
    · rw [hp, hs]; simp
    · rw [hp, hs]
      simp only
      rw [bd_sum a b (fun i : Fin (j + 1) => i.val < m) (fun i => (-1) ^ i.val) (fun i => e (i.val + 1) (hp e m (j - i.val) Φ)) (fun i hi => hI _ _ a b hi)]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hs' (i.val + 1) (j - i.val) a b hi, ih (j - i.val) (by omega)]
        have e1 : a + ((i.val + 1 : ℕ) : ℝ) * L + ((j - i.val : ℕ) : ℝ) * L = a + ((j + 1 : ℕ) : ℝ) * L := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have e2 : b + ((i.val + 1 : ℕ) : ℝ) * L + ((j - i.val : ℕ) : ℝ) * L = b + ((j + 1 : ℕ) : ℝ) * L := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have e3 : t ^ (j + 1) = t ^ (i.val + 1) * t ^ (j - i.val) := by rw [← pow_add]; congr 1; omega
        rw [e1, e2, e3]; ring
      · simp

end GeneralLinearForms.Proofs₂.BandIdentityPairing
