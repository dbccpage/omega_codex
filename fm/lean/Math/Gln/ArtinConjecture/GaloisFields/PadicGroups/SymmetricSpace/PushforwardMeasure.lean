import Gln.ArtinConjecture.GaloisFields.PadicGroups.SymmetricSpace.CutoffFunction
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.NormalisedInvariantMeasureExistence
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {N : ℕ}

instance borelSpace_symmetricSpace : BorelSpace (Q.BorelMatrixSpace N) := ⟨rfl⟩

theorem Ψ_meas : Measurable (Ψ Q N) := (Ψ_cont Q).measurable

theorem continuous_cutoffVolume : Continuous (cv Q (N := N)) := continuous_def.2 fun s _ => isOpen_cv_preimage Q s

def mu0 (N : ℕ) : Measure (Q.BorelMatrixSpace N) := ((lam Q N).withDensity (phi Q N)).map (Ψ Q N)

theorem pushforwardMeasure_apply {A : Set (Q.BorelMatrixSpace N)} (hA : MeasurableSet A) :
    mu0 Q N A = ∫⁻ g, (Ψ Q N ⁻¹' A).indicator 1 g * phi Q N g ∂lam Q N := by
  rw [mu0, Measure.map_apply (Ψ_meas Q) hA, withDensity_apply _ ((Ψ_meas Q) hA),
    ← lintegral_indicator ((Ψ_meas Q) hA)]
  congr 1; funext g
  by_cases hg : g ∈ Ψ Q N ⁻¹' A
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]

theorem key (Fn ψ : Q.x.G N → ℝ≥0∞) (hF : Measurable Fn) (hψ : Measurable ψ)
    (hinv : ∀ x g, Fn (ι Q N x * g) = Fn g) :
    ∫⁻ g, Fn g * ψ g ∂lam Q N = ∫⁻ g, Fn g * phi Q N g * ∫⁻ x, ψ (ι Q N x * g) ∂nu Q N ∂lam Q N := by
  have h := weil (lam Q N) (nu Q N) (ι Q N) (ι_cont Q).measurable Fn ψ (phi Q N) hF hψ (phi_meas Q) hinv
  simp only [phi_avg, mul_one] at h
  exact h

theorem ind_eq {X : Type*} {s t : Set X} {a b : X} (h : a ∈ s ↔ b ∈ t) :
    s.indicator (1 : X → ℝ≥0∞) a = t.indicator 1 b := by
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h.1 ha)]; rfl
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun hb => ha (h.2 hb))]

theorem Fn_inv (A : Set (Q.BorelMatrixSpace N)) (x : Q.y.G N) (g : Q.x.G N) :
    (Ψ Q N ⁻¹' A).indicator (1 : Q.x.G N → ℝ≥0∞) (ι Q N x * g) = (Ψ Q N ⁻¹' A).indicator 1 g :=
  ind_eq (by rw [Set.mem_preimage, Set.mem_preimage, Ψ_ι])

theorem Fn_meas {A : Set (Q.BorelMatrixSpace N)} (hA : MeasurableSet A) :
    Measurable ((Ψ Q N ⁻¹' A).indicator (1 : Q.x.G N → ℝ≥0∞)) :=
  measurable_const.indicator ((Ψ_meas Q) hA)

theorem pushforwardMeasure_map_act (h : Q.x.G N) : (mu0 Q N).map (fun s => Q.act s h.val) = mu0 Q N := by
  ext A hA
  have hm : Measurable (fun s : Q.BorelMatrixSpace N => Q.act s h.val) := (act_cont Q h.val).measurable
  rw [Measure.map_apply hm hA, pushforwardMeasure_apply Q (hm hA), pushforwardMeasure_apply Q hA]
  set Fn := (Ψ Q N ⁻¹' A).indicator (1 : Q.x.G N → ℝ≥0∞) with hFn
  have e1 : ∀ g, (Ψ Q N ⁻¹' ((fun s => Q.act s h.val) ⁻¹' A)).indicator (1 : Q.x.G N → ℝ≥0∞) g =
      Fn (g * h) := fun g => by
    rw [hFn]; exact ind_eq (by rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Ψ_mul])
  simp_rw [e1]
  have e2 : ∫⁻ g, Fn (g * h) * phi Q N g ∂lam Q N = ∫⁻ g, Fn g * phi Q N (g * h⁻¹) ∂lam Q N := by
    conv_rhs => rw [← lintegral_mul_right_eq_self _ h]
    simp only [mul_inv_cancel_right]
  rw [e2, key Q Fn (fun g => phi Q N (g * h⁻¹)) (Fn_meas Q hA) ((phi_meas Q).comp (measurable_mul_const _)) (Fn_inv Q A)]
  congr 1; funext g
  rw [show (∫⁻ x, phi Q N (ι Q N x * g * h⁻¹) ∂nu Q N) = ∫⁻ x, phi Q N (ι Q N x * (g * h⁻¹)) ∂nu Q N by
    simp only [mul_assoc], phi_avg, mul_one]

theorem pushforwardMeasure_compl_symmetricSpace : mu0 Q N {s | ¬ Q.InLocalSymmetricSpace s} = 0 := by
  have hc : IsClosed {s : Q.BorelMatrixSpace N | Q.InLocalSymmetricSpace s} :=
    isClosed_eq (continuous_id.matrix_mul (continuous_conjMatrix₃ Q)) continuous_const
  have hm : MeasurableSet {s : Q.BorelMatrixSpace N | ¬ Q.InLocalSymmetricSpace s} := hc.isOpen_compl.measurableSet
  rw [mu0, Measure.map_apply (Ψ_meas Q) hm]
  have e : Ψ Q N ⁻¹' {s | ¬ Q.InLocalSymmetricSpace s} = ∅ := Set.eq_empty_of_forall_notMem fun g hg => hg (orbitMap_mem_symmetricSpace Q g)
  rw [e, measure_empty]

end ArtinGaloisProofs.NormalisedInvariantMeasureExistence
